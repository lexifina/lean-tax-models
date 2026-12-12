namespace __NS__
open TaxKernel TaxKernel.Global Lean

/-! ## PG: Income Tax Act 1959 (for 2025); Income Tax Act 2025 (No. 11 of 2025, from 1 January 2026) -/

def rules25 : List Rule := [
  { key := "childEarnings", who := .child, name := "The child's own salary or wages tax",
    statute := "Income Tax Act 1959 ss. 11, 65E; Income Tax (Salary or Wages Tax) (Rates) Act 1979 Sch. 1 Part 7 Table 1",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def rules26 : List Rule := [
  { key := "childEarnings", who := .child, name := "The child's own salary and wages tax",
    statute := "Income Tax Act 2025 (No. 11 of 2025) ss. 13, 19, 55, 149, 161 (1) (a), Schedule 1 Part I cl. (1), (3)",
    taxable := fun c _ => num c "childEarnings", acts := [.own "wages"] } ]

def disp25 : List DispRule := []
def disp26 : List DispRule := []

def childIncomeScope (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity == .company then [] else (arr (hhJ g) "children").zipIdx.filterMap fun (child, index) =>
        if num child "childInvestmentIncome" > 0 then
          some s!"1100 child {index + 1} childInvestmentIncome: not computed: investment income is not split by kind and payer; interest withholding and dividend withholding are distinct."
        else none) }

inductive DividendScope where
  | ordinary | foreignPayer | unresolved
  deriving BEq

def residentAdult (adult : Json) : Bool :=
  boolField adult "resident" true && boolField adult "taxResident" true &&
    ["", "PG"].contains (str adult "residenceCountry")

def dividendScope (facts : Json) (recipientResident aggregate : Bool) : DividendScope :=
  let payer := str facts "payer"
  match facts.getObjVal? "payerResident" with
  | .ok (.bool false) => .foreignPayer
  | .ok (.bool true) =>
    if recipientResident && !flag facts "foreign" && (payer == "company" || (aggregate && payer.isEmpty)) then
      .ordinary
    else .unresolved
  | _ => .unresolved

def residentPaymentItems {α : Type} (g : CanonGlobal) (kind : IncomeKind)
    (classify : Json → Bool → Bool → α) : List (Int × α) :=
  let adults := arr (hhJ g) "adults"
  let facts := ((g.raw.getObjVal? "incomePayers").toOption.bind fun payers =>
    (payers.getObjVal? (if kind == .interest then "interest" else "dividends")).toOption).getD Json.null
  let amount := if kind == .interest then g.household.interest else g.household.dividends
  let aggregate := (amount, classify facts (adults.all residentAdult) true)
  aggregate :: (arr g.raw "incomes").filterMap fun item =>
    if IncomeKind.ofString (str item "kind") != kind then none else
    let person := natField item "person"
    let resident := if adults.isEmpty then person == 0 else
      (adults[person]?.map residentAdult).getD false
    some (num item "amount", classify item resident false)

def dividendItems (g : CanonGlobal) : List (Int × DividendScope) :=
  residentPaymentItems g .dividend dividendScope

inductive InterestScope where
  | ordinary | privatePayer | unresolved
  deriving BEq

def interestItems (g : CanonGlobal) : List (Int × InterestScope) :=
  residentPaymentItems g .interest fun facts resident _ =>
    match facts.getObjVal? "payerResident", str facts "payer", resident with
    | .ok (.bool true), "company", true => .ordinary
    | .ok (.bool true), "individual", true => .privatePayer
    | _, _, _ => .unresolved

def scopedInterestInput (g : CanonGlobal) : CanonGlobal :=
  let amount := isum (((interestItems g).filter (fun item => item.1 > 0 && item.2 == .ordinary)).map Prod.fst)
  { g with
    household := { g.household with interest := amount, raw := setI (hhJ g) "interest" amount }
    incomes := g.incomes.map fun item => if item.kind == .interest then { item with amount := 0 } else item }

def interestScopeNotes (g : CanonGlobal) : List String := Id.run do
  let items := interestItems g
  let mut notes : List String := []
  if items.any (fun item => item.1 > 0 && item.2 == .unresolved) then
    notes := ["1100 interest withholding under s.151(4) not computed on unclassified payments: establish resident recipient and resident company or paying PNG permanent establishment. This is not an exemption."]
  if items.any (fun item => item.1 > 0 && item.2 == .privatePayer) then
    notes := notes ++ ["1100 interest from a resident individual payer: s.151(4) does not require withholding; annual income tax and credit for tax actually withheld are separate."]
  if items.any (fun item => item.1 < 0) then
    notes := notes ++ ["1100 interest withholding adjustment not computed without its original payment; separately stated positive receipts are not netted."]
  return notes

def scopedDividendInput (g : CanonGlobal) : CanonGlobal :=
  let items := dividendItems g
  let amount := if items.any (fun item => item.1 < 0) then 0 else
    isum ((items.filter (fun item => item.2 == .ordinary)).map Prod.fst)
  { g with
    household := { g.household with dividends := amount, raw := setI (hhJ g) "dividends" amount }
    incomes := g.incomes.map fun item => if item.kind == .dividend then { item with amount := 0 } else item }

def scopeResidentDividends (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if family.name != "1100 Withholding on resident individuals' dividends and interest (reviewer Y3)" then family else
      { family with run := fun args g prior => family.run args (if g.entity == .company then g else
          let dividendInput := scopedDividendInput g
          if model.year == "2026" then scopedInterestInput dividendInput else dividendInput) prior }
    unsupported := fun args g => model.unsupported args g ++ (if g.entity == .company then [] else Id.run do
      let items := dividendItems g
      let mut notes : List String := []
      if items.any (fun item => item.1 < 0) then
        notes := ["1100 dividend withholding not computed: a negative adjustment requires allocation to the original payment."]
      else if items.any (fun item => item.1 > 0 && item.2 == .unresolved) then
        notes := ["1100 dividend withholding not computed for unclassified amounts: resident-company payer and resident individual recipient are not established."]
      if items.any (fun item => item.1 > 0 && item.2 == .foreignPayer) then
        notes := notes ++ ["1100 foreign-payer dividend: no ordinary PNG resident-company withholding; residence tax and foreign tax credit not computed here."]
      return notes ++ (if model.year == "2026" then interestScopeNotes g else [])) }


def scopeDated (d : DatedModel) : DatedModel :=
  { base := scopeResidentDividends (childIncomeScope d.base), years := d.years.map fun model => scopeResidentDividends (childIncomeScope model) }

def dated (d : DatedModel) : DatedModel := scopeDated (wrapDated rules25 rules26 disp25 disp26 d)
def model (m : GlobalModel) : GlobalModel := scopeResidentDividends (childIncomeScope (wrap rules25 disp25 m))
def outer (d : DatedModel) : DatedModel := scopeDated (outerDated rules25 rules26 disp25 disp26 d)

end __NS__
