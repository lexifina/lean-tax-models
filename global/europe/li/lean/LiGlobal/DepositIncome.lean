import LiGlobal.Pension
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LiGlobal.DepositIncome
open TaxKernel TaxKernel.Global Lean

private def marker := "_liOpeningDepositAssessment"
private def source := "SteG Art. 5 Abs. 1, Art. 6, 9-12, 14 Abs. 2 Bst. l, 15 Abs. 1 Bst. a, 18 Abs. 1, 19 und 75-77"
private def issue (reason : String) := "4200 Sollertrag not included in income tax: " ++ reason
/-- SteG Art. 9 Abs. 1 (all movable and immovable wealth), Art. 12 Abs. 2 (buildings and land at their yield value, at
least the Steuerschätzwert), Art. 15 Abs. 1 Bst. a (the rent of property on which wealth tax is paid is not Erwerb):
household key `liRealEstateTaxValue` (CHF) gives the tax value of the domestic real estate the adult owns at the start
of the year; it enters the Sollertrag (Art. 5 Abs. 1: 4 %) with the deposits. -/
private def realEstateValue (entity : CanonGlobal) : Nat :=
  ((entity.household.raw.getObjValD TaxKernel.K.«liRealEstateTaxValue».name).getNat?.toOption).getD 0

private def missing (obj : Json) (key : String) := obj.getObjValD key == .null
private def allowed (obj : Json) (key : String) (values : List Json) := missing obj key || values.contains (obj.getObjValD key)
private def onlyKeys (obj : Json) (keys : List String) :=
  match obj.getObj? with | .ok fields => fields.toList.all fun pair => keys.contains pair.1 | _ => false

private def ordinary (raw : Json) (year : String) : Bool :=
  ["nonResident", "foreign", "partYear", "separateAssessment", "foreignPermanentEstablishment"].all (fun key => allowed raw key [.bool false]) &&
  ["resident", "taxResident"].all (fun key => allowed raw key [.bool true]) &&
  ["country", "residence", "residenceCountry", "taxResidence"].all (fun key => allowed raw key [.str "LI"]) &&
  ["residenceStart", "residenceEnd", "residentSinceYear", "residenceDays", "residentDays", "days", "trust", "substituteWealthAssessment", "taxRegime"].all (missing raw) &&
  ["liabilities", "debts", "debt", "foreignWorkdays", "wagesForWorkAbroad"].all (fun key => allowed raw key [toJson (0 : Nat), .arr #[]]) &&
  allowed raw "currency" [.str "CHF"] && allowed raw "valuationDate" [.str (year ++ "-01-01")] &&
  allowed raw "municipalAssessment" [.str "ordinary"]

private def aggregateMatches (summary : Json) (total : Nat) : Bool :=
  summary == .null || (onlyKeys summary ["net", "assets", "liabilities"] &&
    (summary.getObjValD TaxKernel.K.«net».name == toJson total || summary.getObjValD TaxKernel.K.«assets».name == toJson total) &&
    allowed summary "net" [toJson total] && allowed summary "assets" [toJson total] &&
    allowed summary "liabilities" [toJson (0 : Nat)])

private def assessment (year : String) (entity : CanonGlobal) : Except String (Option Nat) := do
  let records := (TaxKernel.K.«assets».arr entity.raw).toList
  let summary := entity.raw.getObjValD TaxKernel.K.«netWealth».name
  if entity.entity != .household || missing entity.raw "household" then return none
  if !(records.any fun record => TaxKernel.K.«kind».str record == "deposits") && realEstateValue entity == 0 then
    if summary == .null || summary == .mkObj [] || aggregateMatches summary 0 then return none
    throw "aggregate net worth does not establish the classes, exemptions or statutory values of its holdings (SteG Art. 9-12)"
  let household := entity.household
  let [adult] := household.adults | throw "individual ownership and assessment unit not resolved (SteG Art. 8-12)"
  let [person] := (TaxKernel.K.«adults».arr household.raw).toList | throw "individual owner not established"
  if household.married || !household.children.isEmpty || (person.getObjValD TaxKernel.K.«age».name).getNat?.toOption.getD 0 < 18 then
    throw "individual ownership and assessment unit not resolved (SteG Art. 8-12)"
  if ![entity.raw, household.raw, person].all (fun obj => ordinary obj year) ||
      !["property", "company", "holdings"].all (fun key => allowed entity.raw key [.arr #[], .mkObj []]) ||
      !(TaxKernel.K.«incomes».arr entity.raw).all (fun raw => ordinary raw year && allowed raw "sourceCountry" [.str "LI"] &&
        ["interest", "wages", "selfEmployment", "pension"].contains (TaxKernel.K.«kind».str raw)) ||
      !entity.transfers.isEmpty || (household.rentalIncome != 0 && realEstateValue entity == 0) || household.charitable != 0 || household.pensionContributions != 0 || adult.selfEmployment < 0 then
    throw "ordinary full-year resident, debt and private-asset assessment not established (SteG Art. 6-12, 18)"
  let mut total := realEstateValue entity
  for record in records do
    if TaxKernel.K.«kind».str record != "deposits" then throw "mixed portfolio requires valuation, exemptions and debt allocation (SteG Art. 9-12)"
    let some value := (record.getObjValD TaxKernel.K.«value».name).getNat?.toOption | throw "nonnegative opening deposit value not established (SteG Art. 12)"
    if !onlyKeys record ["kind", "id", "value", "debt", "person", "assessed", "country", "foreign", "situs", "currency", "valuationDate", "nominalValue"] ||
        !allowed record "person" [toJson (0 : Nat)] || !allowed record "debt" [toJson (0 : Nat)] ||
        !allowed record "assessed" [toJson value] || !allowed record "nominalValue" [toJson value] ||
        !allowed record "situs" [.str "LI"] || !ordinary record year then
      throw "opening value, sole ownership, domestic private claim or debt-free basis not established (SteG Art. 9-12)"
    total := total + value
  if !aggregateMatches summary total then throw "aggregate wealth does not reconcile with unencumbered itemised deposits (SteG Art. 9-12)"
  if total == 0 then return none
  if year != "2026" then throw "2025 annual rate under SteG Art. 5 not verified from the enacted Finanzgesetz"
  return some total

private def route (model : GlobalModel) (entity : CanonGlobal) : HouseholdLine :=
  let household := model.route entity
  let status := match assessment (toString model.year) entity with
    | .ok none => Json.null | .ok (some amount) => toJson amount | .error reason => .str (issue reason)
  if status == .null && missing household.raw marker then household else
    { household with raw := household.raw.setObjVal! marker status }

private def rated (year : String) (household : HouseholdLine) (result : Json) : Json := Id.run do
  let status := household.raw.getObjValD marker
  if status == .null then return result
  let notes := (TaxKernel.K.«unsupported».arr result).filter fun val => !(val.getStr?.toOption.getD "").startsWith "wealth tax (Sollertrag"
  if let .str reason := status then return result.setObjVal! TaxKernel.K.«unsupported».name (.arr (notes.push (.str reason)))
  let some balance := status.getNat?.toOption | return result
  let detail := result.getObjValD TaxKernel.K.«detail».name
  if result.getObjValD TaxKernel.K.«incomeTax».name == .null then return result.setObjVal! TaxKernel.K.«unsupported».name (.arr (notes.push (.str (issue "dependent income assessment not established"))))
  let [adult] := household.adults | return result
  let notional : Int := (balance / 100 * 4 : Nat)
  let earnings := Payroll.nonPensionRp year household adult + TaxKernel.K.«taxablePeriodicPensionRappen».int detail + notional * 100
  let (base, state) := Payroll.assessment household [earnings]
  let detail := ((detail.setObjVal! TaxKernel.K.«taxableIncome».name (toJson base)).setObjVal! TaxKernel.K.«depositSollertrag».name (toJson notional)).setObjVal! TaxKernel.K.«openingDeposits».name (toJson balance)
  let notes := notes.filter fun val => !(val.getStr?.toOption.getD "").startsWith "interest/rentalIncome:"
  let result := (result.setObjVal! TaxKernel.K.«incomeTax».name (toJson (divR .halfUp state 100))).setObjVal! TaxKernel.K.«detail».name detail
  match Municipal.decideFor year household with
  | .assessed percent _ =>
    return (result.setObjVal! TaxKernel.K.«localIncomeTax».name (toJson (divR .halfUp (divR .halfUp (state * percent) 100) 100))).setObjVal! TaxKernel.K.«unsupported».name (.arr notes)
  | _ =>
    let reason := "Gemeindezuschlag: verified competent municipality and annual surcharge required for the combined assessment"
    let detail := ((detail.setObjVal! TaxKernel.K.«municipalUnpriced».name (.bool true)).setObjVal! TaxKernel.K.«municipalSource».name (.str reason)).setObjVal! TaxKernel.K.«note».name (.str source)
    let notes := notes.filter fun val => !(val.getStr?.toOption.getD "").startsWith "Gemeindezuschlag: default"
    return ((result.setObjVal! TaxKernel.K.«localIncomeTax».name .null).setObjVal! TaxKernel.K.«detail».name detail).setObjVal! TaxKernel.K.«unsupported».name (.arr (notes.push (.str reason)))

def wrap (model : GlobalModel) : GlobalModel :=
  { model with route := route model, pit := fun args household => rated (toString model.year) household (model.pit args household)
               pitCharges := fun result => (model.pitCharges result).filterMap fun line =>
                 if (result.getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«depositSollertrag».name == .null || !(line.isId legacyIncomeTaxId || line.isId legacyLocalIncomeTaxId) then some line
                 else if result.getObjValD (if line.isId legacyIncomeTaxId then TaxKernel.K.«incomeTax» else TaxKernel.K.«localIncomeTax»).name == .null then none else some { line with statute := line.statute ++ "; " ++ source }
               unsupported := fun args entity =>
                 let notes := model.unsupported args entity
                 match assessment (toString model.year) entity with
                 | .ok none => notes
                 | .error reason => (notes.filter fun text => !text.startsWith "4200 Net wealth tax:") ++ [issue reason]
                 | .ok (some _) =>
                   let household := route model entity
                   if (model.pit args household).getObjValD TaxKernel.K.«incomeTax».name == .null then notes ++ [issue "dependent income assessment not established"]
                   else match Municipal.decideFor (toString model.year) household with
                     | .legacy => notes ++ ["Gemeindezuschlag: verified competent municipality and annual surcharge required for the combined assessment"]
                     | _ => notes }

end LiGlobal.DepositIncome
