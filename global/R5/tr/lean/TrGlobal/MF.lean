import TrGlobal.Model
import TrGlobal.Y2026.Model
import TrGlobal.Cover
import TrGlobal.CxeConcepts
import TrGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# TR: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

* Self-employed contributions (MF2): Law 5510 arts. 4(1)(b), 80, 81 and 82. Declared months of ordinary insured coverage at the lower base are assessed independently of business profit or loss, with relief under art. 81(j) only for declared eligible months. With neither month input the prior positive-income estimate is retained, including its full-year and Treasury relief assumptions. Art. 53 concurrent coverage and contributions above the floor need a different assessment.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace TrGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

def domesticDividendRecordGross (g : CanonGlobal) (tradeIncome : Int := 0) (rentalIncome : Int := 0)
    (allowInterestRecords : Bool := false) (allowExemptSgkPension : Bool := false)
    (allowSeparatePrivateShareGain : Bool := false) : Int :=
  let h := g.household
  let items := incomeItems g .dividend
  match h.adults, TrGlobal.Cover.adultsJ g with
  | [adult], [facts] =>
    -- GVK 193 art. 94(1)(6)(b)(i): a full-taxpayer recipient; the record's own recipientResident fact counts when the adult entry carries no residence flag.
    let recipientResident := TaxKernel.K.«resident».bool facts ||
      (!TaxKernel.K.«resident».hasEntry facts && !items.isEmpty && items.all (fun item => TaxKernel.K.«recipientResident».bool item.facts))
    if recipientResident && adult.wages == 0 && adult.selfEmployment == tradeIncome &&
        (adult.pension == 0 || (allowExemptSgkPension && adult.pension > 0 && TaxKernel.K.«article23ExemptSgkPension».bool facts)) &&
        h.interest == 0 && h.rentalIncome == rentalIncome && h.charitable == 0 &&
        (h.capitalGains == 0 || (allowSeparatePrivateShareGain && h.capitalGains > 0 &&
          TaxKernel.K.«provisional67PrivateListedShareDisposal».bool facts)) &&
        h.pensionContributions == 0 &&
        g.incomes.all (fun item => item.kind == .dividend || (allowInterestRecords && item.kind == .interest)) &&
        items.all (fun item => !item.foreign && TaxKernel.K.«payer».str item.facts == "company" &&
          TaxKernel.K.«payerResident».bool item.facts) then
      isum (items.map (·.amount))
    else 0
  | _, _ => 0

def domesticDividendLimit (m : GlobalModel) : Int := if m.year == 2026 then 400000 else 330000

def documentedBankDepositItem (item : IncomeItem) : Bool :=
  TaxKernel.K.«payer».str item.facts == "bank" && TaxKernel.K.«instrument».str item.facts == "deposit" &&
  TaxKernel.K.«provisional67BankDepositWithholding».bool item.facts

def privateDomesticBankDepositItem (item : IncomeItem) : Bool :=
  documentedBankDepositItem item && !item.foreign && TaxKernel.K.«payerResident».bool item.facts &&
  TaxKernel.K.«outsideBusinessActivity».bool item.facts

def domesticDividendTradeLossInputs (g : CanonGlobal) : Option (Int × Int) :=
  match g.household.adults, TrGlobal.Cover.adultsJ g with
  | [adult], [facts] =>
    if TaxKernel.K.«article88DomesticTradeLoss».bool facts && adult.selfEmployment < 0 &&
        g.household.dividends == 0 && TaxKernel.K.«employerHousingValue».int facts == 0 &&
        g.incomes.all (fun item => item.person == 0 && decide (0 ≤ item.amount)) then
      let regularDividends := (incomeItems g .dividend).all (fun item => TaxKernel.K.«regularDomesticCashDividend».bool item.facts)
      let allowBankDeposits := regularDividends && (incomeItems g .interest).all privateDomesticBankDepositItem
      let allowExemptPension := regularDividends && g.disposals.isEmpty
      -- GVK 193 art. 88(1),(3), 2025/2026: "gider fazlalığından doğanlar" may offset other income.
      -- The input confirms an eligible domestic rental expense loss, not a decrease in capital.
      let rental := g.household.rentalIncome
      let rentalEligible := rental == 0 || (rental < 0 && regularDividends && g.disposals.isEmpty &&
        TaxKernel.K.«article88DomesticRentalExpenseLoss».bool facts)
      let gross := if rentalEligible then
        domesticDividendRecordGross g adult.selfEmployment rental allowBankDeposits allowExemptPension
          (allowSeparatePrivateShareGain := regularDividends && g.disposals.isEmpty)
        else 0
      if gross > 0 then some (gross, adult.selfEmployment + rental) else none
    else none
  | _, _ => none

def domesticAggregateDividendScenario (g : CanonGlobal) : CanonGlobal :=
  let gross := g.household.dividends
  let facts := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«dividends».name
  let paid := TaxKernel.K.«withheld».int facts (-1)
  if gross ≤ 0 || !g.incomes.isEmpty || !g.disposals.isEmpty ||
      TaxKernel.K.«payer».str facts != "company" || !TaxKernel.K.«payerResident».bool facts ||
      !TaxKernel.K.«recipientResident».bool facts || !TaxKernel.K.«regularDomesticCashDividend».bool facts ||
      (TaxKernel.K.«withheld».hasEntry facts && (paid < 0 || paid > gross)) then g
  else
    let record := ((facts.setObjVal! TaxKernel.K.«kind».name (toJson "dividend")).setObjVal! TaxKernel.K.«person».name (toJson (0 : Nat))).setObjVal! TaxKernel.K.«amount».name (toJson gross)
    let household := { g.household with dividends := 0, raw := g.household.raw.setObjVal! TaxKernel.K.«dividends».name (toJson (0 : Int)) }
    let raw := g.raw.setObjVal! TaxKernel.K.«incomes».name (toJson [record])
    { g with household := household, incomes := [{ kind := .dividend, person := 0, amount := gross, withheld := pos paid }], raw := raw }

def domesticTradeDividendScenario (g : CanonGlobal) : CanonGlobal :=
  let scenario := domesticAggregateDividendScenario g
  if (domesticDividendTradeLossInputs scenario).isSome then scenario else g

def domesticDividendTradeLossBase (m : GlobalModel) (g : CanonGlobal) : Option (Int × Int) := do
  let (gross, trade) ← domesticDividendTradeLossInputs g
  let taxable := gross * TrTax.KR / 2 + trade * TrTax.KR
  if taxable > domesticDividendLimit m * TrTax.KR then some (gross, taxable) else none

def domesticDividendTax (m : GlobalModel) (taxable : Int) : Int :=
  TrTax.toTL (if m.year == 2026 then TrGlobal.Y2026.Pit.genT26 taxable else TrTax.genT taxable)

def domesticDividendFlag (g : CanonGlobal) (key : String) : Bool :=
  (TrGlobal.Cover.adultsJ g).any (fun facts => boolField facts key)

def domesticDividendRecordedWithholding (g : CanonGlobal) (dividendsOnly : Bool := false) : Option Int :=
  let records := if dividendsOnly then (incomeItems g .dividend).map (·.facts)
    else TrGlobal.Cover.jArr g.raw "incomes"
  if domesticDividendFlag g "article121DividendSettlement" && g.disposals.isEmpty && !records.isEmpty &&
      records.all (fun record =>
        let withheld := TaxKernel.K.«withheld».int record (-1)
        decide (0 ≤ withheld ∧ withheld ≤ TaxKernel.K.«amount».int record)) then
    some (TrGlobal.Cover.sumI records (fun record => TaxKernel.K.«withheld».int record))
  else none

def domesticDividendRefundConfirmed (g : CanonGlobal) : Bool :=
  domesticDividendFlag g "article121DividendRefundConfirmed"

def domesticDividendSettlementRequested (g : CanonGlobal) : Bool :=
  domesticDividendFlag g "article121DividendSettlement" || domesticDividendRefundConfirmed g

def projectDomesticCashDividendWithholding (g : CanonGlobal) : Bool :=
  !domesticDividendSettlementRequested g && g.disposals.isEmpty &&
    (incomeItems g .dividend).all (fun record =>
      TaxKernel.K.«regularDomesticCashDividend».bool record.facts && !TaxKernel.K.«withheld».hasEntry record.facts)

def domesticDividendRentalLossInputs (g : CanonGlobal) : Option (Int × Int) :=
  let loss := g.household.rentalIncome
  match TrGlobal.Cover.adultsJ g with
  | [facts] =>
    if TaxKernel.K.«article88DomesticRentalExpenseLoss».bool facts && loss < 0 &&
        g.household.dividends == 0 && g.disposals.isEmpty && TaxKernel.K.«employerHousingValue».int facts == 0 &&
        g.incomes.all (fun item => item.person == 0 && decide (0 ≤ item.amount)) &&
        (incomeItems g .dividend).all (fun item =>
          (item.amount == 0 || TaxKernel.K.«regularDomesticCashDividend».bool item.facts)) then
      let allowBankDeposits := (incomeItems g .interest).all privateDomesticBankDepositItem
      let gross := domesticDividendRecordGross g 0 loss allowBankDeposits (allowExemptSgkPension := true)
        (allowSeparatePrivateShareGain := true)
      if gross > 0 then some (gross, loss) else none
    else none
  | _ => none

def domesticDividendRentalLossBase (m : GlobalModel) (g : CanonGlobal) : Option (Int × Int) := do
  let (gross, loss) ← domesticDividendRentalLossInputs g
  let taxable := gross * TrTax.KR / 2 + loss * TrTax.KR
  if taxable > domesticDividendLimit m * TrTax.KR then some (gross, taxable) else none

def positiveDomesticDividendWithholding (g : CanonGlobal) (dividendsOnly : Bool := false) : Option Int :=
  let records := if dividendsOnly then g.incomes.filter (·.kind == .dividend) else g.incomes
  if records.all (fun item => if item.amount > 0 then decide (0 < item.withheld ∧ item.withheld ≤ item.amount)
      else item.withheld == 0) then
    some (isum (records.map (·.withheld)))
  else none

def domesticDividendRentalLossFinal (m : GlobalModel) (g : CanonGlobal) : Option (Int × Int) := do
  let (gross, _) ← domesticDividendRentalLossInputs g
  if (domesticDividendRentalLossBase m g).isNone &&
      (gross * TrTax.KR / 2 > domesticDividendLimit m * TrTax.KR || !domesticDividendSettlementRequested g) then
    return (gross, ← positiveDomesticDividendWithholding g true)
  else none

def domesticDividendRentalLossProjectedGross (m : GlobalModel) (g : CanonGlobal) : Option Int := do
  let (gross, _) ← domesticDividendRentalLossInputs g
  if (domesticDividendRentalLossBase m g).isNone &&
      projectDomesticCashDividendWithholding g then some gross
  else none

def domesticDividendTradeLossFinal (m : GlobalModel) (g : CanonGlobal) : Option (Int × Int) := do
  let (gross, trade) ← domesticDividendTradeLossInputs g
  let half := gross * TrTax.KR / 2
  let limit := domesticDividendLimit m * TrTax.KR
  if half + trade * TrTax.KR ≤ limit && g.disposals.isEmpty &&
      (incomeItems g .dividend).all (fun item => TaxKernel.K.«regularDomesticCashDividend».bool item.facts) then
    return (gross, ← positiveDomesticDividendWithholding g true)
  else none

def domesticDividendTradeLossProjectedGross (m : GlobalModel) (g : CanonGlobal) : Option Int := do
  let (gross, trade) ← domesticDividendTradeLossInputs g
  if gross * TrTax.KR / 2 + trade * TrTax.KR ≤ domesticDividendLimit m * TrTax.KR &&
      projectDomesticCashDividendWithholding g then some gross
  else none

/-- L057 (reviewer D11): the typed identities of the two dividend-withholding source charges (event "dividend withholding"),
set by their making rules; cleared when a rule relabels the event. -/
def recordedSourceId : ChargeId := ⟨"tr.dividend.recordedSource"⟩
def projectedSourceId : ChargeId := ⟨"tr.dividend.projectedSource"⟩

def recordedDomesticDividendSourceCharge (gross paid : Int) (statute : String) : Charge :=
  (flatCharge .pit "Gelir vergisi: kâr payı tevkifatı (belgelenen)" paid
    (event := "dividend withholding") (base := gross) (statute := statute)).withId recordedSourceId

def domesticDividendSettlementCharges (m : GlobalModel) (g : CanonGlobal) (name basis : String)
    (gross taxable : Int) (recorded : Option Int) (otherBase : Int := 0) : List Charge :=
  let paid := recorded.getD 0
  let annual := charge .pit name (gross + otherBase) (fun _ => TrTax.toTL taxable)
    (fun _ => domesticDividendTax m taxable) (credit := paid) (refundable := domesticDividendRefundConfirmed g)
    (statute := basis ++ (if recorded.isSome then "; Art. 121 settlement using recorded withholding"
      else "; annual assessment before Art. 121 withholding credit"))
  if paid == 0 then [annual] else
    [recordedDomesticDividendSourceCharge gross paid
      "GVK arts. 22(3), 94(6)(b)(i), 121; recipient's tax already withheld, not a new payment", annual]

def domesticDividendRentalLossCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  match domesticDividendRentalLossBase m g with
  | some (gross, taxable) =>
    if projectDomesticCashDividendWithholding g then [] else
      domesticDividendSettlementCharges m g "Gelir vergisi: kâr payı ve kira zararı"
        "GVK arts. 22(3), 74, 85, 86(1)(c), 88, 103" gross taxable (domesticDividendRecordedWithholding g true)
  | none =>
    match domesticDividendRentalLossFinal m g with
    | some (gross, paid) =>
      [recordedDomesticDividendSourceCharge gross paid
        "GVK arts. 22(3), 94(6)(b)(i), 96; documented source withholding, no annual settlement calculated"]
    | none => []

def domesticDividendRentalLossNotes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if g.companyOnly || !domesticDividendFlag g "article88DomesticRentalExpenseLoss" then []
  else
    match domesticDividendRentalLossBase m g with
    | none =>
      if (domesticDividendRentalLossFinal m g).isSome || (domesticDividendRentalLossProjectedGross m g).isSome then
        if let some (gross, _) := domesticDividendRentalLossInputs g then
          if gross * TrTax.KR / 2 > domesticDividendLimit m * TrTax.KR then
            ["1100 rental expense loss: withholding is separate; applying the Art. 86 filing threshold when the Art. 88 loss moves income across it is not assessed"]
          else []
        else []
      else
        ["1100 rental expense loss: requires eligible net loss and resident corporate dividends with no other reportable receipts; confirm actual withholding or the facts for a statutory projection"]
    | some (_, taxable) =>
      if projectDomesticCashDividendWithholding g then
        ["1100 rental expense loss: dividend withholding is projected; actual withholding and any Art. 121 refund are not determined"]
      else if !domesticDividendSettlementRequested g then [] else
      match domesticDividendRecordedWithholding g true with
      | none =>
        ["1100 rental expense loss: annual assessment before withholding credit; Art. 121 settlement requires a confirmed declaration and documented actual tax withheld on each payment"]
      | some paid =>
        let excess := paid - domesticDividendTax m taxable
        if excess > 0 && !domesticDividendRefundConfirmed g then
          [s!"1100 rental expense loss: TRY {excess} excess withholding; refund not recognized without confirmation of Art. 121 notice, timely application and approval"]
        else []

def domesticCashDividendWithholding (gross : Int) : Int :=
  TrTax.toTL (pct 1500 (gross * TrTax.KR))

/-- L057 (reviewer D9): the projected annual dividend balance (statutory withholding assumed), the charge the GVK art. 121 (2)
refund step changes (`applyProjectedDividendRefund`; was found by a marker in its statute text); typed, never printed. -/
def projectedBalanceId : ChargeId := ⟨"tr.dividend.projectedBalance"⟩

def projectedDomesticCashDividendCharges (m : GlobalModel) (name basis : String)
    (gross : Int) (taxable : Option Int) (otherBase : Int := 0) : List Charge :=
  let withheld := domesticCashDividendWithholding gross
  let source := (flatCharge .pit "Gelir vergisi: kâr payı tevkifatı (hesaplanan)" withheld
    (event := "dividend withholding") (base := gross)
    (statute := "GVK arts. 22(3), 94(6)(b)(i), 96; BKK 2009/14592 art. 1(6)(a), as amended by CK 9286 arts. 1, 4: 15% of gross in 2025/2026")).withId projectedSourceId
  match taxable with
  | none => [source]
  | some base =>
    [source, (charge .pit name (gross + otherBase) (fun _ => TrTax.toTL base)
      (fun _ => domesticDividendTax m base) (credit := withheld)
      (statute := basis ++ "; projected annual balance assuming statutory withholding, before any excess refund")).withId
      projectedBalanceId]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
-- L057 (reviewer D9): the projected balance (and only it) carries the id the art. 121 (2) refund step selects
#guard (projectedDomesticCashDividendCharges TrGlobal.model "x" "b" 1000000 (some 1000000)).map (·.isId projectedBalanceId)
  == [false, true]

def domesticDividendRentalLossProjectedCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  let name := "Gelir vergisi: kâr payı ve kira zararı"
  match domesticDividendRentalLossBase m g with
  | some (gross, taxable) =>
    if projectDomesticCashDividendWithholding g then
      projectedDomesticCashDividendCharges m name "GVK arts. 22(3), 74, 85, 86(1)(c), 88, 103, 121" gross (some taxable)
    else []
  | none =>
    match domesticDividendRentalLossProjectedGross m g with
    | none => []
    | some gross => projectedDomesticCashDividendCharges m name "" gross none

def projectedDomesticCashDividendNotes (m : GlobalModel) (gross taxable : Int) : List String :=
  let excess := domesticCashDividendWithholding gross - domesticDividendTax m taxable
  if excess > 0 then
    [s!"1100 cash dividends: TRY {excess} projected excess withholding; Art. 121 refund and actual withholding are not determined"]
  else []

def domesticDividendTradeLossNotes (m : GlobalModel) (g : CanonGlobal) : List String :=
  let g := domesticTradeDividendScenario g
  if g.companyOnly || !domesticDividendFlag g "article88DomesticTradeLoss" then []
  else
    match domesticDividendTradeLossBase m g with
    | none =>
      if g.disposals.isEmpty && (domesticDividendTradeLossInputs g).any (fun (gross, _) =>
          gross * TrTax.KR / 2 > domesticDividendLimit m * TrTax.KR) then
        ["1100 dividend and trade loss: filing threshold ordering under GVK Arts. 86 and 88 is not determined when the loss brings the taxable dividend half down to the limit or below; no annual assessment, credit or refund is shown"]
      else if (domesticDividendTradeLossFinal m g).isSome || (domesticDividendTradeLossProjectedGross m g).isSome then []
      else
        ["1100 dividend and trade loss: needs one resident, classified domestic cash dividends, a deductible domestic trade loss and no additional taxable income or deductions; qualifying exempt SGK pension and classified private bank deposits may be separate; source withholding needs documentary amounts or eligible dividends without actual figures for a statutory projection"]
    | some (gross, taxable) =>
      match domesticDividendRecordedWithholding g true with
      | none =>
        if projectDomesticCashDividendWithholding g then
          projectedDomesticCashDividendNotes m gross taxable
        else if domesticDividendSettlementRequested g then
          ["1100 dividend and trade loss: pre-credit assessment only; Art. 121 settlement needs a confirmed annual declaration and actual tax withheld on each dividend, with no disposal records"]
        else
          ["1100 dividend and trade loss: annual assessment before withholding credit; Art. 121 settlement and refunds are not computed"]
      | some paid =>
        let excess := paid - domesticDividendTax m taxable
        if excess > 0 && !domesticDividendRefundConfirmed g then
          [s!"1100 dividend and trade loss: TRY {excess} excess withholding; refund not recognized without confirmation of Art. 121 notice, timely application and approval"]
        else []

def standaloneDomesticCashDividendGross (g : CanonGlobal) (rentalIncome : Int := 0) : Int :=
  let records := incomeItems g .dividend
  let allowBankDeposits := rentalIncome == 0 && (incomeItems g .interest).all privateDomesticBankDepositItem
  if (g.household.dividends == 0 || g.incomes.isEmpty) && g.disposals.isEmpty &&
      (TrGlobal.Cover.adultsJ g).all (fun facts => TaxKernel.K.«employerHousingValue».int facts == 0) &&
      g.incomes.all (fun item => item.person == 0 && decide (0 ≤ item.amount) &&
        (item.amount != 0 || item.withheld == 0)) &&
      records.all (fun record => TaxKernel.K.«regularDomesticCashDividend».bool record.facts) then
    domesticDividendRecordGross g 0 rentalIncome allowBankDeposits true
      (allowSeparatePrivateShareGain := rentalIncome == 0 && g.incomes.all (fun item => item.kind == .dividend))
  else 0

def standaloneAggregateWithholding (scenario : CanonGlobal) (gross minimum : Int) : Option Int :=
  let facts := (scenario.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«dividends».name
  let paid := TaxKernel.K.«withheld».int facts (-1)
  if minimum ≤ paid ∧ paid ≤ gross then some paid else none

def standaloneDomesticCashDividendSettlement (m : GlobalModel) (g : CanonGlobal) (gross : Int) : Option Int :=
  if gross * TrTax.KR / 2 > domesticDividendLimit m * TrTax.KR then
    if g.household.dividends == 0 then domesticDividendRecordedWithholding g true
    else if domesticDividendFlag g "article121DividendSettlement" then standaloneAggregateWithholding g gross 0
    else none
  else none

def standaloneDomesticCashDividendFinal (m : GlobalModel) (g : CanonGlobal) (gross : Int) : Option Int :=
  if gross > 0 && gross * TrTax.KR / 2 ≤ domesticDividendLimit m * TrTax.KR &&
      !domesticDividendSettlementRequested g then
    if g.household.dividends == 0 then positiveDomesticDividendWithholding g true
    else standaloneAggregateWithholding g gross 1
  else none

def standaloneDomesticCashDividendCharges (m : GlobalModel) (gross : Int) : List Charge :=
  let taxable := gross * TrTax.KR / 2
  projectedDomesticCashDividendCharges m "Gelir vergisi: kâr payı"
    "GVK arts. 22(3), 75(2)(1)-(3), 85, 86(1)(c), 103, 121" gross
    (if taxable > domesticDividendLimit m * TrTax.KR then some taxable else none)

def standaloneDividendRecipient (g : CanonGlobal) (ownedRentalLoss : Bool := false) : CanonGlobal :=
  let household := g.household
  let adultFacts := TrGlobal.Cover.adultsJ g
  let records := TrGlobal.Cover.jArr g.raw "incomes"
  match g.incomes with
  | payment :: _ =>
    let owner := payment.person
    let rentFacts := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«rent».name
    let rentalMatches := if ownedRentalLoss then
      household.rentalIncome < 0 && TaxKernel.K.«person».int rentFacts (-1) == Int.ofNat owner &&
        TaxKernel.K.«article88DomesticRentalExpenseLoss».bool (adultFacts.getD owner Json.null)
      else household.rentalIncome == 0
    if household.adults.length ≤ 1 || household.adults.length != adultFacts.length ||
        household.dividends != 0 || !rentalMatches ||
        records.length != g.incomes.length ||
        !records.all (fun record => TaxKernel.K.«person».int record (-1) == Int.ofNat owner) ||
        !g.incomes.all (fun item => item.kind == .dividend && item.person == owner) ||
        !adultFacts.all (fun facts => TaxKernel.K.«employerHousingValue».int facts == 0) ||
        !household.adults.zipIdx.all (fun (adult, index) => index == owner ||
          (adult.wages == 0 && adult.selfEmployment == 0 && adult.pension == 0)) then g
    else
      match household.adults[owner]?, adultFacts[owner]? with
      | some adult, some facts =>
        let adults := [facts]
        let ownedHousehold := { household with adults := [adult], raw := household.raw.setObjVal! TaxKernel.K.«adults».name (toJson adults) }
        let ownedRecords := records.map (fun record => record.setObjVal! TaxKernel.K.«person».name (toJson (0 : Nat)))
        let ownedPayments := g.incomes.map (fun item => { item with person := 0 })
        let ownedRaw := g.raw.setObjVal! TaxKernel.K.«incomes».name (toJson ownedRecords)
        { g with household := ownedHousehold, incomes := ownedPayments, raw := ownedRaw }
      | _, _ => g
  | [] => g

/-- GVK arts. 22(3), 86(1)(b),(c), 88, 94(6)(b)(i), 121: recorded source withholding
remains separate from any annual settlement of a deductible domestic trade loss. -/
def documentedTradeDividendSource (g : CanonGlobal) : Option (Int × Int) := do
  if g.disposals.isEmpty && g.incomes.all (·.kind == .dividend) &&
      (incomeItems g .dividend).all (fun item => TaxKernel.K.«regularDomesticCashDividend».bool item.facts) then
    let (gross, _) ← domesticDividendTradeLossInputs g
    return (gross, ← positiveDomesticDividendWithholding g true)
  else none

def wageWithinDeclarationCeiling (m : GlobalModel) (g : CanonGlobal) (owner : Nat)
    (wages housing : Int) : Bool :=
  let employeeRate := if TrGlobal.sgdpEligible g.household owner then 750 else TrTax.rateEmployee
  let wage := if m.year == 2026 then TrGlobal.Y2026.Pit.wageYear26 wages housing employeeRate
    else TrTax.wageYear wages housing employeeRate
  let ceiling := if m.year == 2026 then TrGlobal.Y2026.Pit.wageDeclLimitTL26 else TrTax.wageDeclLimitTL
  decide (wage.base ≤ ceiling * TrTax.KR)

/-- GVK art. 86(1)(b),(c), 2025/2026: "[(a) ve (b) bentlerinde belirtilenler hariç]".
The input confirms fully withheld wages excluded from annual declaration, including the
employer-count conditions. The year's wage-base ceiling is also checked. For typed cash
dividends, the gross pay bound can prove the dividend stays below art. 86(1)(c) even
without excluding the wages. Otherwise the boolean marks a source-only calculation
under arts. 22(3) and 94(6)(b)(i), pending the annual wage facts. Removing wages here
does not change the original wage tax or premiums.
Cash distributions retain art. 94(6)(b)(i)/CK 9286 withholding and art. 22(3)/121 credit. -/
def wageCompanionDividendScenario (m : GlobalModel) (g : CanonGlobal) : Option (CanonGlobal × Bool) := do
  match g.household.adults, TrGlobal.Cover.adultsJ g with
  | [adult], [facts] =>
    let housing := TaxKernel.K.«employerHousingValue».int facts
    if (adult.wages ≤ 0 && housing ≤ 0) || housing < 0 then none else
    let person := (facts.setObjVal! TaxKernel.K.«wages».name (toJson (0 : Int))).setObjVal! TaxKernel.K.«employerHousingValue».name (toJson (0 : Int))
    let rawHousehold := g.household.raw.setObjVal! TaxKernel.K.«adults».name (toJson [person])
    let household := { g.household with adults := [{ adult with wages := 0 }], raw := rawHousehold }
    let raw := if TaxKernel.K.«household».hasEntry g.raw then g.raw.setObjVal! TaxKernel.K.«household».name rawHousehold else rawHousehold
    let dividendScenario := { g with household := household, raw := raw }
    let recordedTrade := housing == 0 && (documentedTradeDividendSource dividendScenario).isSome
    if TaxKernel.K.«article86ExcludedWithheldWages».bool facts then
      if wageWithinDeclarationCeiling m g 0 adult.wages housing then some (dividendScenario, true)
      else if recordedTrade then some (dividendScenario, false) else none
    else if recordedTrade then some (dividendScenario, false)
    else
      let divScenario :=
        if dividendScenario.household.dividends > 0 &&
            dividendScenario.household.dividends ≤ 2 * domesticDividendLimit m then
          domesticAggregateDividendScenario dividendScenario
        else dividendScenario
      let gross := standaloneDomesticCashDividendGross divScenario
      let grossPay := adult.wages + housing + pos (TaxKernel.K.«terminationPayment».int facts)
      -- GVK art. 86(1)(c): include even the potentially exempt pay in this upper bound.
      if divScenario.household.dividends == 0 && divScenario.incomes.all (fun item => item.kind == .dividend) &&
          gross > 0 then
        if 2 * grossPay + gross ≤ 2 * domesticDividendLimit m then some (divScenario, true)
        else if projectDomesticCashDividendWithholding divScenario then some (divScenario, false)
        else none
      else none
  | _, _ => none

def wageTradeDividendScenario (m : GlobalModel) (g : CanonGlobal) : Option (CanonGlobal × Bool × Int × Int) := do
  let (scenario, annualResolved) ← wageCompanionDividendScenario m g
  let (gross, paid) ← documentedTradeDividendSource scenario
  return (scenario, annualResolved, gross, paid)

/-- GVK arts. 22(3), 86(1)(b),(c), 94(6)(b)(i), 96: source withholding is independent
of each owner's wage exclusion and annual declaration; wages themselves are unchanged. -/
def twoOwnerDomesticCashDividends (m : GlobalModel) (g : CanonGlobal) : Option (List Charge × List String) := do
  let household := g.household
  let adults := TrGlobal.Cover.adultsJ g
  if household.adults.length != 2 || adults.length != 2 || g.incomes.length != 2 ||
      household.dividends != 0 || household.interest != 0 || household.rentalIncome != 0 ||
      household.capitalGains != 0 || household.charitable != 0 || household.pensionContributions != 0 ||
      !g.disposals.isEmpty || domesticDividendSettlementRequested g then none else
  let forOwner := fun (owner : Nat) => do
    let adult ← household.adults[owner]?
    let facts ← adults[owner]?
    let item ← (incomeItems g .dividend).find? (fun item => TaxKernel.K.«person».int item.facts (-1) == Int.ofNat owner)
    if !TaxKernel.K.«resident».bool facts || adult.wages < 0 || adult.selfEmployment > 0 ||
        (adult.selfEmployment < 0 && !TaxKernel.K.«article88DomesticTradeLoss».bool facts) ||
        TaxKernel.K.«employerHousingValue».int facts != 0 ||
        !(adult.pension == 0 || (adult.pension > 0 && TaxKernel.K.«article23ExemptSgkPension».bool facts)) ||
        item.foreign || TaxKernel.K.«payer».str item.facts != "company" || !TaxKernel.K.«payerResident».bool item.facts ||
        !TaxKernel.K.«regularDomesticCashDividend».bool item.facts || item.amount ≤ 0 then none else
    let half := item.amount * TrTax.KR / 2
    let net := half + adult.selfEmployment * TrTax.KR
    let limit := domesticDividendLimit m * TrTax.KR
    let label := s!"adult {owner + 1}"
    let sourceEvent := s!"dividend withholding {label}"
    let paid := TaxKernel.K.«withheld».int item.facts (-1)
    if !TaxKernel.K.«withheld».hasEntry item.facts then
      let annualResolved := adult.wages == 0 ||
        (TaxKernel.K.«article86ExcludedWithheldWages».bool facts && TaxKernel.K.«terminationPayment».int facts == 0 &&
          wageWithinDeclarationCeiling m g owner adult.wages 0)
      let taxable := if annualResolved && net > limit then some net else none
      let charges := projectedDomesticCashDividendCharges m "Gelir vergisi: kâr payı"
        "GVK arts. 1, 22(3), 85, 86(1)(b),(c), 88, 103, 121; separate recipient" item.amount taxable
      let notes := if !annualResolved then
          [s!"1100 dividend {label}: annual treatment outside the excluded-wage scenario is not assessed (GVK art. 86(1)(b),(c))"]
        else if half > limit && net ≤ limit then
          [s!"1100 dividend {label}: annual treatment not determined when the owner's own trade loss crosses the Art. 86 threshold (GVK arts. 86, 88)"]
        else if let some base := taxable then projectedDomesticCashDividendNotes m item.amount base
        else []
      -- L057 (reviewer D11): the source charges by id; the relabelled line no longer carries it
      some (charges.map (fun line =>
        let src := line.isId recordedSourceId || line.isId projectedSourceId
        { line with event := if src then sourceEvent else s!"dividend annual {label}", chargeId := if src then none else line.chargeId }), notes)
    else if adult.wages == 0 && half ≤ limit && 0 < paid && paid ≤ item.amount then
      let source := recordedDomesticDividendSourceCharge item.amount paid
        "GVK arts. 22(3), 86(1)(c), 94(6)(b)(i), 96; dividend of identified owner not included in annual return"
      some ([{ source with event := sourceEvent, chargeId := none }], [])
    else none
  let first ← forOwner 0
  let second ← forOwner 1
  some (first.1 ++ second.1, first.2 ++ second.2)

def standaloneDomesticCashDividendNotes (m : GlobalModel) (g : CanonGlobal) : List String :=
  let (g, annualResolved) := (wageCompanionDividendScenario m g).getD (standaloneDividendRecipient g, true)
  let gross := standaloneDomesticCashDividendGross g
  if !annualResolved then
    ["1100 cash dividends: source withholding shown; annual assessment needs the wage-withholding and employer facts under GVK art. 86(1)(b),(c)"]
  else if let some (_, notes) := twoOwnerDomesticCashDividends m g then notes
  else if g.companyOnly then []
  else if g.household.dividends > 0 && payerOf g "dividends" == "" then
    ["1100 dividend aggregate: payer classification needed to determine annual assessment and source withholding"]
  else if g.household.adults.length > 1 &&
      (domesticDividendRentalLossInputs (standaloneDividendRecipient g true)).isNone &&
      (incomeItems g .dividend).any (fun record => TaxKernel.K.«regularDomesticCashDividend».bool record.facts) then
    ["1100 cash dividends: this multi-adult route needs one identified dividend recipient and no other adult income"]
  else if (gross == 0 && domesticDividendRecordGross g == 0) ||
      !(incomeItems g .dividend).any (fun record => TaxKernel.K.«regularDomesticCashDividend».bool record.facts) then []
  else
    let taxable := gross * TrTax.KR / 2
    if domesticDividendSettlementRequested g then
      match standaloneDomesticCashDividendSettlement m g gross with
      | none =>
        ["1100 cash dividends: Art. 121 settlement requires eligible standalone declared dividends above the Art. 86 limit and documented actual tax withheld on each payment"]
      | some paid =>
        let excess := paid - domesticDividendTax m taxable
        if excess > 0 && !domesticDividendRefundConfirmed g then
          [s!"1100 cash dividends: TRY {excess} excess withholding; refund not recognized without confirmation of Art. 121 notice, timely application and approval"]
        else []
    else if (standaloneDomesticCashDividendFinal m g gross).isSome then []
    else if gross == 0 || !projectDomesticCashDividendWithholding g then
      ["1100 cash dividends: projection needs eligible standalone dividends with no actual amounts; final withholding at or below the Art. 86 limit needs actual Turkish withholding on each payment; annual credit needs Art. 121 settlement"]
    else if taxable > domesticDividendLimit m * TrTax.KR then
      projectedDomesticCashDividendNotes m gross taxable
    else []

def exemptSgkRentalDividendAtCutoff (model : GlobalModel) (scenario : CanonGlobal) : Int :=
  let loss := scenario.household.rentalIncome
  if loss < 0 && !domesticDividendSettlementRequested scenario &&
      (domesticDividendRentalLossInputs scenario).isNone &&
      scenario.household.adults.any (fun adult => adult.pension > 0) then
      let gross := standaloneDomesticCashDividendGross scenario loss
    if gross ≤ 2 * domesticDividendLimit model then gross else 0
  else 0

def standaloneDomesticCashDividendAssessment (model : GlobalModel) (scenario : CanonGlobal) : Option (List Charge) :=
  let (scenario, annualResolved) :=
    (wageCompanionDividendScenario model scenario).getD (standaloneDividendRecipient scenario, true)
  let standalone := standaloneDomesticCashDividendGross scenario
  let gross := if standalone > 0 then standalone else exemptSgkRentalDividendAtCutoff model scenario
  if gross ≤ 0 then none else
  if !annualResolved then
    some (projectedDomesticCashDividendCharges model "Gelir vergisi: kâr payı" "" gross none)
  else
  let taxable := gross * TrTax.KR / 2
  let basis := "GVK arts. 22(3), 75(2)(1)-(3), 85, 86(1)(c), 103"
  match standaloneDomesticCashDividendSettlement model scenario gross with
  | some paid =>
    some (domesticDividendSettlementCharges model scenario "Gelir vergisi: kâr payı"
      basis gross taxable (some paid))
  | none =>
    if let some paid := standaloneDomesticCashDividendFinal model scenario gross then
      some [recordedDomesticDividendSourceCharge gross paid
        "GVK arts. 22(3), 86(1)(c), 94(6)(b)(i), 121; dividend is not declared annually; no annual withholding credit"]
    else if projectDomesticCashDividendWithholding scenario then some (standaloneDomesticCashDividendCharges model gross)
    else if taxable > domesticDividendLimit model * TrTax.KR then
      some (domesticDividendSettlementCharges model scenario "Gelir vergisi: kâr payı" basis gross taxable none)
    else none

def homeRentDividendAmounts (m : GlobalModel) (g : CanonGlobal) : Option (Int × Int × Int) := do
  let rent := g.household.rentalIncome
  let facts := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«rent».name
  let allowance := if m.year == 2026 then TrGlobal.Y2026.Pit.rentExemptTL26 else TrTax.rentExemptTL
  let grossLimit := if m.year == 2026 then TrGlobal.Y2026.Pit.rentExemptLimitTL26 else TrTax.rentExemptLimitTL
  if g.entity != .household || rent ≤ allowance || g.household.capitalGains != 0 ||
      g.household.adults.any (fun adult => adult.pension != 0) || TaxKernel.K.«person».int facts (-1) != 0 ||
      !TaxKernel.K.«article21NonWithheldHomeRent».bool facts || !TaxKernel.K.«article74RentalLumpSumElection».bool facts ||
      TaxKernel.K.«article74NoRentalExpenseDeduction».bool facts then none
  else
    let gross := standaloneDomesticCashDividendGross g rent
    if gross ≤ 0 then none else
    let exemption ← match TaxKernel.K.«article21HomeRentExemption».str facts with
      | "eligible" => some (if gross + rent ≤ grossLimit then allowance else 0)
      | "ineligible" => some 0
      | _ => none
    let base := (rent - exemption) * TrTax.KR
    return (gross, rent, base - divR .down (base * TrTax.rentLumpRate) BP)

def homeRentDividendCharges (m : GlobalModel) (g : CanonGlobal) (gross rent netRent : Int) : List Charge :=
  let annualBase := gross * TrTax.KR / 2 + netRent
  if annualBase > domesticDividendLimit m * TrTax.KR then
    let name := "Gelir vergisi: kâr payı ve konut kirası"
    let basis := "GVK arts. 21, 22(3), 74, 85, 86(1)(c), 103, 121"
    if projectDomesticCashDividendWithholding g then
      projectedDomesticCashDividendCharges m name basis gross (some annualBase) rent
    else domesticDividendSettlementCharges m g name basis gross annualBase (domesticDividendRecordedWithholding g true) rent
  else
    let source := if projectDomesticCashDividendWithholding g then
      projectedDomesticCashDividendCharges m "Gelir vergisi: kâr payı" "" gross none
    else if let some paid := positiveDomesticDividendWithholding g true then
      [recordedDomesticDividendSourceCharge gross paid
        "GVK arts. 22(3), 86(1)(c), 94(6)(b)(i), 96; dividend not declared annually"]
    else []
    source ++ [domesticDividendSettlementCharges m g "Gelir vergisi: konut kirası"
      "GVK arts. 21, 74, 85, 86(1)(c), 103; dividend excluded from the return" rent netRent none].flatten

/-- 2 Dec 2026: dividends of a resident from a company outside Türkiye (held text of Kanun 193). GVK art. 22(3)
exempts half only of dividends «Tam mükellef kurumlardan elde edilen»; art. 22(4) (Ek: 27/12/2023-7491/8 md.): of
dividends from companies whose legal and business seat is not in Türkiye half is exempt «bu kurumların ödenmiş
sermayesinin en az %50’sine sahip olunması ve kâr payının ... yıllık gelir vergisi beyannamesinin verilmesi gereken
tarihe kadar Türkiye’ye transfer edilmesi şartıyla» (stated per record by `foreignParticipationHalfExempt`);
art. 86(1)(d): no return for capital income «toplamı ... (22.000 TL) aşmayan, tevkifata ve istisna uygulamasına konu
olmayan». Otherwise the dividend is declared in full on the art. 103 tariff. Route: 2026, one adult with no wages,
trade or pension and no other capital income, every dividend foreign (an `incomes` record with foreign true, or the
aggregate with payerResident false). The credit for foreign tax (art. 123) is not applied on this line. -/
def foreignDividendCharges (m : GlobalModel) (g : CanonGlobal) : Option (List Charge) :=
  let h := g.household
  let items := incomeItems g .dividend
  let isForeign := fun (item : IncomeItem) => item.foreign ||
    (TaxKernel.K.«payerResident».hasEntry item.facts && !TaxKernel.K.«payerResident».bool item.facts)
  if m.year != 2026 || g.companyOnly || items.isEmpty || !items.all isForeign ||
      h.adults.length != 1 || h.adults.any (fun a => a.wages != 0 || a.selfEmployment != 0 || a.pension != 0) ||
      h.interest != 0 || h.rentalIncome != 0 || h.capitalGains != 0 || !g.disposals.isEmpty then none else
  let half := fun (item : IncomeItem) => TaxKernel.K.«foreignParticipationHalfExempt».bool item.facts
  let gross := (items.map (·.amount)).foldl (· + ·) 0
  let taxable := (items.map fun item => if half item then item.amount * TrTax.KR / 2 else item.amount * TrTax.KR).foldl (· + ·) 0
  if !items.any half && gross ≤ 22000 then some [] else
  some [charge .pit "Gelir vergisi: yurt dışı kâr payı" gross (fun _ => TrTax.toTL taxable)
    (fun _ => domesticDividendTax m taxable)
    (statute := "GVK arts. 22(3), 22(4), 75(2)(1)-(3), 85, 86(1)(d), 103; foreign tax credit of art. 123 not applied here")]

/-- GVK 22(3): half of dividends from an explicitly resident corporate payer is taxable. -/
def domesticDividendCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if let some foreignCharges := foreignDividendCharges m g then foreignCharges else
  let g := domesticTradeDividendScenario g
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«dividends».name
  let limit := domesticDividendLimit m
  let wageTrade := wageTradeDividendScenario m g
  if let some assessment := standaloneDomesticCashDividendAssessment m g then assessment
  else if let some (taxes, _) := twoOwnerDomesticCashDividends m g then taxes
  else if let some (_, false, gross, paid) := wageTrade then
    [recordedDomesticDividendSourceCharge gross paid
      "GVK arts. 22(3), 86(1)(b),(c), 94(6)(b)(i), 121; documented withholding only, annual wage treatment unconfirmed"]
  else if g.household.dividends == 0 then
    let g := if let some (scenario, true, _, _) := wageTrade then scenario else g
    match domesticDividendTradeLossBase m g with
    | some (gross, taxable) =>
      let name := "Gelir vergisi: kâr payı ve ticari zarar"
      let basis := "GVK arts. 22(3), 75(2)(1)-(3), 85, 86(1)(c), 88, 103"
      if projectDomesticCashDividendWithholding g then
        projectedDomesticCashDividendCharges m name (basis ++ ", 121") gross (some taxable)
      else
        domesticDividendSettlementCharges m g name basis gross taxable (domesticDividendRecordedWithholding g true)
    | none =>
      if let some (gross, paid) := domesticDividendTradeLossFinal m g then
        [recordedDomesticDividendSourceCharge gross paid
          "GVK arts. 22(3), 94(6)(b)(i), 96; documented source withholding, no annual settlement calculated"]
      else if let some gross := domesticDividendTradeLossProjectedGross m g then
        projectedDomesticCashDividendCharges m "Gelir vergisi: kâr payı ve ticari zarar" "" gross none
      else
      let gross := domesticDividendRecordGross g
      if gross ≤ 2 * limit then [] else
      let taxable := gross * TrTax.KR / 2
      [flatCharge .pit "Gelir vergisi: kâr payı" (domesticDividendTax m taxable) (base := gross)
        (statute := "GVK arts. 22(3), 75(2)(1)-(3), 85, 86(1)(c), 103; annual assessment before withholding credit")]
  else if pos g.household.dividends / 2 ≤ limit || payerOf g "dividends" != "company" || !TaxKernel.K.«payerResident».bool p false then [] else
  [flatCharge .pit "Gelir vergisi: kâr payı"
    (stackedFrom m args g "selfEmployment" [] (split g (pos g.household.dividends / 2)))
    (base := pos g.household.dividends)
    (statute := "GVK 193 md. 22(3), 75(1)-(3), 103: resident corporate dividends half taxable, assessed at the income tariff; withholding is creditable")]

def personalInterestRecords (g : CanonGlobal) (allowLoss : Bool)
    (additionalKind : IncomeKind := .interest) : Option (List IncomeItem) :=
  let h := g.household
  let items := incomeItems g .interest
  match h.adults, TrGlobal.Cover.adultsJ g with
  | [adult], [facts] =>
    if TaxKernel.K.«resident».bool facts && adult.wages == 0 && adult.pension == 0 &&
        (adult.selfEmployment == 0 || (allowLoss && adult.selfEmployment < 0)) &&
        TaxKernel.K.«employerHousingValue».int facts == 0 && h.interest == 0 && h.dividends == 0 &&
        (h.rentalIncome == 0 || (allowLoss && h.rentalIncome < 0)) &&
        h.capitalGains == 0 && h.charitable == 0 && h.pensionContributions == 0 &&
        !items.isEmpty && g.incomes.all (fun item =>
          (item.kind == .interest || item.kind == additionalKind) && item.person == 0 &&
          decide (0 ≤ item.amount)) && items.all (fun item => !item.foreign &&
          TaxKernel.K.«payerResident».bool item.facts && TaxKernel.K.«outsideBusinessActivity».bool item.facts) then some items
    else none
  | _, _ => none

def ordinaryLoanInterestItem (item : IncomeItem) : Bool :=
  TaxKernel.K.«payer».str item.facts == "company" && TaxKernel.K.«instrument».str item.facts == "loan"

def ordinaryLoanNetAmount (items : List IncomeItem) : Int :=
  pos (isum (items.map (·.amount)) -
    isum (items.map (fun item => pos (TaxKernel.K.«article78CollectionCosts».int item.facts))))

def ordinaryLoanInterestNet (g : CanonGlobal) (additionalKind : IncomeKind := .interest) : Option Int := do
  let items ← personalInterestRecords g false additionalKind
  if g.incomes.all (fun item => item.kind != .interest || item.withheld == 0) &&
      items.all ordinaryLoanInterestItem then some (ordinaryLoanNetAmount items)
  else none

def ordinaryLoanInterestLimit (m : GlobalModel) : Int := if m.year == 2026 then 22000 else 18000

def confirmedWorkplaceRent (scenario : CanonGlobal) : Option (Int × Json) :=
  match scenario.incomes.zipIdx.filter (fun pair => pair.1.kind == .rent) with
  | [(rent, index)] =>
    let facts := (TaxKernel.K.«incomes».arr scenario.raw).toList.getD index Json.null
    if !scenario.companyOnly && scenario.disposals.isEmpty && rent.person == 0 && rent.amount > 0 && !rent.foreign &&
        rent.withheld == 0 && TaxKernel.K.«outsideBusinessActivity».bool facts &&
        TaxKernel.K.«article86NonWithheldWorkplaceRent».bool facts then some (rent.amount, facts)
    else none
  | _ => none

def workplaceRentLoanBase (g : CanonGlobal) : Option Int := do
  let loan ← ordinaryLoanInterestNet g .rent
  let (rent, facts) ← confirmedWorkplaceRent g
  if loan > 0 && (incomeItems g .interest).all (fun item => TaxKernel.K.«article78CollectionCosts».int item.facts == 0) &&
      TaxKernel.K.«article74NoRentalExpenseDeduction».bool facts then some (loan + rent)
  else none

def workplaceLumpRentGross (scenario : CanonGlobal) : Option Int := do
  let household := scenario.household
  match scenario.incomes, household.adults, TrGlobal.Cover.adultsJ scenario with
  | [_], [adult], [person] => do
    let (rent, facts) ← confirmedWorkplaceRent scenario
    if TaxKernel.K.«resident».bool person && TaxKernel.K.«employerHousingValue».int person == 0 &&
        adult.wages == 0 && adult.pension == 0 && adult.selfEmployment == 0 &&
        household.interest == 0 && household.dividends == 0 && household.rentalIncome == 0 && household.capitalGains == 0 &&
        household.charitable == 0 && household.pensionContributions == 0 &&
        TaxKernel.K.«article74RentalLumpSumElection».bool facts && !TaxKernel.K.«article74NoRentalExpenseDeduction».bool facts then
      some rent
    else none
  | _, _, _ => none

def workplaceLumpRentCharges (model : GlobalModel) (scenario : CanonGlobal) : List Charge :=
  match workplaceLumpRentGross scenario with
  | none => []
  | some gross =>
    if gross ≤ ordinaryLoanInterestLimit model then [] else
      let grossKR := gross * TrTax.KR
      let taxable := grossKR - divR .down (grossKR * TrTax.rentLumpRate) BP
      [flatCharge .pit "Income tax on workplace rent with flat expenses"
        (domesticDividendTax model taxable) (base := TrTax.toTL taxable)
        (statute := "GVK arts. 70–74, 85, 86(1)(d), 94, 103: gross filing test, elected flat expenses")]

def workplaceRentLoanCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  match workplaceRentLoanBase g with
  | none => []
  | some base =>
    if base ≤ ordinaryLoanInterestLimit m then [] else
      [flatCharge .pit "Income tax on workplace rent and ordinary loan interest"
        (domesticDividendTax m (base * TrTax.KR)) (base := base)
        (statute := "GVK arts. 70–75, 78, 85, 86(1)(d), 94, 103: aggregate non-withheld, non-exempt income")]

def mixedDividendLoanAmounts (m : GlobalModel) (g : CanonGlobal) : Option (Int × Int × Int) := do
  let loan ← ordinaryLoanInterestNet g .dividend
  let dividends := domesticDividendRecordGross g 0 0 true
  let taxable := dividends * TrTax.KR / 2 + loan * TrTax.KR
  if dividends > 0 && loan > ordinaryLoanInterestLimit m &&
      g.disposals.isEmpty && (incomeItems g .dividend).all (fun item =>
        TaxKernel.K.«regularDomesticCashDividend».bool item.facts) then
    some (dividends, loan, taxable)
  else none

def mixedDividendLoanBase (m : GlobalModel) (g : CanonGlobal) : Option (Int × Int × Int) := do
  let (dividends, loan, taxable) ← mixedDividendLoanAmounts m g
  if taxable > domesticDividendLimit m * TrTax.KR then some (dividends, loan, taxable) else none

def mixedDividendLoanFinal (m : GlobalModel) (g : CanonGlobal) : Option (Int × Int × Int) := do
  let (dividends, loan, taxable) ← mixedDividendLoanAmounts m g
  if taxable ≤ domesticDividendLimit m * TrTax.KR then
    return (dividends, loan, ← positiveDomesticDividendWithholding g true)
  else none

def mixedDividendLoanCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  match mixedDividendLoanBase m g with
  | none =>
    match mixedDividendLoanFinal m g with
    | none => []
    | some (dividends, loan, paid) =>
      [recordedDomesticDividendSourceCharge dividends paid
        "GVK arts. 22(3), 86(1)(c), 94(6)(b)(i), 121; dividend excluded from annual return; no annual withholding credit",
        flatCharge .pit "Income tax on ordinary loan interest" (domesticDividendTax m (loan * TrTax.KR)) (base := loan)
          (statute := "GVK arts. 75(2)(6), 78, 85, 86(1)(c)-(d), 103; annual assessment excludes dividends")]
  | some (dividends, loan, taxable) =>
    domesticDividendSettlementCharges m g "Gelir vergisi: kâr payı ve alacak faizi"
      "GVK arts. 22(3), 75(2)(1)-(3), 75(2)(6), 78, 85, 86(1)(c)-(d), 103" dividends taxable
      (domesticDividendRecordedWithholding g true) loan

def mixedDividendLoanNotes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if g.companyOnly || !domesticDividendSettlementRequested g then [] else
  match mixedDividendLoanBase m g with
  | none =>
    if (mixedDividendLoanFinal m g).isSome then
      ["1100 dividends and receivable interest: dividends excluded from the return cannot receive Art. 121 credit or refund"]
    else []
  | some (_, _, taxable) =>
    match domesticDividendRecordedWithholding g true with
    | none =>
      ["1100 dividends and receivable interest: Art. 121 settlement needs a confirmed declaration and documented actual tax withheld on each dividend payment"]
    | some paid =>
      let excess := paid - domesticDividendTax m taxable
      if excess > 0 && !domesticDividendRefundConfirmed g then
        [s!"1100 dividends and receivable interest: TRY {excess} excess withholding; refund not recognized without confirmation of Art. 121 notice, timely application and approval"]
      else []

def privateDomesticBankDepositPayments (g : CanonGlobal) : Option (List IncomeItem × List Income) :=
  let adults := TrGlobal.Cover.adultsJ g
  let items := incomeItems g .interest
  let payments := g.incomes.filter (·.kind == .interest)
  if !g.companyOnly && g.household.interest == 0 && !items.isEmpty &&
      adults.length == g.household.adults.length &&
      items.all (fun item => privateDomesticBankDepositItem item &&
        (adults.length == 1 || decide (0 ≤ TaxKernel.K.«person».int item.facts (-1)))) &&
      payments.all (fun payment => TaxKernel.K.«resident».bool (adults.getD payment.person Json.null) &&
        decide (0 ≤ payment.amount)) then some (items, payments)
  else none

def documentedBankDepositWithholding (g : CanonGlobal) : Option (Int × Int) := do
  let (items, payments) ← privateDomesticBankDepositPayments g
  if payments.all (fun payment => if payment.amount == 0 then payment.withheld == 0
      else decide (0 < payment.withheld ∧ payment.withheld ≤ payment.amount)) then
    some (isum (items.map (·.amount)), isum (payments.map (·.withheld)))
  else none

/-- GVK provisional art. 67(4), (7): convert a classified aggregate bank receipt to one payment;
unclassified totals remain unassessed. -/
def bankDepositScenario (g : CanonGlobal) : CanonGlobal :=
  let gross := g.household.interest
  let facts := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  if gross ≤ 0 || !g.incomes.isEmpty || g.household.adults.length != 1 || TaxKernel.K.«foreign».bool facts then g else
  match facts with
  | .obj _ =>
    let record := ((facts.setObjVal! TaxKernel.K.«kind».name (toJson "interest")).setObjVal! TaxKernel.K.«person».name (toJson (0 : Nat))).setObjVal! TaxKernel.K.«amount».name (toJson gross)
    let household := { g.household with interest := 0, raw := g.household.raw.setObjVal! TaxKernel.K.«interest».name (toJson (0 : Int)) }
    { g with household := household, incomes := [{ kind := .interest, person := 0, amount := gross, withheld := pos (TaxKernel.K.«withheld».int facts) }], raw := g.raw.setObjVal! TaxKernel.K.«incomes».name (toJson [record]) }
  | _ => g

/-- Calendar date validation for the two supported years; both are non-leap years. -/
def depositDateKey (value : String) : Option Nat := do
  match value.splitOn "-" with
  | [ys, ms, ds] =>
    let year ← ys.toNat?
    let month ← ms.toNat?
    let day ← ds.toNat?
    let last := if month == 2 then 28 else if ([4, 6, 9, 11] : List Nat).contains month then 30 else 31
    if ys.length != 4 || ms.length != 2 || ds.length != 2 ||
        (year != 2025 && year != 2026) || month < 1 || month > 12 || day < 1 || day > last then none
    else some (year * 10000 + month * 100 + day)
  | _ => none

/-- GVK temporary art. 67(4),(7),(17); CK 9487 arts. 3, 5(b); CK 10041 arts. 2, 3(b).
The post-9-July 2025 provision says “vadesiz ve özel cari hesaplara ödenecek faizler”
and, separately, “açılan veya vadesi yenilenen vadeli hesaplara”. For ordinary TRY deposits,
explicit demand status uses paid date; stated one-to-six-month terms use opening/renewal.
Demand payments before 1 February 2025, longer terms and special products are outside the projection. -/
def ordinaryShortTryDepositRate (g : CanonGlobal) (item : IncomeItem) : Option Int := do
  let facts := item.facts
  let term := TaxKernel.K.«depositTermMonths».int facts (-1)
  -- 2026 key: an ordinary lira deposit record with neither term nor dates is read as a demand account paid in 2026
  -- (17.5 %, CK 10041 arts. 2, 3 (b)), as the household aggregate is.
  if g.year == 2026 && term < 0 && !TaxKernel.K.«date».hasEntry facts && !TaxKernel.K.«depositOpenedOrRenewedOn».hasEntry facts
      && privateDomesticBankDepositItem item && TaxKernel.K.«ordinaryTryDeposit».bool facts && TaxKernel.K.«depositCurrency».str facts == "TRY"
      && !TaxKernel.K.«withheld».hasEntry facts then some 1750 else
  if !privateDomesticBankDepositItem item || !TaxKernel.K.«ordinaryTryDeposit».bool facts ||
      TaxKernel.K.«depositCurrency».str facts != "TRY" || term < 0 || term > 6 ||
      TaxKernel.K.«withheld».hasEntry facts || (g.year != 2025 && g.year != 2026) then none
  else if term == 0 then
    let date := if TaxKernel.K.«date».hasEntry facts then TaxKernel.K.«date».str facts else TaxKernel.K.«date».str g.raw
    -- A demand account opened on or after 2025-07-09 can only be paid interest from that day on (CK 10041 art. 3 (b)):
    -- without a payment date the opening date settles the rate.
    let paid ← match depositDateKey date with
      | some p => some p
      | none => if g.year == 2026 then some 20260101 else -- every payment of 2026 on a demand account is after 2025-07-09
        match depositDateKey (TaxKernel.K.«depositOpenedOrRenewedOn».str facts) with
        | some o => if o ≥ 20250709 then some (max o (g.year * 10000 + 101)) else none
        | none => none
    -- GVK temporary art. 67(4); CK 10041 arts. 2, 3(b): the demand rate changes on the payment date.
    if paid / 10000 != g.year || paid < 20250201 then none
    else some (if paid < 20250709 then 1500 else 1750)
  else
    let opened ← depositDateKey (TaxKernel.K.«depositOpenedOrRenewedOn».str facts)
    if opened < 20250201 || (g.year == 2025 && opened ≥ 20260000) then none
    else some (if opened < 20250709 then 1500 else 1750)

def projectedShortTryDepositWithholding (g : CanonGlobal) : Option (Int × Int) := do
  let (items, _) ← privateDomesticBankDepositPayments g
  let rates ← items.mapM (ordinaryShortTryDepositRate g)
  let gross := isum (items.map (·.amount))
  let tax := TrTax.toTL (isum ((items.zip rates).map fun (item, rate) =>
    divR .down (item.amount * TrTax.KR * rate) BP))
  some (gross, tax)

def homeRentBankDepositBase (m : GlobalModel) (g : CanonGlobal) : Option (Nat × Int) := do
  let g := bankDepositScenario g
  let household := g.household
  let adults := TrGlobal.Cover.adultsJ g
  let rent := household.rentalIncome
  let facts := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«rent».name
  let owner := TaxKernel.K.«person».int facts (-1)
  let allowance := if m.year == 2026 then TrGlobal.Y2026.Pit.rentExemptTL26 else TrTax.rentExemptTL
  let limit := if m.year == 2026 then TrGlobal.Y2026.Pit.rentExemptLimitTL26 else TrTax.rentExemptLimitTL
  let (items, payments) ← privateDomesticBankDepositPayments g
  let gross := rent + isum (payments.map (·.amount))
  if g.entity != .household || rent ≤ allowance || gross ≤ limit || owner < 0 ||
      owner ≥ Int.ofNat household.adults.length || household.adults.length > 2 ||
      items.length != g.incomes.length || !payments.all (fun payment => payment.person == owner.toNat) ||
      !household.adults.all (fun adult => adult.wages == 0 && adult.selfEmployment == 0 && adult.pension == 0) ||
      !adults.all (fun adult => TaxKernel.K.«resident».bool adult && TaxKernel.K.«employerHousingValue».int adult == 0) ||
      household.dividends != 0 || household.capitalGains != 0 || household.charitable != 0 ||
      household.pensionContributions != 0 || !g.disposals.isEmpty || TaxKernel.K.«foreign».bool facts ||
      !TaxKernel.K.«article21NonWithheldHomeRent».bool facts || !TaxKernel.K.«article74RentalLumpSumElection».bool facts ||
      TaxKernel.K.«article74NoRentalExpenseDeduction».bool facts then none
  else some (owner.toNat, if m.year == 2026 then TrGlobal.Y2026.Pit.rentNet26 rent gross else TrTax.rentNet rent gross)

def homeRentBankDepositCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  match homeRentBankDepositBase m g with
  | none => []
  | some (owner, taxable) =>
    [flatCharge .pit "Gelir vergisi: konut kirası" (domesticDividendTax m taxable)
      (event := s!"adult {owner + 1} residential rent") (base := TrTax.toTL taxable)
      (statute := "GVK arts. 21, 74, 85, 103; gross bank interest counts for the residential exemption limit; provisional art. 67(7) interest remains outside annual tax")]

def homeRentProfessionalLossBase (g : CanonGlobal) : Option Int := do
  let household := g.household
  let rent := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«rent».name
  match household.adults, TrGlobal.Cover.adultsJ g with
  | [adult], [facts] =>
    if g.entity == .household && TaxKernel.K.«resident».bool facts && adult.wages == 0 &&
        TaxKernel.K.«employerHousingValue».int facts == 0 && adult.selfEmployment < 0 &&
        TaxKernel.K.«article88DomesticProfessionalLoss».bool facts &&
        (adult.pension == 0 || (adult.pension > 0 && TaxKernel.K.«article23ExemptSgkPension».bool facts)) &&
        household.rentalIncome > 0 && TaxKernel.K.«person».int rent (-1) == 0 && !TaxKernel.K.«foreign».bool rent &&
        TaxKernel.K.«article21NonWithheldHomeRent».bool rent && TaxKernel.K.«article74NetActualExpensesConfirmed».bool rent &&
        !TaxKernel.K.«article74RentalLumpSumElection».bool rent && !TaxKernel.K.«article74NoRentalExpenseDeduction».bool rent &&
        household.interest == 0 && household.dividends == 0 && household.capitalGains == 0 &&
        household.charitable == 0 && household.pensionContributions == 0 && g.incomes.isEmpty && g.disposals.isEmpty then
      some (pos (household.rentalIncome + adult.selfEmployment))
    else none
  | _, _ => none

def homeRentProfessionalLossCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  match homeRentProfessionalLossBase g with
  | none => []
  | some taxable =>
    [flatCharge .pit "Gelir vergisi: konut kirası ve mesleki zarar" (domesticDividendTax m (taxable * TrTax.KR))
      (event := "annual residential rent and professional loss") (base := taxable)
      (statute := "GVK arts. 21, 23(11), 74, 85, 88, 103; supplied net residential rent and deductible current-year professional loss")]

def recordedBankDepositCharge (gross paid : Int) : Charge :=
  flatCharge .pit "Gelir vergisi: mevduat faizi tevkifatı (belgelenen)" paid
    (event := "bank deposit withholding") (base := gross)
    (statute := "GVK art. 75(7), provisional art. 67(4), (7), (19); documented final withholding, no annual assessment")

/-- The household aggregate `interest` with nothing said about its payer (no `incomePayers.interest`, no interest
record), 2026 key: read as interest on ordinary lira bank deposits on demand or of up to six months paid in 2026. GVK
geçici madde 67 (4): "75 inci maddenin ikinci fıkrasının (7), (12) ve (14) numaralı bentlerinde yazılı menkul sermaye
iratlarından ödemeyi yapanlarca %15 oranında vergi tevkifatı yapılır", the rate set by decision: CK 10041 arts. 2,
3 (b) (17.5 % on demand and up-to-six-month deposits from 2025-07-09; 15 % to one year, 10 % beyond), in force to
31 December 2030 by CK 10680; para. (7): no annual return for the withheld income. Longer terms, other currencies
and other payers are stated with the interest records. -/
def aggregateDepositCharge26 (g : CanonGlobal) : List Charge :=
  let gross := g.household.interest
  let stated := match (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name with | .obj _ => true | _ => false
  if g.year != 2026 || gross ≤ 0 || stated || g.incomes.any (fun i => i.kind == .interest) then [] else
  [flatCharge .pit "Gelir vergisi: mevduat faizi tevkifatı (hesaplanan)" (TrTax.toTL (divR .down (gross * TrTax.KR * 1750) BP))
    (event := "bank deposit withholding") (base := gross)
    (statute := "GVK geçici madde 67 (4), (7); CK 10041 arts. 2, 3 (b), CK 10680: household interest with no payer stated is read as ordinary lira deposits on demand or up to six months paid in 2026: 17.5 % final withholding")]

def bankDepositInterestCharges (g0 : CanonGlobal) : List Charge :=
  if g0.companyOnly then [] else -- GVK temporary art. 67(7): this branch covers private personal receipts.
  let g := bankDepositScenario g0
  match documentedBankDepositWithholding g with
  | some (gross, paid) => [recordedBankDepositCharge gross paid]
  | none =>
    match projectedShortTryDepositWithholding g with
    | none => aggregateDepositCharge26 g0
    | some (gross, tax) =>
      [flatCharge .pit "Gelir vergisi: mevduat faizi tevkifatı (hesaplanan)" tax
        (event := "bank deposit withholding") (base := gross)
        (statute := "GVK temporary art. 67(4),(7),(17); CK 9487 arts. 3, 5(b), CK 10041 arts. 2, 3(b); ordinary TRY demand deposit by payment date from 2025-02-01 or one-to-six-month deposit by opening/renewal; final withholding, no annual assessment")]

def privateListedShareAndRentNotes (g : CanonGlobal) : List String :=
  if (g.household.capitalGains > 0 || !g.disposals.isEmpty) && (documentedBankDepositWithholding g).isSome then
    if g.household.rentalIncome < 0 then
      ["1100 share disposal and rental deficit: separate securities taxation and rental-loss eligibility are not assessed by the bank withholding rule"]
    else
      ["1100 securities disposal: not assessed by the separate bank withholding rule"]
  else []

def separateDepositDividendGross (model : GlobalModel) (scenario : CanonGlobal) : Option Int := do
  let rental := scenario.household.rentalIncome
  let allowRentalLoss := rental < 0 && domesticDividendFlag scenario "article88DomesticRentalExpenseLoss"
  let deposits ← personalInterestRecords scenario allowRentalLoss .dividend
  let dividend := domesticDividendRecordGross scenario 0 rental true
  if dividend > 0 && standaloneDomesticCashDividendGross scenario == 0 &&
      (domesticDividendRentalLossInputs scenario).isNone &&
      dividend ≤ 2 * domesticDividendLimit model && scenario.disposals.isEmpty &&
      !domesticDividendSettlementRequested scenario && deposits.all documentedBankDepositItem &&
      scenario.incomes.all (fun item => item.amount > 0 || item.withheld == 0) &&
      (incomeItems scenario .dividend).all (fun item => TaxKernel.K.«regularDomesticCashDividend».bool item.facts) then
    some dividend
  else none

def separateDepositDividendCharges (model : GlobalModel) (scenario : CanonGlobal) : List Charge :=
  match separateDepositDividendGross model scenario with
  | none => []
  | some dividend =>
    if let some paid := positiveDomesticDividendWithholding scenario true then
      [recordedDomesticDividendSourceCharge dividend paid
        "GVK arts. 22(3), 86(1)(c), 94(6)(b)(i), 121; dividend not declared; covered bank deposit source separate"]
    else if projectDomesticCashDividendWithholding scenario then
      standaloneDomesticCashDividendCharges model dividend
    else []

def separateDepositDividendNotes (model : GlobalModel) (scenario : CanonGlobal) : List String :=
  if !scenario.companyOnly && (incomeItems scenario .dividend).any (fun item => item.amount > 0) &&
      (documentedBankDepositWithholding scenario).isSome && standaloneDomesticCashDividendGross scenario == 0 &&
      (domesticDividendTradeLossBase model scenario).isNone &&
      (domesticDividendTradeLossFinal model scenario).isNone &&
      (domesticDividendTradeLossProjectedGross model scenario).isNone &&
      (domesticDividendRentalLossInputs scenario).isNone &&
      (separateDepositDividendGross model scenario).isNone then
    ["1100 dividends with bank deposits: documented bank withholding is separate; the dividend and any loss are not assessed by this route"]
  else []

def mixedDepositLoanAmounts (g : CanonGlobal) : Option (Int × Int × Int) := do
  let items ← personalInterestRecords g false
  let loans := items.filter ordinaryLoanInterestItem
  let deposits := items.filter documentedBankDepositItem
  let withheld := fun (item : IncomeItem) => TaxKernel.K.«withheld».int item.facts
  if g.disposals.isEmpty && !loans.isEmpty && !deposits.isEmpty &&
      loans.length + deposits.length == items.length && loans.all (fun item => withheld item == 0) &&
      deposits.all (fun item => decide (0 < withheld item ∧ withheld item ≤ item.amount)) &&
      g.incomes.all (fun item => item.amount > 0 || item.withheld == 0) then
    some (ordinaryLoanNetAmount loans, isum (deposits.map (·.amount)), isum (deposits.map withheld))
  else none

def mixedDepositLoanCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  match mixedDepositLoanAmounts g with
  | none => []
  | some (loan, gross, paid) =>
    recordedBankDepositCharge gross paid ::
      (if loan ≤ ordinaryLoanInterestLimit m then [] else
        [flatCharge .pit "Income tax on ordinary loan interest" (domesticDividendTax m (loan * TrTax.KR))
          (base := loan) (statute := "GVK arts. 75(2)(6), 78, 85, 86(1)(d), 103 and provisional art. 67(7); deposit withheld separately")])

/-- Ordinary receivable interest outside business activity (GVK 193 arts. 75(6), 78(2)-(3), 85, 86(1)(d), 103).
The annual declaration limit per resident person is 18,000 TRY in 2025 (GVGT 329 art. 3(2)(i):
"tevkifata ve istisnaya konu olmayan menkul ve gayrimenkul sermaye iratlarına ilişkin beyanname verme sınırı 18.000 TL")
and 22,000 TRY in 2026 (GVGT 332 art. 3(2)(i): same operative words, "22.000 TL").
Only an explicitly identified ordinary resident-company loan outside a business activity is selected.
The separate bond and deposit categories of GVK art. 75(5),(7) are not assigned this art. 75(6) rule. Eligible collection costs/taxes
under art. 78 are an input amount, default zero. Other non-withheld income in the art. 86(1)(d) aggregate is not
assessed here, so a person below the interest-only limit may require separate assessment. The record route is limited
to standalone personal income of one resident recipient without withholding. -/
def ordinaryLoanInterestCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  let instrument := TaxKernel.K.«instrument».str p
  let gross := pos g.household.interest
  let costs := min gross (pos (TaxKernel.K.«article78CollectionCosts».int p))
  let net := gross - costs
  let limit := ordinaryLoanInterestLimit m
  let assessable := (split g net).filter (fun pair => pair.2 > limit)
  let statute := if m.year == 2026 then
    "GVK 193 arts. 75(6), 78(2)-(3), 85, 86(1)(d), 103; GVGT 332 art. 3(2)(i): 2026 declaration limit 22,000 TRY per person, general tariff"
  else
    "GVK 193 arts. 75(6), 78(2)-(3), 85, 86(1)(d), 103; GVGT 329 art. 3(2)(i): 2025 declaration limit 18,000 TRY per person, general tariff"
  match ordinaryLoanInterestNet g with
  | some net =>
    if net ≤ limit then [] else
      let taxable := net * TrTax.KR
      let tax := if m.year == 2026 then TrGlobal.Y2026.Pit.genT26 taxable else TrTax.genT taxable
      [flatCharge .pit "Income tax on ordinary loan interest" (TrTax.toTL tax) (base := net) (statute := statute)]
  | none =>
    if gross == 0 || payerOf g "interest" != "company" || !TaxKernel.K.«payerResident».bool p false ||
        !TaxKernel.K.«recipientResident».bool p true || !TaxKernel.K.«outsideBusinessActivity».bool p true ||
        instrument != "loan" || assessable.isEmpty then [] else
      [flatCharge .pit "Income tax on ordinary loan interest"
        (stackedFrom m args g "selfEmployment" [] assessable)
        (base := isum (assessable.map (·.2))) (statute := statute)]

def interestUnsupported (m : GlobalModel) (g : CanonGlobal) : List String :=
  let p := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name
  if g.companyOnly || !(bankDepositInterestCharges g).isEmpty then [] else
  (if g.household.interest ≤ 0 ||
      (payerOf g "interest" == "company" && TaxKernel.K.«payerResident».bool p false &&
       TaxKernel.K.«recipientResident».bool p true && TaxKernel.K.«outsideBusinessActivity».bool p true &&
       TaxKernel.K.«instrument».str p == "loan") then [] else
    ["1100 investment interest: income class or payer/recipient conditions are not established for this country rule (GVK art. 75(5)-(7), 86)"]) ++
  (if (g.incomes.any (fun item => item.kind == .interest && decide (0 < item.amount))) &&
      (ordinaryLoanInterestNet g).isNone && (documentedBankDepositWithholding g).isNone &&
      (mixedDividendLoanBase m g).isNone && (mixedDividendLoanFinal m g).isNone &&
      (mixedDepositLoanAmounts g).isNone && (workplaceRentLoanBase g).isNone then
    ["1100 interest records: confirm the owner, covered domestic loan or deposit classification and actual Turkish deposit withholding per payment (GVK arts. 75(6)-(7), 86 and provisional art. 67)"] else [])

/-- Full months of ordinary art. 4(1)(b) coverage assessed at the floor, and the subset that qualifies for art. 81(j).
The input states insurance, basis and relief eligibility, not income. Zero month inputs retain the fallback. -/
def independentMonths (g : CanonGlobal) (index : Nat) : Int × Int :=
  let facts := (TrGlobal.Cover.adultsJ g).getD index Json.null
  (TaxKernel.K.«sgkIndependentFloorMonths».int facts, TaxKernel.K.«sgkIndependentReliefMonths».int facts)

def independentFloorValid (wages months relief : Int) : Bool :=
  decide (wages ≤ 0 ∧ 1 ≤ months ∧ months ≤ 12 ∧ 0 ≤ relief ∧ relief ≤ months)

/-- Art. 80(2)(a) sets the undeclared base at “prime esas günlük kazanç alt sınırının otuz katı”.
Art. 81(g) sums (a) long-term “%20’sidir” (2025), “%21’idir” (2026, Law 7566 art. 23),
(c) short-term “%2,25’idir” and (f) health “%12,5’idir”; (j) reduces the long-term premium by
“beş puanlık kısmına isabet eden tutar” for eligible months. Art. 82 anchors the floor to the year's minimum wage. -/
def independentWorkerCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  let floor := if m.year == 2026 then TrGlobal.Y2026.Pit.minWage26 else TrTax.minWage
  let rate := (if m.year == 2026 then 2100 else 2000) + 225 + 1250
  let monthly := fun bp => divR .halfUp (bp * floor) BP
  g.household.adults.zipIdx.filterMap fun (adult, index) =>
    let (months, relief) := independentMonths g index
    let facts := (TrGlobal.Cover.adultsJ g).getD index Json.null
    let continuingOldAgePension := adult.pension > 0 && adult.wages == 0 &&
      TaxKernel.K.«sgkArticle6NContinuingOldAgePension».bool facts
    let event := s!"adult {index + 1}"
    if months == 0 && relief == 0 then
      -- 5510 art. 4(1)(b), 80(2)(a): the floor applies to an active proprietor whatever the sign of the reported profit
      if adult.selfEmployment ≠ 0 ∧ adult.wages ≤ 0 ∧ ¬continuingOldAgePension then
        some (flatCharge .sscSelf "4/1-b sigortalı primi (Bağ-Kur, alt sınır)"
          (if m.year == 2026 then 121881 else 92840) (event := event) (level := .social)
          (statute := "5510 arts. 80–82: estimated full-year minimum with art. 81(j) relief")
          (base := if 0 < adult.selfEmployment then pos adult.selfEmployment else TrTax.toTL (12 * floor)))
      else none
    else if independentFloorValid adult.wages months relief then
      let premium := (months - relief) * monthly rate + relief * monthly (rate - 500)
      some (flatCharge .sscSelf "4/1-b sigortalı primi (Bağ-Kur, alt sınır)" (TrTax.toTL premium)
        (event := event) (level := .social) (base := TrTax.toTL (months * floor))
        (statute := "5510 arts. 4(1)(b), 80(2)(a), 81(a),(c),(f),(g),(j), 82; stated floor and relief months"))
    else none

def independentFloorNotes (g : CanonGlobal) : List String :=
  if !g.companyOnly && g.household.adults.zipIdx.any (fun (adult, index) =>
      let (months, relief) := independentMonths g index
      (months != 0 || relief != 0) && !independentFloorValid adult.wages months relief) then
    ["2300 ordinary independent contributions: month inputs invalid or wages stated; concurrent insurance is not assessed (Law 5510 arts. 53, 80–82)"]
  else []

/-- 5510 provisional art. 14(a): "yüzde 30" × 3/4 employer plus art. 81(c) "%2,25’idir".
The employee's quarter is assessed in the wage/PIT calculation. Article 82(3): the employer
pays all premiums on the insured-day floor shortfall; sgkFullYear states 360 insured days.
Both years use their existing minimum and ceiling. Monthly equal-pay/cent rounding matches wages. -/
def sgdpEmployerCharges (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  let floor := if m.year == 2026 then TrGlobal.Y2026.Pit.minWage26 else TrTax.minWage
  let ceiling := if m.year == 2026 then TrGlobal.Y2026.Pit.ssCeiling26 else TrTax.ssCeiling
  let full := TaxKernel.K.«sgkFullYear».bool g.raw
  g.household.adults.zipIdx.flatMap fun (adult, index) =>
    if !TrGlobal.sgdpEligible g.household index then [] else
    let assessed := fun month => min ceiling
      (if full then max floor (TrTax.monthOf (adult.wages * TrTax.KR) month)
       else TrTax.monthOf (adult.wages * TrTax.KR) month)
    let bases := TrTax.months.map assessed
    let gap := fun month => if full then pos (floor - TrTax.monthOf (adult.wages * TrTax.KR) month) else 0
    let employer := TrTax.toTL (isum (bases.map fun b => divR .halfUp (2475 * b) BP))
    let floorShare := TrTax.toTL (isum (TrTax.months.map fun month => divR .halfUp (750 * gap month) BP))
    [flatCharge .sscEmployer "SGDP (işveren)" employer
       (base := TrTax.toTL (isum bases)) (event := s!"adult {index + 1}") (level := .social) (bearer := .employer)
       (statute := "5510 provisional art. 14(a), arts. 81(c), 82: employer 22.5% plus short-term 2.25%, both 2025/2026"),
     flatCharge .sscEmployer "SGDP lower-base employee-share adjustment" floorShare
       (base := TrTax.toTL (isum (TrTax.months.map gap))) (event := s!"adult {index + 1}") (level := .social) (bearer := .employer)
       (statute := "5510 art. 82(3), provisional art. 14(a): employer bears the 7.5% employee share on the declared insured-day floor shortfall")]

/-- OWN2 2026-11-29. GVK 193 md. 94 (6) (b) (i): tevkifat on «Tam mükellef kurumlar tarafından; tam mükellef gerçek kişilere ...
 dağıtılan ... kâr paylarından»; md. 86 (1) (c): «Vergiye tâbi gelir toplamının [(a) ve (b) bentlerinde belirtilenler hariç] 103 üncü
 maddede yazılı tarifenin ikinci gelir diliminde yer alan tutarı aşmaması koşuluyla, Türkiye'de tevkifata tâbi tutulmuş olan; ...
 menkul sermaye iratları» need no annual return; CK 9286 (RG 22.12.2024 no. 32760): «(6) numaralı bendinde yer alan “% 10”
 ibareleri “% 15” şeklinde değiştirilmiştir» (2025 and 2026). A dividend that a named resident company (`incomePayers.dividends`
 `{payer: company, payerResident: true}`) pays to a resident household is such a distribution. When the line does not state
 `recipientResident`, it follows the line's own residency (resident unless the line or its adult says `"resident": false`);
 when it does not state `regularDomesticCashDividend`, the payment is an ordinary distribution. A fact stated false is kept. -/
def withDividendPayerDefaults (g : CanonGlobal) : CanonGlobal :=
  let ip := g.raw.getObjValD TaxKernel.K.«incomePayers».name
  let facts := ip.getObjValD TaxKernel.K.«dividends».name
  if g.household.dividends ≤ 0 || TaxKernel.K.«payer».str facts != "company" || !TaxKernel.K.«payerResident».bool facts then g else
  let notNonResident := fun (j : Json) => !(TaxKernel.K.«resident».hasEntry j && !TaxKernel.K.«resident».bool j)
  let resident := notNonResident g.raw && notNonResident g.household.raw && (TrGlobal.Cover.adultsJ g).all notNonResident
  let facts := if TaxKernel.K.«recipientResident».hasEntry facts then facts else facts.setObjVal! TaxKernel.K.«recipientResident».name (toJson resident)
  let facts := if TaxKernel.K.«regularDomesticCashDividend».hasEntry facts then facts
    else facts.setObjVal! TaxKernel.K.«regularDomesticCashDividend».name (toJson true)
  { g with raw := g.raw.setObjVal! TaxKernel.K.«incomePayers».name (ip.setObjVal! TaxKernel.K.«dividends».name facts) }

def domesticRentalDividendScenario (g : CanonGlobal) : CanonGlobal :=
  if g.household.dividends <= 0 then g else
  let scenario := domesticAggregateDividendScenario g
  if (domesticDividendRentalLossInputs (standaloneDividendRecipient scenario true)).isSome then scenario else g

/-- OD-TR-1 (owner decision 29 Nov 2026). GVK 193 md. 121 (2): the part of the tax withheld at source that exceeds the annual
tax «aradaki fark vergi dairesince mükellefe bildirilir ve mükellefin tebliğ tarihinden itibaren bir yıl içinde müracaatı
üzerine kendisine ret ve iade olunur». The default stays: the projected 15 % withholding is credited and the excess is not
refunded. The adult's `article121DividendRefundApplied: true` states that the taxpayer applied: the projected annual balance
then credits the whole projected withholding and the excess comes back as a negative balance. Absent or false: no change.
Only the projected balance (statutory withholding assumed) is touched; the recorded settlement keeps
`article121DividendRefundConfirmed`. -/
def projectedRefundMarker : String := "projected annual balance assuming statutory withholding"

def applyProjectedDividendRefund (g : CanonGlobal) (cs : List Charge) : List Charge :=
  if !domesticDividendFlag g "article121DividendRefundApplied" then cs else
  -- L057 (reviewer D11): the projected source charge by its id (was: event text and "hesaplanan" in the tax name)
  let withheld := isum ((cs.filter (fun c => c.isId projectedSourceId)).map (·.due))
  cs.map fun c =>
    if c.isId projectedBalanceId && withheld > 0 then
      { c with credit := withheld, due := c.gross - withheld,
               statute := c.statute ++ "; excess refunded on the taxpayer's application (GVK art. 121 (2))" }
    else c

def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let g := withDividendPayerDefaults g
  let dividend := domesticRentalDividendScenario g
  let rental := standaloneDividendRecipient dividend true
  let dividends := match homeRentDividendAmounts m g with
    | some (gross, rent, netRent) => homeRentDividendCharges m g gross rent netRent
    | none => domesticDividendCharges m args dividend
  applyProjectedDividendRefund g (dividends ++ domesticDividendRentalLossCharges m rental ++
    domesticDividendRentalLossProjectedCharges m rental) ++ ordinaryLoanInterestCharges m args g ++
    mixedDividendLoanCharges m g ++ bankDepositInterestCharges g ++ mixedDepositLoanCharges m g ++
      separateDepositDividendCharges m g ++ homeRentBankDepositCharges m g ++
      homeRentProfessionalLossCharges m g ++
      workplaceRentLoanCharges m g ++ workplaceLumpRentCharges m g ++ independentWorkerCharges m g ++ sgdpEmployerCharges m g

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g }

/-- MF4: `incomes[]` records of the kinds no family of this model reads (rent) are the household's
aggregates for the income tax (the composer lands such income as aggregates for this model; a line given records directly
was taxed 0 on them). -/
def foldRecords (ks : List IncomeKind) (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let s (k : IncomeKind) : Int := if ks.contains k then isum ((g.incomes.filter (·.kind == k)).map (·.amount)) else 0
  let i := s .interest
  let d := s .dividend
  let r := s .rent
  if i == 0 && d == 0 && r == 0 then c else
  { c with interest := c.interest + i, dividends := c.dividends + d, rentalIncome := c.rentalIncome + r,
           raw := ((c.raw.setObjVal! TaxKernel.K.«interest».name (toJson (c.interest + i))).setObjVal! TaxKernel.K.«dividends».name
             (toJson (c.dividends + d))).setObjVal! TaxKernel.K.«rentalIncome».name (toJson (c.rentalIncome + r)) }

/-- GVK arts. 74(7)–(8), 88 and 103: a confirmed current-year operating deficit on a domestic
commercial letting reduces the same person's annual net professional income, not final deposit withholding. -/
def commercialRentalOperatingLoss (g : CanonGlobal) : Option Int := do
  let household := g.household
  let rent := (g.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«rent».name
  match household.adults, TrGlobal.Cover.adultsJ g with
  | [adult], [facts] =>
    if g.entity == .household && TaxKernel.K.«resident».bool facts && adult.selfEmployment > 0 &&
        adult.wages == 0 && adult.pension == 0 && TaxKernel.K.«employerHousingValue».int facts == 0 &&
        TaxKernel.K.«terminationPayment».int facts == 0 && household.rentalIncome < 0 &&
        TaxKernel.K.«person».int rent (-1) == 0 && !TaxKernel.K.«foreign».bool rent &&
        TaxKernel.K.«article74NetActualExpensesConfirmed».bool rent &&
        TaxKernel.K.«article88DomesticCommercialRentalOperatingLoss».bool rent &&
        !TaxKernel.K.«article74RentalLumpSumElection».bool rent && !TaxKernel.K.«article74NoRentalExpenseDeduction».bool rent &&
        household.dividends == 0 && household.capitalGains == 0 && household.charitable == 0 &&
        household.pensionContributions == 0 && g.incomes.isEmpty && g.disposals.isEmpty &&
        (household.interest == 0 || !(bankDepositInterestCharges g).isEmpty) then
      some household.rentalIncome
    else none
  | _, _ => none

def employerHousingValues (c : HouseholdLine) : List Int :=
  (TaxKernel.K.«adults».arr c.raw).toList.map (fun adult => pos (TaxKernel.K.«employerHousingValue».int adult))

def confirmedSoleHomeRentOwner (m : GlobalModel) (g : CanonGlobal) : Option Nat := do
  let household := g.household
  let adults := TrGlobal.Cover.adultsJ g
  let records := (TaxKernel.K.«incomes».arr g.raw).toList
  let limit := if m.year == 2026 then TrGlobal.Y2026.Pit.rentExemptLimitTL26 else TrTax.rentExemptLimitTL
  let first ← g.incomes.head?
  if g.entity != .household || household.adults.length != 2 || adults.length != 2 || first.person ≥ 2 ||
      records.length != g.incomes.length ||
      household.rentalIncome != 0 || household.interest != 0 || household.dividends != 0 || household.capitalGains != 0 ||
      household.charitable != 0 || household.pensionContributions != 0 || !g.disposals.isEmpty ||
      !household.adults.all (fun adult => adult.wages == 0 && adult.selfEmployment == 0 && adult.pension == 0) ||
      !adults.all (fun adult => TaxKernel.K.«resident».bool adult && TaxKernel.K.«employerHousingValue».int adult == 0) ||
      !(g.incomes.zip records).all (fun (item, facts) =>
        item.kind == .rent && !item.foreign && item.amount > 0 && item.withheld == 0 &&
        item.person == first.person && TaxKernel.K.«person».int facts (-1) == Int.ofNat first.person &&
        TaxKernel.K.«article21NonWithheldHomeRent».bool facts && TaxKernel.K.«article74RentalLumpSumElection».bool facts &&
        !TaxKernel.K.«article74NoRentalExpenseDeduction».bool facts &&
        TaxKernel.K.«article21HomeRentExemption».str facts == "eligible") ||
      isum (g.incomes.map (·.amount)) > limit then none
  else some first.person

def housingPit (m : GlobalModel) (args : List String) (c : HouseholdLine) : Json :=
  let values := employerHousingValues c
  -- 5510 provisional art. 14(a) and GVK art. 63(2): deduct the actual 7.5% employee share.
  let rates := c.adults.zipIdx.map fun (_, index) => if TrGlobal.sgdpEligible c index then 750 else TrTax.rateEmployee
  let index := TaxKernel.K.«trHomeRentOwner».int c.raw (-1)
  let rentOwner := if 0 ≤ index && index < Int.ofNat c.adults.length then some index.toNat else none
  if values.all (· == 0) && rates.all (· == TrTax.rateEmployee) && rentOwner.isNone then m.pit args c else
  if m.year == 2026 then (TrGlobal.Y2026.Pit.out26WithHousing c values rates rentOwner).toJson
  else (TrTax.outWithHousing c values rates rentOwner).toJson

def withMF (m : GlobalModel) : GlobalModel :=
  let assessed := { m with pit := housingPit m }
  { assessed with
    families := m.families ++ [family assessed]
    route := fun g =>
      let routed :=
        if let some loss := commercialRentalOperatingLoss g then
          let household := addSE (m.route g) 0 loss
          { household with rentalIncome := 0, raw := household.raw.setObjVal! TaxKernel.K.«rentalIncome».name (toJson (0 : Int)) }
        else if (homeRentDividendAmounts m (withDividendPayerDefaults g)).isSome || (homeRentBankDepositBase m g).isSome ||
            (homeRentProfessionalLossBase g).isSome then
          let household := m.route g
          { household with rentalIncome := 0, raw := household.raw.setObjVal! TaxKernel.K.«rentalIncome».name (toJson (0 : Int)) }
        else if (workplaceRentLoanBase g).isSome || (workplaceLumpRentGross g).isSome then m.route g
        else foldRecords [.rent] g (m.route g)
      let owner := confirmedSoleHomeRentOwner m g
      if owner.isSome || TaxKernel.K.«trHomeRentOwner».hasEntry routed.raw then
        { routed with raw := routed.raw.setObjVal! TaxKernel.K.«trHomeRentOwner».name (toJson ((owner.map Int.ofNat).getD (-1))) }
      else routed
    unsupported := fun args g =>
      let tradeNotes := match wageTradeDividendScenario m g with
        | some (scenario, true, _, _) => domesticDividendTradeLossNotes m scenario
        | some (_, false, _, _) => []
        | none => if (twoOwnerDomesticCashDividends m g).isSome then [] else domesticDividendTradeLossNotes m g
      TrGlobal.Y2026.treasuryNotes26 g (m.unsupported args g) ++
        (if m.year == 2026 then TrGlobal.ktDividendScopeNotes g else []) ++
        interestUnsupported m g ++ mixedDividendLoanNotes m g ++ independentFloorNotes g ++
        tradeNotes ++
        -- OWN3 2026-11-29: a named-payer line takes the same defaults as in `charges` (withDividendPayerDefaults), so it
        -- shows the same md. 121 note as a stated line. GVK 193 md. 121 (2): «Mahsubu yapılan miktar (...) Gelir Vergisinden fazla
        -- olduğu takdirde aradaki fark vergi dairesince mükellefe bildirilir ve mükellefin tebliğ tarihinden itibaren bir yıl içinde
        -- müracaatı üzerine kendisine ret ve iade olunur.»
        standaloneDomesticCashDividendNotes m (withDividendPayerDefaults g) ++
        domesticDividendRentalLossNotes m (standaloneDividendRecipient (domesticRentalDividendScenario g) true) ++
        privateListedShareAndRentNotes g ++ separateDepositDividendNotes m g ++
        (if !g.companyOnly && (employerHousingValues g.household).any (· > 0) then
          ["Employer housing: supplied taxable rental value under GVK arts. 61 and 63, spread evenly; art. 23(9) eligibility is not assessed. In-kind value excluded from social premiums under Law 5510 art. 80(1)(b), unlike a cash allowance under (c)."] else []) }

def householdConcepts (d : DatedModel) : DatedModel :=
  let remaining := fun (rules : List HouseholdConcepts.Rule) =>
    rules.filter (fun rule => rule.key != TaxKernel.K.«employerHousingValue»)
  HouseholdConcepts.wrapDated (remaining HouseholdConcepts.rules25) (remaining HouseholdConcepts.rules26)
    HouseholdConcepts.disp25 HouseholdConcepts.disp26 d

-- base: TrGlobal.Cover.dated
def before : DatedModel := TrGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end TrGlobal.MF

-- provenance: property (L057 reviewer D14: the typed key test agrees with the name test it replaced on every rule of the lists the code runs on)
#guard (TrGlobal.HouseholdConcepts.rules25 ++ TrGlobal.HouseholdConcepts.rules26).all fun r => (r.key != TaxKernel.K.«employerHousingValue») == (r.key.name != "employerHousingValue")
