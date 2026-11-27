import TwGlobal.MF

/-!
# Taiwan: qualified annual retirement lump-sum income
ITA14(1)category9, unchanged in2025/2026: 「半數為所得額」;
「退職服務年資之尾數未滿六個月者，以半年計；滿六個月者，以一年計」.
114 table: 「198,000元」「398,000元」 per service year; periodic「859,000」.
115 table: 「206,000元」「414,000元」 per service year; periodic「894,000」.
Official annual publications and qualification facts
and RETIREMENT_LUMP_SCOPE.md. This is a narrow resident domestic lump-only assessment.
The actual canonical pension-income record is already counted once in gross resources.
Generated from owner inputs.
-/

namespace TwGlobal.Retirement
open TaxKernel TaxKernel.Global Lean

def requiredFacts : List String :=
  ["twRetirementLumpOnly", "twResidentDomesticRetirementIncome",
   "twRetirementCompleteAnnualSettlement", "twRetirementNoPreviouslyTaxedOwnFunds",
   "twRetirementNoOtherPeriodicReceipts", "twRetirementServiceWholeMonths"]

def receiptJson (g : CanonGlobal) (i : Nat) : Json :=
  ((arrField g.raw "incomes")[i]?).getD .null

def adultJson (g : CanonGlobal) (i : Nat) : Json :=
  ((arrField g.household.raw "adults")[i]?).getD .null

def receipts (g : CanonGlobal) : List (Income × Nat) :=
  g.incomes.zipIdx.filter (fun (r, _) => r.kind == .pension && r.amount > 0)

def halfYears (j : Json) : Int :=
  let months := (j.getObjValAs? Nat "twRetirementServiceMonths").toOption.getD 0
  let remainder := months % 12
  Int.ofNat (2 * (months / 12) +
    (if remainder == 0 then 0 else if remainder < 6 then 1 else 2))

def lowerPerYear (year : Nat) : Int := if year == 2025 then 198000 else 206000
def upperPerYear (year : Nat) : Int := if year == 2025 then 398000 else 414000

/-- Twice the included income; an odd result is not rounded without a read rule. -/
def taxableTwice (year : Nat) (r : Income) (j : Json) : Int :=
  let lo := lowerPerYear year * halfYears j / 2
  let hi := upperPerYear year * halfYears j / 2
  min (pos (r.amount - lo)) (hi - lo) + 2 * pos (r.amount - hi)

def recordValid (g : CanonGlobal) (r : Income) (i : Nat) : Bool :=
  let j := receiptJson g i
  let a := (g.household.adults[r.person]?).getD {}
  let named := (adultJson g r.person).getObjValAs? Int "retirementLumpSum"
  requiredFacts.all (fun k => (j.getObjValAs? Bool k).toOption == some true) &&
    (j.getObjValAs? Int "amount").toOption == some r.amount && r.amount > 0 &&
    (j.getObjValAs? Nat "person").toOption == some r.person &&
    r.person < g.household.adults.length &&
    (j.getObjValAs? Bool "foreign").toOption == some false && !r.foreign &&
    (j.getObjValAs? Int "withheld").toOption == some 0 && r.withheld == 0 &&
    (j.getObjValAs? Nat "twRetirementIncomeYear").toOption == some g.year &&
    (j.getObjValAs? Nat "twRetirementServiceMonths").toOption.getD 0 > 0 &&
    a.pension == 0 &&
    ((receipts g).filter (fun (other, _) => other.person == r.person)).length == 1 &&
    (named.toOption.getD 0 == 0 || named.toOption == some r.amount) &&
    taxableTwice g.year r j % 2 == 0

def unmatchedNamedHead (g : CanonGlobal) : Bool :=
  (g.household.adults.zipIdx).any (fun (_, i) =>
    let amount := (adultJson g i).getObjValAs? Int "retirementLumpSum"
    amount.toOption.getD 0 > 0 &&
      !(receipts g).any (fun (r, _) => r.person == i && amount.toOption == some r.amount))

def active (g : CanonGlobal) : Bool :=
  g.entity != .company &&
    (g.incomes.any (fun r => r.kind == .pension && r.amount != 0) || unmatchedNamedHead g)

def supported (g : CanonGlobal) : Bool :=
  g.entity != .company && (g.year == 2025 || g.year == 2026) &&
    g.household.adults.length <= 2 &&
    (g.household.raw.getObjValAs? Bool "twRetirementOrdinaryPitContext").toOption == some true &&
    !(receipts g).isEmpty && !unmatchedNamedHead g &&
    g.disposals.isEmpty && g.household.capitalGains == 0 &&
    g.incomes.all (fun r => r.amount == 0 || (r.kind == .pension && r.amount > 0)) &&
    (receipts g).all (fun (r, i) => recordValid g r i)

def taxableFor (g : CanonGlobal) (person : Nat) : Int :=
  isum (((receipts g).filter (fun (r, _) => r.person == person)).map
    (fun (r, i) => taxableTwice g.year r (receiptJson g i) / 2))

/-- Internal PIT pricing only: after the unchanged pension deduction this leaves
exactly the taxable lump component. No employment status or reported receipt is changed. -/
def pricingCanon (m : GlobalModel) (g : CanonGlobal) : Canon :=
  let c := m.route g
  let deduction := if g.year == 2025 then TwTax.pensionDed else TwTax26.pensionDed
  let adjusted := c.adults.zipIdx.map (fun (a, i) =>
    let extra := taxableFor g i
    if extra <= 0 then a else { a with pension := deduction + extra })
  let rawAdults := (arrField c.raw "adults").mapIdx (fun i j =>
    let extra := taxableFor g i
    if extra <= 0 then j else j.setObjVal! "pension" (toJson (deduction + extra)))
  { c with adults := adjusted, raw := c.raw.setObjVal! "adults" (.arr rawAdults) }

def evidence (year : Nat) : String :=
  s!"{year} Income Tax Act14(1)category9; complete resident domestic lump-only settlement, exact whole-month service with statutory half-year rounding, no prior-taxed own funds or periodic receipts, no withholding credit. " ++
  (if year == 2025 then
    "MOF114 annual table (2024-11-28), per-service-year198000/398000; https://www.dot.gov.tw/download/46adf1bdce914c288986c7fb6c188c63 SHA2563d9e68ae317e2fb593dffdd8c8fb3c4b6f744d97f8302c7d1cfc91823a805126. "
   else
    "MOF115 annual table (2025-11-27), per-service-year206000/414000; https://www.mof.gov.tw/singlehtml/384fb3077bb349ea973e7fc6f13b6974?cntId=34b463dc8f1b49f29d440d92a6fd5139 SHA2567af48f008c4b1236f5a24649c149e7d85acb3c833a656a246b01a3f31f3415fb. ") ++
  "Only whole-NTD included income in a declared ordinary PIT context. The charge is the increase in the year's ordinary PIT; actual gross pension records already enter resources once. owners/TW/RETIREMENT_LUMP_SCOPE.md."

def family (m : GlobalModel) : Family :=
  { name := "1100 qualified retirement lump-sum income", covers := [.pit],
    run := fun args g _ =>
      if !supported g then [] else
      let baseline := jsonIncomeTax (m.pit args (m.route g))
      let withIncome := jsonIncomeTax (m.pit args (pricingCanon m g))
      let gross := isum ((receipts g).map (fun (r, _) => r.amount))
      let included := isum ((receipts g).map (fun (r, i) => taxableTwice g.year r (receiptJson g i) / 2))
      [charge .pit "退職所得 (qualified lump-sum annual PIT increment)" gross
        (fun _ => included) (fun _ => withIncome - baseline)
        (event := "retirement income records") (statute := evidence g.year)] }

def notes (g : CanonGlobal) : List String :=
  if !active g then []
  else if supported g then
    ["Retirement lump-sum assessment: the additional1100 charge is the increase in annual ordinary PIT; gross resources already include the canonical pension receipt once. Wages, self-employment and insurance facts remain those declared. Mixed receipts, withholding credits, AMT contexts and fractional included income are outside this assessment."]
  else
    ["Retirement lump-sum assessment unresolved: supply complete qualified domestic resident pension income records, recipient, matching year, exact whole-month service and ordinary PIT context. Each recipient needs one complete lump-only annual settlement, no previously taxed own funds, no periodic pension or withholding credit, and whole-NTD included income. Other extra-income or disposal/AMT contexts, incomplete/contradictory records and unmatched adult retirementLumpSum fields need separate assessment; missing computation is not an exemption or legal zero."]

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family m]
    unsupported := fun args g => m.unsupported args g ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end TwGlobal.Retirement
