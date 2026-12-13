import TjGlobal.Pit
import TaxKernel.Global2.Sector
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Tajikistan 2025: profit tax and withholding (1200)

Source: Tax Code as amended to 14.05.2025 (official English text).
* **art. 183 (4)**: legal entities "for activities on production of goods - 13 percent; for the activities of financial and
  credit organizations and mobile companies - 20 percent; … all other types of activity … - 18 percent" (company flags
  `production`, `financial`, `mobile`).
* **art. 197 (1)**: losses carried forward "up to and including 3 years" (year limit not modelled).
* **art. 237 (1)**: dividends "withholding tax at the rate of 12 percent" (Law of 15 April 2025 No. 2159); **art. 238 (1)**:
  interest 12 %; **art. 239 (8)**: non-residents' other income (royalties, services) "at the rate of 15 percent".
-/

namespace TjGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- art. 183(4) rates in basis points: production 13 %, credit/financial organisations and mobile companies 20 %,
other 18 %. -/
def prodRate : Int := 1300
def bankRate : Int := 2000
def stdRate : Int := 1800
/-- arts. 237(1), 238(1): 12 %; art. 239(8)7): other income of non-residents 15 %. -/
def whtDivRate : Int := 1200
def whtIntRate : Int := 1200
def whtOtherRate : Int := 1500
-- provenance: statute (Tax Code ed. 17.06.2026, exchange/law/TJ/tj_tc_20260617_tj.pdf sha256 871545b22cff88c9; in force 2026): art. 183(4) "барои фаъолият оид ба истеҳсоли молҳо - 13 фоиз", "ташкилотҳои қарзии молиявӣ ва ширкатҳои мобилӣ - 20 фоиз", "- 18 фоиз"; 237(1)/238(1) "12 фоиз"; 239(8)7) "15 фоиз"
theorem anchor_corporate_rates : prodRate = 13 * 100 ∧ bankRate = 20 * 100 ∧ stdRate = 18 * 100 ∧ whtDivRate = 12 * 100 ∧ whtIntRate = 12 * 100 ∧ whtOtherRate = 15 * 100 := by decide

/-- The rate by the company's flags (sector), else the general rate. -/
def rateOf (co : Company) : Int := if co.flags.contains "production" then prodRate else if co.flags.contains "financial" then bankRate else if co.flags.contains "mobile" then bankRate else stdRate

def cit (co : Company) : CorpRegime :=
  { name := "Profit tax (андози фоида)",
    sched := Schedule.flat (rateOf co) }

def citStatute : String := "Tax Code art. 183 (4) (13 % production, 20 % financial and mobile, 18 % other); art. 197 (losses, 3 years)"

private def sectorValues (g : CanonGlobal) : List Lean.Json :=
  let sector := (g.raw.getObjVal? TaxKernel.K.«company».name).bind (·.getObjVal? TaxKernel.K.«sector».name)
  match sector with
  | .ok (.str value) => [.str value]
  | .ok (.arr values) => values.toList
  | _ => []

private def bankFacts (g : CanonGlobal) : Bool × Bool :=
  let sectors := sectorValues g
  (sectors.contains (.str "bank"), sectors.any (· != .str "bank"))

private def manufacturingFacts (g : CanonGlobal) : Bool × Bool :=
  let sectors := sectorValues g
  let stated := sectors.contains (.str "manufacturing")
  let otherRate := sectors.any fun sector => match sector with
    | .str name => name != "manufacturing" && (g.year != 2026 || !Sector.isCanonical name || name == "bank" || name == "telecom")
    | _ => true
  (stated, stated && (otherRate || g.company.flags.contains "financial" || g.company.flags.contains "mobile"))

private def uncertainBank (g : CanonGlobal) : Bool :=
  let (bank, other) := bankFacts g
  bank && (other || g.company.flags.contains "production")

private def bankCoverage (g : CanonGlobal) : List String :=
  if g.entity == .company && !g.company.flags.contains "nationalBankOfTajikistan" && uncertainBank g then
    ["1200 own corporate income tax not computed: bank and additional activity identified without a separate taxable profit or established activity classification (Tax Code arts. 183(4), 397(13))"]
  else []

def incomeCharges (g : CanonGlobal) (regime : CorpRegime) (statute : String) : List Charge :=
  let (manufactures, mixed) := manufacturingFacts g
  if g.company.flags.contains "nationalBankOfTajikistan" || uncertainBank g || mixed then []
  else if (bankFacts g).1 then
    let banking := { regime with sched := Schedule.flat bankRate }
    [banking.citCharge g.company "Tax Code arts. 2(22)-(23), 183(4): барои фаъолияти ташкилотҳои қарзии молиявӣ ва ширкатҳои мобилӣ - 20 фоиз; art. 180(2),(4) distinguishes the National Bank's own income from withholding"]
  else if manufactures && g.year == 2025 && !g.company.flags.contains "production" then
    let production := { regime with sched := Schedule.flat prodRate }
    [production.citCharge g.company "Tax Code art. 183(4): барои фаъолият оид ба истеҳсоли молҳо - 13 фоиз; art. 397(13): through 31 December 2025"]
  else [regime.citCharge g.company statute]

def wht : Wht :=
  { name := "Withholding tax on non-residents", rules := [
      { kind := .dividend, rateBp := whtDivRate, statute := "art. 237 (1) (12 %, Law No. 2159 of 15.04.2025)" },
      { kind := .interest, rateBp := whtIntRate, statute := "art. 238 (1) (12 %)" },
      { kind := .royalty, rateBp := whtOtherRate, statute := "art. 239 (8) 7) (other income 15 %)" },
      { kind := .services, rateBp := whtOtherRate, statute := "art. 239 (8) 7) (other income 15 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

private def absentOr (record : Lean.Json) (key : String) (expected : Lean.Json) : Bool :=
  match record.getObjVal? key with
  | .error _ | .ok .null => true
  | .ok actual => actual == expected

private def wageWithholding : Wht :=
  { name := "Domestic withholding on nonresident employment income", rules := [
      { kind := .wages, toCompany := some false, rateBp := 2000,
        statute := "Tax Code arts. 183(2), 219(1)(a), 236(1)(1), 239(1),(8)(6): бо меъёри 20 фоиз; gross ordinary employment income; treaty relief is separate under art. 239(3)" }] }

-- provenance: property (well-formedness of the parameter record)
private theorem wageWithholding_valid : TaxKernel.Global.Wht.wf wageWithholding = true := by decide

def withholdingCharges (g : CanonGlobal) : List Charge :=
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null
  let domesticEmployer := (absentOr g.raw "entityKind" (.str "company") &&
    absentOr g.raw "resident" (.bool true) && absentOr company "resident" (.bool true)) ||
    (TaxKernel.K.«entityKind».str g.raw == "branch" && (g.raw.getObjVal? TaxKernel.K.«resident».name).toOption == some (.bool false) &&
      absentOr company "resident" (.bool false))
  let records := TaxKernel.K.«paymentsAbroad».arr company
  g.company.paymentsAbroad.zipIdx.map fun (payment, index) =>
    let record := records[index]?.getD .null
    if payment.kind == .wages && !payment.toCompany && payment.amount > 0 && domesticEmployer &&
        absentOr record "sourceCountry" (.str "TJ") && absentOr record "treaty" (.bool false) &&
        absentOr record "whtExempt" (.bool false) then wageWithholding.chargeOf payment index
    else wht.chargeOf payment index

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       incomeCharges g (cit g.company) citStatute
       ++ withholdingCharges g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company || g.company.flags.contains "nationalBankOfTajikistan" then []
  else if uncertainBank g then bankCoverage g
  else if (manufacturingFacts g).2 then
    ["1200 own corporate income tax not computed: manufacturing and another activity or classification may have different rates; taxable profit by activity is not established (Tax Code arts. 183(4), 397(13))"]
  else if g.company.lossesForward < 0 then
    ["1200: a negative amount of losses brought forward is not deducted (Tax Code art. 197)"]
  else if g.company.lossesForward == 0 then []
  else
    let regime := cit g.company
    let before := pos (regime.beforeLosses g.company)
    let used := before - regime.taxableProfit g.company
    if used > 0 then
      [s!"1200: {used} TJS of carried losses deducted on the stated basis; taxable profit would be {before} TJS if none qualified. The origin year (three-year limit) and separate property-loss category are not verified (Tax Code art. 197(1)-(3))."]
    else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { profit := 1000000 }).citTax { profit := 1000000 } == 180000
#guard (cit { profit := 1000000, flags := ["production"] }).citTax { profit := 1000000 } == 130000
#guard wht.amount { kind := .dividend, amount := 1000 } == 120

end TjGlobal.Corporate
