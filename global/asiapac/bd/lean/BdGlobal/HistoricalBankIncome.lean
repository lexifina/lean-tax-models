import BdGlobal.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
Bangladesh national PIT, income year 2024-25 / assessment year 2025-26.
FA5/2024 Schedule3 PartI paragraph (a), Gazette30June2024 PDF105/printed20573:
"১ জুলাই, ২০২৫ তারিখে আরব্ধ করবর্ষের জন্য আয়করের হার".
"প্রথম ৩৫০,০০০ ... শূন্য"; "পরবর্তী ১,০০,০০০ ... ৫%";
"পরবর্তী ৪,০০,০০০ ... ১০%"; "পরবর্তী ৫,০০,০০০ ... ১৫%";
"পরবর্তী ৫,০০,০০০ ... ২০%"; "পরবর্তী ২০,০০,০০০ ... ২৫%";
"অবশিষ্ট মোট আয়ের উপর ... ৩০%". Ordinary class: below "৬৫ বৎসর".
Held official Gazette: asiapac/bd/law/bd_act5_2024_wb20250813.pdf,
SHA256 b9efaa53497e2bdddc60cbe8220d775e3180102610fab4588d23448919404ba5.
Publication catalogue https://nbr.gov.bd/regulations/acts/income-tax-acts/eng
(the original download URL was not retained with the held Gazette).
ITA2023 authentic English Gazette16October2025, ss102,142,163 and SixthScheduleI(36):
https://www.dpp.gov.bd/upload_file/gazettes/58969_12838.pdf, SHA256
c3b3dc1e2a53d864f2763b4473c2b4a4dde75de12f2ada9d538f31ddeaeb7d51.
The printed amendments to ss102/163 and I(36) take effect1July2024.
Source quotations, scope and explicit historical input contract:
owners/BD/HISTORICAL_BANK_INCOME_20261128.md.
-/
namespace BdGlobal.HistoricalBankIncome
open TaxKernel TaxKernel.Global Lean

/-- FA5/2024 Schedule3 PartI(a): the quoted successive bands above. -/
def sched : Schedule :=
  Schedule.ofList [(0, 0), (350000, 500), (450000, 1000), (850000, 1500),
    (1350000, 2000), (1850000, 2500), (3850000, 3000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- SixthScheduleI(36), inserted FA2024s85(b)(iii): "Any capital gain not
exceeding Taka 50 (fifty) lakh received by an individual", excluding gains
of "sponsors, directors or placement holders". One actual annual owner. -/
def exemptListedGain (c : HouseholdLine) : Bool :=
  if c.capitalGains == 0 then true else
  let rs := (TaxKernel.K.«bdListedShareGains».arr c.raw).toList
  c.capitalGains > 0 && c.capitalGains <= 5000000 && !rs.isEmpty &&
    sumInts (rs.map fun r => TaxKernel.K.«annualNetGain».int r (-1)) == c.capitalGains &&
    rs.all (fun r => TaxKernel.K.«person».int r (-1) == 0 &&
      TaxKernel.K.«annualNetGain».int r (-1) >= 0 &&
      TaxKernel.K.«resident».bool r false && TaxKernel.K.«listedCompanyShares».bool r false &&
      !TaxKernel.K.«sponsor».bool r true && !TaxKernel.K.«director».bool r true &&
      !TaxKernel.K.«placement».bool r true)

/-- s102(1) table3: "10% (ten percent)" for an ordinary resident individual.
s142(1)/(2): "50% (fifty percent) more than the applicable rate" when the
actual return-evidence or bank-payment condition fails. Both failures together
remain outside this historical branch. Input omission is not a stated failure. -/
def bankRateBp (c : HouseholdLine) : Int :=
  if TaxKernel.K.«bdFailedReturnEvidence».bool c.raw false ||
      TaxKernel.K.«bdInterestPaidOutsideBank».bool c.raw false then 1500 else 1000

/-- Coverage restriction, not an additional statutory exemption condition.
Only the identified bank-deposit source and exempt annual listed gain are
priced here. Positive other heads, special classes, reliefs and external records
need their own historical computation. -/
def supported (c : HouseholdLine) : Bool :=
  c.year == 2024 && c.adults.length == 1 && TaxKernel.K.«resident».bool c.raw false &&
  (c.str? "bdInterestSource") == some "ordinaryBankDeposit" &&
  c.adults.all (fun a => a.age < 65 && a.wages == 0 && a.selfEmployment <= 0) &&
  c.interest >= 0 && c.rentalIncome <= 0 && c.dividends == 0 &&
  c.pensionContributions == 0 && exemptListedGain c &&
  ((c.str? "bdSex1").isNone || (c.str? "bdSex1") == some "male") &&
  ["bdDisabled1", "bdWarrior1", "bdBigHouse", "bdHistoricalExternalRecords"].all
    (fun k => !boolField c.raw k false) &&
  ["bdDisabledChildren", "bdNetWealth", "bdCars", "charitable", "otherIncome"].all
    (fun k => intField c.raw k == 0) &&
  ((TaxKernel.K.«adults».arr c.raw).toList.all fun a =>
    ["pension", "pensions", "pensionIncome", "otherIncome"].all
      (fun k => intField a k == 0)) &&
  ((TaxKernel.K.«transfers».arr c.raw).toList.all fun r => TaxKernel.K.«value».int r == 0) &&
  !(TaxKernel.K.«bdFailedReturnEvidence».bool c.raw false &&
    TaxKernel.K.«bdInterestPaidOutsideBank».bool c.raw false)

/-- s163(2)(d): ordinary source tax or the source minimum, whichever is higher.
s163(2)(e): income/loss of this source "shall not be set off" with the income/loss
of a regular source. Thus a separate negative rental/business head changes neither.
The result is annual liability before credit for tax already paid. -/
def pit (_args : List String) (c : HouseholdLine) : Json :=
  if !supported c then Json.null else
  let regular := sched.tax BdTax.r331 c.interest
  let sourceMinimum := divR .halfUp (bankRateBp c * c.interest) BP
  (Out.make c "BD" "BDT" (max regular sourceMinimum)
    (detail := [Out.d "taxableIncome" c.interest,
      Out.d "bankDepositRegularTax" regular,
      Out.d "bankDepositSourceMinimum" sourceMinimum,
      Out.d "excludedListedGain" c.capitalGains])
    (unsupported := ["Historical AY2025-26: annual bank-source liability before payment credits; actual paid-tax credits and other historical heads are not computed. Source minimum uses s102 ordinary rate unless an actual s142 failure is stated."])).toJson

def scopeNote : String :=
  "Historical income2024-25/AY2025-26 PIT supports one identified ordinary resident under65, ordinary bank-deposit interest, reconciled exempt listed-company gains and separate nonpositive rental/business heads. Other incomes, taxpayer classes, reliefs, assets, external records or combined s142 failures are not modelled; no current-year table is substituted."

def route (g : CanonGlobal) : HouseholdLine :=
  if g.incomes.isEmpty && g.assets.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty
  then g.household else
    { g.household with raw := g.household.raw.setObjVal! TaxKernel.K.«bdHistoricalExternalRecords».name (toJson true) }

def plan : YearPlan :=
  { year := 2024
    pit := .line pit "FA5/2024 Schedule3PartI(a); ITA102/142/163 and SixthScheduleI(36), effective1July2024"
    keepUnsupported := false
    notes := [scopeNote]
    unsupported := fun _ g => if supported (route g) then [] else [scopeNote] }

def model : GlobalModel :=
  { BdGlobal.model.forYear plan with route := route }

def dated (d : DatedModel) : DatedModel := { d with years := d.years ++ [model] }

/-- Income-year convention extends backwards; the existing keys keep their periods. -/
def periods (ps : Periods) : Periods :=
  { key := 2024, annualFrom := 20240701, annualTo := 20250630,
    eventFrom := 20240101, eventTo := 20241231 } :: ps

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax BdTax.r331 4290000 == 852000

end BdGlobal.HistoricalBankIncome
