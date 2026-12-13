import BdGlobal.HouseholdConcepts
import BdTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Bangladesh, national individual income tax: ITA2023 Sixth Schedule Part1(36).
Authentic official English text notified8October2025, Gazette16October2025:
"Any capital gain not exceeding Taka 50 (fifty) lakh received by an individual"
from listed company/fund shares or units, excluding sponsor/director/placement
holdings. The paragraph was inserted by FA2024 s85(b)(iii) from1July2024.
Current original Bengali consolidation27August2026, PDFpage50:
"কোনো স্বাভাবিক ব্যক্তি কর্তৃক গৃহীত অনধিক ৫০ (পঞ্চাশ) লক্ষ টাকার
কোনো মূলধনি আয়"; "স্পন্সরস, ডিরেক্টরস বা প্লেসমেন্ট" holdings excluded.
50lakh = Tk5000000. FA2026 s157 changes punctuation, not this amount/exclusion.
Both key2025(2025-26) and key2026(2026-27) use that ordinary listed-company
share branch. Official URLs, version dates, raw hashes and complete words:
cover/SG1/BD_listed_20261127/evidence.json; earlier BD_SHARE_PRIMARY_EVIDENCE.

Scope: one verified resident natural-person recipient, in a household with
one or two adults; ordinary listed-company shares, verified role eligibility,
fiscal net gain and annual aggregation for that recipient,
only this capital-income head, included once and no previous exemption.
Ordinary liability is verified separately from special minimum/final/source
tax rules. A matching declared annual amount at or below Tk5000000 is removed
from capitalGains before existing personal-income computation. Other income
and its tax remain. The recipient-record branch also represents one or two
actual resident owners: annual net gains and express security/role facts are
recorded per owner, all capital income reconciled, and the limit tested per owner.
Above-limit ordinary listed-company recipient gains use SeventhSchedule1(b)
in BdTax.Basic and Y2026.Pit. Fund-unit, incomplete or special cases retain
their arithmetic; no capital-loss balance is computed here.
-/
namespace BdGlobal.ListedShareIncome
open TaxKernel TaxKernel.Global Lean

def facts : List String :=
  ["bdListedGainPerson36Verified", "bdListedGainSecurities36Verified",
   "bdListedGainRoles36Verified", "bdListedGainFiscalAmountVerified",
   "bdListedGainAnnualAggregateVerified", "bdListedGainOnlyCapitalIncomeVerified",
   "bdListedGainIncludedInCapitalGains", "bdListedGainNoPriorExemption",
   "bdListedGainOrdinaryLiabilityVerified"]
/-- SixthScheduleI(36): "কোনো স্বাভাবিক ব্যক্তি কর্তৃক গৃহীত অনধিক ৫০ (পঞ্চাশ) লক্ষ".
The Tk5000000 limit applies to each recipient in both2025/2026. These records
state annual net listed-company share gains included once in capitalGains;
all capital income must be represented, all recipient totals within the limit.
Actual role facts are required; absent role fields do not establish eligibility.
Sources/conditions: owners/BD/SOURCE_LISTED_RECIPIENTS_20261128.md. -/
def recipientExcludedAmount (c : HouseholdLine) : Int :=
  let rs := (TaxKernel.K.«bdListedShareGains».arr c.raw).toList
  let valid := fun r =>
    let person := TaxKernel.K.«person».int r (-1)
    person >= 0 && person < Int.ofNat c.adults.length &&
    TaxKernel.K.«annualNetGain».int r (-1) >= 0 &&
    TaxKernel.K.«resident».bool r false && TaxKernel.K.«listedCompanyShares».bool r false &&
    !TaxKernel.K.«sponsor».bool r true && !TaxKernel.K.«director».bool r true &&
    !TaxKernel.K.«placement».bool r true
  let total := isum (rs.map fun r => TaxKernel.K.«annualNetGain».int r (-1))
  let withinLimit := (List.range c.adults.length).all fun i =>
    isum ((rs.filter fun r => TaxKernel.K.«person».int r (-1) == Int.ofNat i).map
      fun r => TaxKernel.K.«annualNetGain».int r (-1)) <= 5000000
  if [2025,2026].contains c.year && !rs.isEmpty &&
      c.adults.length > 0 && c.adults.length <= 2 &&
      rs.all valid && total > 0 && total == c.capitalGains && withinLimit then total else 0

def excludedAmount (c : HouseholdLine) : Int :=
  let recipients := recipientExcludedAmount c
  if TaxKernel.K.«bdListedShareGains».has c.raw then recipients else
  let declared := TaxKernel.K.«bdListedGainAnnualAmount».int c.raw (-1)
  -- SixthScheduleI(36) tests the gain recipient, not household adult count.
  -- The verified annual amount remains that recipient's entire capital-income field.
  if [2025, 2026].contains c.year &&
      facts.all (fun k => boolField c.raw k false) &&
      declared > 0 && declared <= 5000000 && declared == c.capitalGains then
    declared else 0
def adjustCanon (c : HouseholdLine) : HouseholdLine :=
  let excluded := excludedAmount c
  if excluded == 0 then c else
  { c with
    capitalGains := c.capitalGains - excluded
    raw := c.raw.setObjVal! TaxKernel.K.«capitalGains».name (toJson (c.capitalGains - excluded)) }
def adjustGlobal (g : CanonGlobal) : CanonGlobal :=
  if excludedAmount g.household == 0 then g else
  let c := adjustCanon g.household
  { g with
    household := c
    raw := if TaxKernel.K.«household».has g.raw then
      g.raw.setObjVal! TaxKernel.K.«household».name c.raw else c.raw }
def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous => f.run args (adjustGlobal g) previous }
def diagnostics (g : CanonGlobal) : List String :=
  let c := g.household
  if sumInts (BdTax.classifiedListedGains c) > 0 then [] else
  if TaxKernel.K.«bdListedShareGains».has c.raw then
    if recipientExcludedAmount c > 0 then [] else
    ["BD SixthScheduleI(36): recipient records require all capital income to reconcile to identified residents' annual net listed-company share gains, explicit sponsor/director/placement exclusions and each recipient within50lakh. Mixed, incomplete, inconsistent or above-limit records require separate treatment."]
  else if ![2025, 2026].contains c.year || c.capitalGains == 0 ||
      !(facts.any (fun k => boolField c.raw k false)) then [] else
  ["BD SixthScheduleI(36): only a fully verified recipient's ordinary listed-company share gain, within the declared annual limit and included once in capitalGains, receives this exclusion. Other income retains its tax. Above-limit, funds, multiple-owner or mixed capital income, special source-tax liability and incomplete facts require separate treatment."]
def marker : Family :=
  { name := "1100 verified listed-share income classification"
    covers := []
    run := fun _ g _ =>
      let excluded := excludedAmount g.household
      if excluded == 0 then [] else
      [{ oecd := .pit
         tax := "Income tax on excluded listed-company share gain"
         base := excluded
         relieved := 0
         gross := 0
         due := 0
         statute := "ITA2023 SixthSchedule Part1(36); FA2024s85(b)(iii) from1July2024; ordinary listed-company shares, verified natural person/roles/fiscal annual amount within50lakh; same branch in2025-26/2026-27" }] }
def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c => m.pit args (adjustCanon c)
    families := m.families.map wrapFamily ++ [marker]
    unsupported := fun args g => m.unsupported args g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end BdGlobal.ListedShareIncome
