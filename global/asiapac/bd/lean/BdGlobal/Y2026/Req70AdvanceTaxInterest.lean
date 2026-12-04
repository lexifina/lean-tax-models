import TaxKernel.Global2

/-!
# Bangladesh 2026: Government interest on excess advance tax (ITA 2023 s. 161)


Tax year in force: 2026 (income year 2026–27 / assessment year 2027–28, and calendar income year 2026
for banks/insurance/financial institutions under ITA 2023 s. 2(15)).

## Primary Official Statutory Sources
1. **Income-tax Act, 2023 (আয়কর আইন, ২০২৩, Act No. 12 of 2023), s. 161 (Bangla — prevailing text)**:
   - Consolidated official portal (Ministry of Law, Justice & Parliamentary Affairs, Legislative and
     Parliamentary Affairs Division):
     URL: `https://bdlaws.minlaw.gov.bd/act-1429/section-51991.html`
     Fetched: 2026-11-28 UTC; SHA256: `1987a16433b5487f758b083046573d0d3f74d46057c47f7a8fc17c389e4c62e1`
   - Original Bangla Gazette (22 June 2023):
     Held: (pp. 110–111)
     URL: `https://www.dpp.gov.bd/upload_file/gazettes/49182_84425.pdf`
     SHA256: `548be948985991919d9f85bd31a9551664961cecbf578e839b23f42d1e99032e`
   - Consolidated Bengali text (27 Aug 2026):
     Held
     SHA256: `76e80c2dc0b0eb08938a464df97eb3eed7ddbfde011dd53b465a7c8277f3f95a`
   - Verbatim Bangla operative words:
     - s. 161(1): "১৬১। (১) কোনো ব্যক্তির কোনো অর্থবর্ষে অগ্রিম কর হিসাবে পরিশোধকৃত অর্থের সমষ্টি যদি
       নিয়মিত কর নির্ধারণীর মাধ্যমে নিরূপিত করের পরিমাণ অপেক্ষা অধিক হয়, উক্ত অতিরিক্ত পরিশোধকৃত করের উপর
       সরকার বার্ষিক ১০% (দশ শতাংশ) হারে সরল সুদ প্রদান করিবে।"
       (Figure: 10% p.a. simple interest; in force for 2026.)
     - s. 161(2): "(২) উপ-ধারা (১) এর অধীন অতিরিক্ত অগ্রিম কর পরিশোধের উপর সংশ্লিষ্ট করবর্ষের প্রথম দিন
       হইতে উক্ত করবর্ষের নিয়মিত কর নির্ধারণের তারিখ পর্যন্ত, বা সংশ্লিষ্ট করবর্ষের প্রথম দিন হইতে পরবর্তী
       ২ (দুই) বৎসর মেয়াদ পর্যন্ত, এই দুইয়ের মধ্যে যাহা কম, সময়ের জন্য সুদ পরিশোধ করিতে হইবে।"
       (Figure: shorter of [first day of concerned assessment year -> regular assessment date] or
       [2 years from first day of concerned assessment year]; in force for 2026.)

2. **Income-tax Act, 2023, s. 345(2) (Conflict rule — Bangla text prevails)**:
   - URL: `https://bdlaws.minlaw.gov.bd/act-1429/section-52289.html`
     Fetched: 2026-11-28 UTC; SHA256: `6f1740c29d17d4eaa9837d53a260ae633e891ec8c432a248cbaefa079895ebc4`
   - Verbatim Bangla: "৩৪৫। (২) বাংলা ও ইংরেজি পাঠের মধ্যে বিরোধের ক্ষেত্রে বাংলা পাঠ প্রাধান্য পাইবে।"
   - Verbatim English (Authentic English Text Gazette, 16 Oct 2025, p. 10680):
     "345. (2) In case of any conflict between the Bangla and English Text, the Bangla Text shall prevail."

3. **Income-tax Act, 2023, s. 161 (Authentic English Text Gazette, 16 Oct 2025, p. 10563 — textual conflict)**:
   - Held
     SHA256: `c3b3dc1e2a53d864f2763b4473c2b4a4dde75de12f2ada9d538f31ddeaeb7d51`
   - Verbatim English:
     - s. 161(1): "The Government shall pay simple interest at 10% (ten per cent) per annum on the amount
       by which the aggregate sum of advance tax paid during a financial year exceeds the amount of tax
       payable by him as determined on regular assessment."
     - s. 161(2): "The period for which interest under sub-section (1) shall be payable shall be the period
       from the first day of the concerned income year to the date of regular assessment in respect of the
       income of that year or a period of two 2 (years) from the first day of concerned assessment year,
       whichever is shorter."
   - **Textual conflict**: Bangla s. 161(2) starts both limbs from the first day of the concerned
     *assessment year* (`সংশ্লিষ্ট করবর্ষের প্রথম দিন হইতে`), whereas the Authentic English Gazette starts
     limb 1 from the first day of the concerned *income year* (12 months earlier for normal July–June
     income years, 18 months earlier for Jan–Dec bank income years). Under s. 345(2), the Bangla text
     prevails. Default computation uses the Bangla period rule; optional `s161PeriodRule: "english"`
     reproduces the English Gazette limb 1 for comparison.

4. **Income-tax Act, 2023, s. 158 (Advance tax excludes penalty or interest)**:
   - URL: `https://bdlaws.minlaw.gov.bd/act-1429/section-51988.html`
     Fetched: 2026-11-28 UTC; SHA256: `ea04e4cb7d5a15dbfc9aea1bffc06426724cf3ee0955f355637d91778afbc4ed`
   - Verbatim Bangla: "১৫৮। জরিমানা বা সুদ ব্যতীত অগ্রিম কর হিসাবে কোনো করদাতা কর্তৃক পরিশোধিত বা
     তাহার নিকট হইতে আদায়কৃত কোনো অঙ্ক..."

5. **Income-tax Act, 2023, s. 331 (Rounding to nearest Taka, half-up at 50 paisa)**:
   - URL: `https://bdlaws.minlaw.gov.bd/act-1429/section-52275.html`
   - Held
     SHA256: `b320044314c229ac4b2718c60624d306f3118c7739f83001fcd3f6659a54c499`
   - Verbatim Bangla: "৩৩১। এই আইনের অধীন প্রদেয় অর্থ বা প্রত্যর্পণের পরিমাণ নির্ধারণে, টাকার কোনো
     ভগ্নাংশ ৫০ (পঞ্চাশ) পয়সা বা ততোধিক হইলে উহা ১ (এক) টাকা হিসাবে গণ্য হইবে।"

6. **Confirmation that s. 161 is unamended for tax year 2026**:
   - Finance Ordinance, 2025 (Ord. 28 of 2025, held `ord28_2025.pdf`, SHA256
     `6fa18894ad4f989de3d6c46f1220bb85785e10254a95d30c45ed989a29829479`): no amendment to s. 161.
   - Finance (FY 2025–2026) Act, 2026 (Act 89 of 2026, 10 Apr 2026, held `bd_fa2026_1718_adj35.html`,
     SHA256 `cabeb10c13e8369cc7731024b630d367d2ae9c4184ca5b72db6c48af149aac1f`): no amendment to s. 161.
   - Finance Act, 2026 (Act 96 of 2026, 30 Jun 2026, held `bd_fa2026_1725_adj35.html`,
     SHA256 `8c06ecd105c6676e19c313644a4c33b03dd5648244b18268c3627fadd6652db3`): no amendment to s. 161.

## Statutory Conditions Table
| Condition (ITA 2023) | Status | Handling |
|---|---|---|
| Taxpayer is a person (`কোনো ব্যক্তি`, s. 161(1)) | Modelled | Applies to both `.company` (OECD `1200`) and `.household` (OECD `1100`). |
| Aggregate advance tax paid in the financial year, excluding penalty/interest (s. 161(1), s. 158) | Input flag | `advanceTaxPaid` (Int, BDT). Absent or `≤ 0` emits no charge. |
| Tax payable determined on regular assessment (`নিয়মিত কর নির্ধারণীর মাধ্যমে নিরূপিত কর`, s. 161(1)) | Modelled / Input flag | Optional `regularAssessedTax` (Int, BDT); defaults to entity-borne `.cit` (company) or `.pit` (household) tax computed in `prev`. |
| Positive excess (`advanceTaxPaid > assessedTax`, s. 161(1)) | Modelled | `excess := pos (advanceTaxPaid - assessedTax)`; no charge when `excess == 0`. |
| 10% p.a. simple interest (`বার্ষিক ১০% হারে সরল সুদ`, s. 161(1)) | Modelled | `rateBp := 1000` (10%), linear/simple interest. |
| Period start & end, capped at 2 years from first day of concerned assessment year (s. 161(2), s. 345(2)) | Modelled / Input flag | Date mode (`regularAssessmentDate`, optional `assessmentYearStart` default `"2027-07-01"`, optional `incomeYearStart` default `"2026-07-01"` or `"2026-01-01"` for `bank`), day mode (`interestDays` / `daysFromAssessmentYearStart` / `daysFromIncomeYearStart`), or month mode (`interestMonths`). Defaults to Bangla text (`s161PeriodRule := "bangla"`). |
| Day-count convention (Actual/365 vs 366 vs whole months) | Input flag | Not prescribed in s. 161; defaults to Actual/365 (`yearDays := 365`, overrideable to `366`) in date/day mode, exact 2-year cap = `2 * yearDays` (exact 20%), or `/12` (cap 24) in `interestMonths` mode. |
| Rounding to nearest Taka, half-up at 50 paisa (s. 331) | Modelled | `divR .halfUp`. |
| Subsequent revision / appeal / re-assessment adjustments (s. 161 interaction with s. 180/183/286) | Not modelled | Single regular-assessment figure per input line; refund delay interest under s. 151/152 separate. |

## Optional Input Keys (read from `company` for companies, `household` for households, or top-level JSON)
- `advanceTaxPaid` (`Int`, BDT): aggregate advance tax paid during the financial year (excluding penalty/interest per s. 158). Required (> 0) to trigger s. 161 computation.
- `regularAssessedTax` (`Int`, BDT, optional): tax determined on regular assessment; defaults to computed `.cit` / `.pit` due in `prev`.
- `regularAssessmentDate` (`String`, `"YYYY-MM-DD"`, date mode): date of regular assessment.
- `assessmentYearStart` (`String`, `"YYYY-MM-DD"`, optional): first day of concerned assessment year (defaults to `"2027-07-01"` for tax year 2026).
- `incomeYearStart` (`String`, `"YYYY-MM-DD"`, optional): first day of concerned income year (defaults to `"2026-01-01"` if `bank` company flag is set, else `"2026-07-01"`).
- `interestDays` (`Int`, optional, day mode): elapsed days from start date to regular assessment date (aliases: `daysFromAssessmentYearStart` for Bangla rule, `daysFromIncomeYearStart` for English rule).
- `interestMonths` (`Int`, optional, month mode): elapsed whole months from start date to regular assessment date (capped at 24).
- `yearDays` (`Int`, optional, default `365`): day-count denominator in date/day mode (`365` or `366`).
- `s161PeriodRule` (`String`, optional, default `"bangla"`): `"bangla"` (prevailing per s. 345(2)) or `"english"` (Authentic English Gazette 16 Oct 2025 comparative text).
-/

namespace BdGlobal.Y2026.Req70AdvanceTaxInterest
open TaxKernel TaxKernel.Global Lean

/-- ITA 2023 s. 161(1): 10% p.a. simple interest (`1000` basis points). -/
def rateBp : Int := 1000

/-- ITA 2023 s. 161(2): statutory maximum period of 2 years (24 months). -/
def capYears : Nat := 2
def capMonths : Int := 24

/-- Sub-national level: none (national Act, central government). -/
def level : Level := .central

/-- Look up an object field in the entity sub-object (`company` or `household`) first, then top-level `raw`. -/
private def lookupField (g : CanonGlobal) (k : String) : Option Json :=
  let subKey := if g.entity == .company then "company" else "household"
  let inSub := match g.raw.getObjVal? subKey with
    | .ok sub => match sub.getObjVal? k with | .ok v => some v | .error _ => none
    | .error _ => none
  match inSub with
  | some v => some v
  | none => match g.raw.getObjVal? k with | .ok v => some v | .error _ => none

private def getOptInt (g : CanonGlobal) (k : String) : Option Int :=
  match lookupField g k with
  | some (.num n) => some (numToInt n)
  | _ => none

private def getOptStr (g : CanonGlobal) (k : String) : Option String :=
  match lookupField g k with
  | some (.str s) => some s
  | _ => none

/-- Gregorian leap-year predicate. -/
def isLeapYear (y : Int) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || (y % 400 == 0)

/-- Days in Gregorian month `m` (`1..12`) of year `y`. -/
def daysInMonth (y m : Int) : Int :=
  if m == 2 then (if isLeapYear y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30
  else 31

/-- Howard Hinnant's civil-to-days algorithm (exact Gregorian day number from 1970-01-01). -/
def daysFromCivil (y m d : Int) : Int :=
  let y' := if m ≤ 2 then y - 1 else y
  let era := (if y' ≥ 0 then y' else y' - 399) / 400
  let yoe := y' - era * 400
  let doy := (153 * (m + (if m > 2 then -3 else 9)) + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Parse a strict ISO `"YYYY-MM-DD"` date into `(y, m, d)`. -/
def parseIsoDate (s : String) : Option (Int × Int × Int) :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
      if ys.length == 4 && ms.length == 2 && ds.length == 2 then
        match ys.toInt?, ms.toInt?, ds.toInt? with
        | some y, some m, some d =>
            if 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ daysInMonth y m then some (y, m, d) else none
        | _, _, _ => none
      else none
  | _ => none

/-- Add `n` calendar years to `(y, m, d)`, clamping Feb 29 to Feb 28 in non-leap target years. -/
def addYears (dt : Int × Int × Int) (n : Nat) : Int × Int × Int :=
  let (y, m, d) := dt
  let y2 := y + Int.ofNat n
  let d2 := min d (daysInMonth y2 m)
  (y2, m, d2)

/-- Effective days under ITA 2023 s. 161(2) in date mode:
- Limb 1: `startDt` to `assessDt` (Bangla: `ayStartDt`; English Gazette: `iyStartDt`).
- Limb 2: 2 calendar years from `ayStartDt` (`addYears ayStartDt 2`), mapped to exact `2 * yearDays`
  so the statutory 2-year cap produces exact 20% simple interest (`2 * 10%`). -/
def dateModeEffectiveDays (startDt ayStartDt assessDt : Int × Int × Int) (yearDays : Int) : Int :=
  let startN := daysFromCivil startDt.1 startDt.2.1 startDt.2.2
  let assessN := daysFromCivil assessDt.1 assessDt.2.1 assessDt.2.2
  let capDt := addYears ayStartDt capYears
  let capN := daysFromCivil capDt.1 capDt.2.1 capDt.2.2
  let capDays := Int.ofNat capYears * yearDays
  if assessN < startN then 0
  else if assessN ≥ capN then capDays
  else min (assessN - startN) capDays

/-- Simple interest at 10% p.a. over `effDays / yearDays`, rounded half-up per ITA 2023 s. 331. -/
def interestByDays (excess effDays yearDays : Int) : Int :=
  if excess ≤ 0 || effDays ≤ 0 || yearDays ≤ 0 then 0
  else divR .halfUp (excess * rateBp * effDays) (BP * yearDays)

/-- Simple interest at 10% p.a. over `effMonths / 12`, rounded half-up per ITA 2023 s. 331. -/
def interestByMonths (excess effMonths : Int) : Int :=
  if excess ≤ 0 || effMonths ≤ 0 then 0
  else divR .halfUp (excess * rateBp * effMonths) (BP * 12)

/-- Default assessment-year start for tax year 2026 (income year 2026–27 / calendar 2026 -> AY 2027–28). -/
def defaultAyStart : String := "2027-07-01"

/-- Default income-year start for tax year 2026 (`2026-01-01` for banks/FIs per s. 2(15), else `2026-07-01`). -/
def defaultIyStart (g : CanonGlobal) : String :=
  if g.entity == .company && g.company.flags.contains "bank" then "2026-01-01" else "2026-07-01"

/-- Target OECD heading: `1200` (`.cit`) for companies, `1100` (`.pit`) for households. -/
def targetOecd (g : CanonGlobal) : Oecd :=
  if g.entity == .company then .cit else .pit

/-- Entity-borne assessed income tax already computed in `prev`. -/
def assessedFromPrev (g : CanonGlobal) (prev : List Charge) : Int :=
  let o := targetOecd g
  pos (isum ((prev.filter (fun c => c.bearer == .entity && c.oecd == o)).map (·.due)))

/-- Resolved period representation for s. 161(2). -/
inductive PeriodSpec where
  | byDays (effDays : Int) (yearDays : Int) (ruleUsed : String) (conflictNote : Option String)
  | byMonths (effMonths : Int) (ruleUsed : String)
  | missing (reason : String)
  deriving Repr, DecidableEq

/-- Resolve the s. 161(2) period from inputs. Does not guess when period inputs are absent. -/
def resolvePeriod (g : CanonGlobal) : PeriodSpec :=
  let rule := (getOptStr g "s161PeriodRule").getD "bangla"
  if rule != "bangla" && rule != "english" then
    .missing s!"ITA 2023 s. 161(2): invalid s161PeriodRule '{rule}' (expected 'bangla' or 'english')"
  else
    let yearDays := (getOptInt g "yearDays").getD 365
    if yearDays ≤ 0 then
      .missing "ITA 2023 s. 161: yearDays must be positive (365 or 366)"
    else
      match getOptStr g "regularAssessmentDate" with
      | some assessStr =>
          let ayStr := (getOptStr g "assessmentYearStart").getD defaultAyStart
          let iyStr := (getOptStr g "incomeYearStart").getD (defaultIyStart g)
          match parseIsoDate assessStr, parseIsoDate ayStr, parseIsoDate iyStr with
          | some assessDt, some ayDt, some iyDt =>
              let banglaDays := dateModeEffectiveDays ayDt ayDt assessDt yearDays
              let englishDays := dateModeEffectiveDays iyDt ayDt assessDt yearDays
              let chosen := if rule == "english" then englishDays else banglaDays
              let conflict :=
                if banglaDays != englishDays then
                  some s!"ITA 2023 s. 161(2) textual conflict (s. 345(2) Bangla prevails): assessment date {assessStr} yields {banglaDays} days under Bangla text (from AY start {ayStr}) vs {englishDays} days under Authentic English Gazette 16 Oct 2025 (from IY start {iyStr}); applied '{rule}' ({chosen} days)"
                else none
              .byDays chosen yearDays rule conflict
          | none, _, _ => .missing s!"ITA 2023 s. 161(2): malformed regularAssessmentDate '{assessStr}' (expected YYYY-MM-DD)"
          | _, none, _ => .missing s!"ITA 2023 s. 161(2): malformed assessmentYearStart '{ayStr}' (expected YYYY-MM-DD)"
          | _, _, none => .missing s!"ITA 2023 s. 161(2): malformed incomeYearStart '{iyStr}' (expected YYYY-MM-DD)"
      | none =>
          let explicitDays :=
            if rule == "english" then
              (getOptInt g "daysFromIncomeYearStart").orElse (fun _ => getOptInt g "interestDays")
            else
              (getOptInt g "daysFromAssessmentYearStart").orElse (fun _ => getOptInt g "interestDays")
          match explicitDays with
          | some d =>
              if d < 0 then .missing "ITA 2023 s. 161(2): interest days cannot be negative"
              else .byDays (min d (Int.ofNat capYears * yearDays)) yearDays rule none
          | none =>
              match getOptInt g "interestMonths" with
              | some m =>
                  if m < 0 then .missing "ITA 2023 s. 161(2): interestMonths cannot be negative"
                  else .byMonths (min m capMonths) rule
              | none =>
                  .missing "ITA 2023 s. 161(2): advanceTaxPaid provided without assessment period (supply regularAssessmentDate, interestDays, or interestMonths)"

def statuteTag (ruleUsed : String) : String :=
  if ruleUsed == "english" then
    "ITA 2023 s. 161(1)-(2) (Authentic English Gazette 16 Oct 2025 comparative period from IY start; note Bangla prevails under s. 345(2)); s. 158; s. 331 (half-up to Tk 1); 2026"
  else
    "ITA 2023 s. 161(1)-(2) (Bangla text prevailing per s. 345(2): 10% p.a. simple interest from AY start to regular assessment date, capped at 2 years); s. 158; s. 331 (half-up to Tk 1); 2026"

/-- Compute the refundable government-interest charge under ITA 2023 s. 161.
Returns `[]` whenever `advanceTaxPaid` is absent or `≤ 0`, or when there is no excess over regular assessed tax. -/
def run (_ : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match getOptInt g "advanceTaxPaid" with
  | none => []
  | some adv =>
      if adv ≤ 0 then []
      else
        let assessedOpt := getOptInt g "regularAssessedTax"
        match assessedOpt with
        | some a =>
            if a < 0 then []
            else
              let excess := pos (adv - a)
              if excess ≤ 0 then []
              else
                match resolvePeriod g with
                | .byDays effDays yearDays ruleUsed _ =>
                    let interest := interestByDays excess effDays yearDays
                    if interest ≤ 0 then []
                    else
                      [charge (targetOecd g)
                        "Government interest on excess advance tax (ITA 2023 s. 161)"
                        excess id (fun _ => 0)
                        (credit := interest) (refundable := true)
                        (event := "excess advance tax refund")
                        (level := level) (bearer := .entity)
                        (statute := statuteTag ruleUsed)]
                | .byMonths effMonths ruleUsed =>
                    let interest := interestByMonths excess effMonths
                    if interest ≤ 0 then []
                    else
                      [charge (targetOecd g)
                        "Government interest on excess advance tax (ITA 2023 s. 161)"
                        excess id (fun _ => 0)
                        (credit := interest) (refundable := true)
                        (event := "excess advance tax refund")
                        (level := level) (bearer := .entity)
                        (statute := statuteTag ruleUsed)]
                | .missing _ => []
        | none =>
            let assessed := assessedFromPrev g prev
            let excess := pos (adv - assessed)
            if excess ≤ 0 then []
            else
              match resolvePeriod g with
              | .byDays effDays yearDays ruleUsed _ =>
                  let interest := interestByDays excess effDays yearDays
                  if interest ≤ 0 then []
                  else
                    [charge (targetOecd g)
                      "Government interest on excess advance tax (ITA 2023 s. 161)"
                      excess id (fun _ => 0)
                      (credit := interest) (refundable := true)
                      (event := "excess advance tax refund")
                      (level := level) (bearer := .entity)
                      (statute := statuteTag ruleUsed)]
              | .byMonths effMonths ruleUsed =>
                  let interest := interestByMonths excess effMonths
                  if interest ≤ 0 then []
                  else
                    [charge (targetOecd g)
                      "Government interest on excess advance tax (ITA 2023 s. 161)"
                      excess id (fun _ => 0)
                      (credit := interest) (refundable := true)
                      (event := "excess advance tax refund")
                      (level := level) (bearer := .entity)
                      (statute := statuteTag ruleUsed)]
              | .missing _ => []

/-- Surface missing/invalid period inputs and the ITA 2023 s. 161(2) Bangla-vs-English period conflict. -/
def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  match getOptInt g "advanceTaxPaid" with
  | none => []
  | some adv =>
      if adv ≤ 0 then []
      else
        let negAssessed := match getOptInt g "regularAssessedTax" with
          | some a => if a < 0 then ["ITA 2023 s. 161: regularAssessedTax cannot be negative"] else []
          | none => []
        let periodNotes := match resolvePeriod g with
          | .missing msg => [msg]
          | .byDays _ _ _ (some conflict) => [conflict]
          | .byDays _ _ _ none => []
          | .byMonths _ _ => []
        negAssessed ++ periodNotes

def family : Family :=
  { name := "1100/1200 government interest on excess advance tax (ITA 2023 s. 161)",
    covers := [.cit, .pit],
    run := run }

-- Unit checks (exact statutory arithmetic and edge cases)
#guard daysFromCivil 1970 1 1 == 0
#guard daysFromCivil 2027 7 1 - daysFromCivil 2026 7 1 == 365
#guard daysFromCivil 2028 7 1 - daysFromCivil 2027 7 1 == 366
#guard daysFromCivil 2027 10 1 - daysFromCivil 2027 7 1 == 92
#guard daysFromCivil 2027 10 1 - daysFromCivil 2026 7 1 == 457
#guard dateModeEffectiveDays (2027, 7, 1) (2027, 7, 1) (2027, 10, 1) 365 == 92
#guard dateModeEffectiveDays (2026, 7, 1) (2027, 7, 1) (2027, 10, 1) 365 == 457
#guard dateModeEffectiveDays (2027, 7, 1) (2027, 7, 1) (2029, 7, 1) 365 == 730
#guard dateModeEffectiveDays (2027, 7, 1) (2027, 7, 1) (2031, 1, 1) 365 == 730
#guard dateModeEffectiveDays (2027, 7, 1) (2027, 7, 1) (2027, 3, 1) 365 == 0
#guard interestByDays 1000000 365 365 == 100000
#guard interestByDays 1000000 730 365 == 200000
#guard interestByDays 1000000 92 365 == 25205
#guard interestByDays 1000000 457 365 == 125205
#guard interestByMonths 1000000 12 == 100000
#guard interestByMonths 1000000 24 == 200000
-- s. 331 half-up rounding at 50 paisa: 1005 * 10% * 1/2 = 50.25 -> 50; 1010 * 10% * 1/2 = 50.50 -> 51
#guard interestByMonths 1005 6 == 50
#guard interestByMonths 1010 6 == 51
-- Absent advanceTaxPaid emits no charges
#guard (run [] {} []).isEmpty

end BdGlobal.Y2026.Req70AdvanceTaxInterest
