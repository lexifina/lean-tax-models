import ChGlobal.Pit
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# CH 2025: employer social contributions (2200) and payroll taxes (3000)

Source: fedlex consolidations kept by the 1.x model (`germanic/ch/law/ahvg_2025-01-01.html`, `avig_2025-05-01.html`).
* IVG Art. 3: 1.4 % combined IV; EOG Art. 27: contributions by insured and employer.
* BSV Entwicklung der Beitragssaetze 1948-2026: EO 0.5 % from 2021; AHV/IV/EO 10.6 %.
* Official AHV/IV leaflet 2.01, 1 January 2026, paragraph 3: employer share 5.3 %.
* Evidence captured in loopholes/cover/HH1/CH/law (BSV history and ahv_iv_contributions).
* AHVG Art. 5 / 13: "ein Beitrag von 4,35 Prozent" (employee and employer each)
* AVIG Art. 3 (2): "Bis zum massgebenden, auf den Monat umgerechneten Höchstbetrag des versicherten Verdienstes der obligatorischen Unfallversicherung beträgt der Beitragssatz 2,2 Prozent" (half each; the UVV maximum, 148 200 Fr., not read here)
-/

namespace ChGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := Contribution.withContribId ( { name := "AHV/IV/EO-Beitrag Arbeitgeber", sched := Schedule.flat 530, ceiling := -1 }) ⟨"ChGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide
def c1 : Contribution := Contribution.withContribId ( { name := "ALV-Beitrag Arbeitgeber", sched := Schedule.flat 110, ceiling := 148200 }) ⟨"ChGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_valid : TaxKernel.Contribution.wf c1 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "AHVG Art. 13; IVG Art. 3; EOG Art. 27: Arbeitgeber AHV 4,35 %, IV 0,7 %, EO 0,25 % (BSV Beitragssatzentwicklung 2021-2026)"),
   (c1, .sscEmployer, "AVIG Art. 3 (2), Art. 6: 2,2 Prozent je zur Hälfte bis zum Höchstbetrag des versicherten Verdienstes (148 200 Fr.)")]

/-- AHVV Art.6quater(1)-(3), federal Switzerland, official20250101/20260101:
"je Arbeitgeber den Freibetrag von 16 800 Franken im Jahr";
"verhältnismässig reduziert"; "jedem Arbeitgeber einzeln";
"Die gewählte Beitragserhebung wird automatisch ... weitergeführt".
https://www.fedlex.admin.ch/filestore/fedlex.data.admin.ch/eli/cc/63/1185_1183_1185/20250101/de/html/fedlex-data-admin-ch-eli-cc-63-1185_1183_1185-20250101-de-html.html
2025 SHA2561e221d63fa0569d6444ea93737e4519370242c2af7b1f894da5b516cf7e9cd52;
2026 SHA2560326786b15dff8816fc340b23d4f4f6a1ff92eb53fb452184e5d782da1c593ae.
Both yearkeys: complete declared ordinary insured wages per distinct employer,
reference month beforeJanuary1, wholecalendar activity months and effective
full-wage election (including a continued earlier election). These are input
facts; incomplete supplied per-employer details retain full wages with a scope warning.
Ages64/65, within-year reference transitions and fractionalmonths are outside
this profile. No contribution rate is changed: BSV official history Ab2021
employed AHV/IV/EO total10.6 through2025/2026, employerhalf5.3;
https://www.bsv.admin.ch/dam/de/sd-web/p1k1Z4DTI902/Entwicklung_Beitragss%C3%A4tze_2026.pdf
SHA2566bcbe06cc3eafbeae5aff6213b2dbd978162861e5b1c0f48ac2bb924ea0cdf6c. -/
def employerAhvDetailsValid (g : CanonGlobal) (i : Nat) (a : Adult) : Bool :=
  let xs := (g.household.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  let raw := (xs[i]?).getD Lean.Json.null
  let employers := (raw.getObjValD TaxKernel.K.«chAhvEmployers».name).getArr?.toOption.getD #[]
  a.age >= 66 &&
    (raw.getObjValAs? Bool "chAhvEmployerFactsComplete").toOption == some true &&
    !employers.isEmpty && employers.all (fun e =>
      let w := (e.getObjValAs? Int "wages").toOption.getD (-1)
      let m := (e.getObjValAs? Int "activityMonths").toOption.getD 0
      w >= 0 && m > 0 && m <= 12 &&
      (e.getObjValAs? Bool "ahvInsured").toOption == some true &&
      (e.getObjValAs? Bool "ordinaryWages").toOption == some true &&
      (e.getObjValAs? Bool "referenceBeforeYear").toOption == some true &&
      (e.getObjValAs? Bool "fullCalendarMonths").toOption == some true &&
      (e.getObjValAs? Bool "fullWageElection").toOption.isSome) &&
    employers.foldl (fun total e => total +
      (e.getObjValAs? Int "wages").toOption.getD 0) 0 == a.wages

def employerAhvBasis (g : CanonGlobal) (i : Nat) (a : Adult) : Int :=
  let xs := (g.household.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  let raw := (xs[i]?).getD Lean.Json.null
  let employers := (raw.getObjValD TaxKernel.K.«chAhvEmployers».name).getArr?.toOption.getD #[]
  let valid := employerAhvDetailsValid g i a
  -- AHVV6quater(1)-(3): this is a conditional ordinary full-year/no-election
  -- estimate when employer facts are missing. CH output marks2200 uncomputed;
  -- this estimate does not establish eligibility for an assessed allowance.
  -- Complete employer details override the representative estimate.
  let hasDetails := (raw.getObjVal? TaxKernel.K.«chAhvEmployers».name).isOk ||
    (raw.getObjVal? TaxKernel.K.«chAhvEmployerFactsComplete».name).isOk
  -- OWN2 2026-11-29: AHVV Art. 6quater Abs. 1 (fedlex 20250101 SHA256 1e221d63..., 20260101 SHA256 0326786b...): "nur für den Teil Beiträge erhoben, der je Arbeitgeber den Freibetrag von 16 800 Franken im Jahr übersteigt".
  -- The allowance is per worker and per employer; the household's size is not a condition. The same default profile
  -- (one employer, full year, no election) now applies to each adult aged 66+, as the employee share already does.
  let ordinarySingle := a.age >= 66 && !hasDetails &&
    (raw.getObjValAs? Bool "chAhvInsured").toOption.getD true &&
    (raw.getObjValAs? Bool "chAhvFullYear").toOption.getD true &&
    (raw.getObjValAs? Bool "chAhvEmployerOrdinaryWages").toOption.getD true &&
    !(raw.getObjValAs? Bool "chAhvEmployerFullWageElection").toOption.getD false
  if !valid then (if ordinarySingle then max 0 (a.wages - 16800) else a.wages) else
    employers.foldl (fun total e =>
      let w := (e.getObjValAs? Int "wages").toOption.getD 0
      let m := (e.getObjValAs? Int "activityMonths").toOption.getD 0
      let elected := (e.getObjValAs? Bool "fullWageElection").toOption.getD true
      total + (if elected then w else max 0 (w - 16800 * m / 12))) 0

/-- AHVV6quater(2)-(3), both2025/2026:
"Die gewählte Beitragserhebung wird automatisch ... weitergeführt".
An explicit full-wage election reports the effective policy, including a
continued earlier election. No-election alone does not establish employer
count or activity months; that allowance needs complete per-employer facts. -/
def employerAhvAllowanceEstablished (g : CanonGlobal) (i : Nat) (a : Adult) : Bool :=
  let xs := (g.household.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  let raw := (xs[i]?).getD Lean.Json.null
  employerAhvDetailsValid g i a ||
    ((raw.getObjValAs? Bool "chAhvEmployerFullWageElection").toOption == some true &&
     (raw.getObjValAs? Bool "chAhvInsured").toOption.getD true &&
     (raw.getObjValAs? Bool "chAhvEmployerOrdinaryWages").toOption.getD true)

/-- Missing allowance/election/activity facts do not produce a complete2200
assessment. Age66+ ordinary wage profiles only; earlier reference transitions
and other insurance conditions are not certified by this marker. -/
def employerAhvAllowanceIssues (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .household then [] else
  (g.household.adults.zipIdx).filterMap fun (a, i) =>
    if a.age >= 66 && a.wages > 0 && !employerAhvAllowanceEstablished g i a then
      some (Lean.Json.mkObj [
        ("code", Lean.Json.str "employer_ahv_allowance_profile_unresolved"),
        ("event", Lean.Json.str s!"adult {i+1}"),
        ("taxHeads", Lean.toJson (["2200"] : List String)),
        ("reason", Lean.Json.str "AHVV6quater(1)-(3): employer-specific activity and effective-election facts, including continued elections, are missing or incomplete. The employer AHV/IV/EO amount is a conditional estimate; its allowance assessment remains uncomputed.")])
    else none

/-- Employment days of adult `i` when under 360 (AVIG Art. 3 Abs. 4 pro-rata ceiling); 0 = whole year. -/
def alvPartDays (g : CanonGlobal) (i : Nat) : Nat :=
  let xs := (g.household.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  let d := TaxKernel.K.«employmentDays».nat ((xs[i]?).getD Lean.Json.null) 0
  if d < 360 then d else 0

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      -- AVIG Art.2(2)(c),(d), unchanged in all 2025 versions and 1 January 2026:
      -- "Arbeitgeber für Lohnzahlungen an Personen nach den Buchstaben b und c".
      -- AHVG Art.21(1): "Personen, die das 65. Altersjahr vollendet haben".
      -- age66+ puts the reference-age month before this calendar year.
      -- Ages64/65 need the birthday/transition date; their existing treatment is retained.
      let alvExempt := a.age >= 66 && c.isContrib c1
      -- AHVV6quater: apply each employer's declared activity/election allowance.
      let ahvProfile := c.isContrib c0 && a.age >= 66
      charge o c.name a.wages
        (fun x => if ahvProfile then employerAhvBasis g i a else x)
        -- Equal5.3% employer share on the reduced base; wholeCHF output uses
        -- the employee head's nearest-franc convention, not payment rounding.
        (fun x => if alvExempt then 0
          -- AVIG Art. 3 Abs. 4: part-year employment, pro-rata ceiling (148 200 / 360 per day).
          else if c.isContrib c1 && alvPartDays g i != 0 then
            divR .halfUp (110 * min x (148200 * (alvPartDays g i : Int) / 360)) BP
          else if ahvProfile && x < a.wages then
          divR .halfUp (530 * x) BP else c.amount x)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
        (statute := if alvExempt then
          "AVIG Art.2(2)(c),(d); AHVG Art.21(1): employer exemption after reference-age month, age66+; official 2025/2026 texts"
          else if ahvProfile then
            st ++ "; AHVV Art.6quater(1)-(3),2025/2026: established effective full-wage election or complete per-employer reference/activity/election facts determine the basis; otherwise this amount is a conditional estimate and2200 remains uncomputed"
          else st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

/- AHVG arts.8/9; AHVV arts.19/21/22; IVG art.3; EOG art.27.
2025 combined rates: official notice 1.2025, section2, held copy from
https://www.ahv-iv.ch/p/1.2025.d . AHVG dated primary text:
https://fedlex.data.admin.ch/eli/cc/63/837_843_843/20250101/de
Reported net-income addback: BSV WSN2025 paras1169-1182,
https://sozialversicherungen.admin.ch/de/d/6954/download?version=20 .
Rates are per100000 of contribution income, which is rounded down to CHF100.
This family covers ordinary insured self-employment before reference age.
Generic selfEmployment is profit after business deductions, before personal
AHV/IV/EO contributions. For a single adult, positive chSelfReportedNetIncome
instead declares the tax authority's reported net amount after those deductions.
Investment interest, partial insurance years and retirement profiles are not
computed here. The net-income input is restricted to zero invested equity. -/
/-- AHVG Arts.3(1bis),(3),10; federal Switzerland, ordinary full-year
insured residents aged21..63. Official 2025 notice1.2025 section3 and 2026
leaflet2.03 sections3..8: "unter CHF 350 000.00 530.00", "ab CHF
350 000.00 636.00", then CHF106 per CHF50000 through CHF1750000,
CHF159 per further CHF50000, maximumCHF26500 at CHF8950000.
"Vermögen und mit 20 vervielfachtes jährliches Renteneinkommen";
"Bei Verheirateten ... Hälfte des ehelichen Vermögens";
"Vermögenserträge" excluded from pension-income basis (section7).
2025: https://www.ahv-iv.ch/p/1.2025.d, version1January2025.
2026: https://www.ahv-iv.ch/p/2.03.d, version1January2026,
SHA256117702f2085c5f5a14daea198322570e3bcb5fa96585fc2de0bcacd84a4c9e8f.
Held official sources and annual hashes: ownch/ahv_adjustments_2025.meta.json
and ownch/ahv_nonemployed_2026.meta.json. -/
def nonEmployedAmount (basis : Int) : Int :=
  if basis < 350000 then 530
  else if basis <= 1750000 then 636 + ((basis - 350000) / 50000) * 106
  else min 26500 (3604 + ((basis - 1750000) / 50000) * 159)

def adultRaw (g : CanonGlobal) (i : Nat) : Lean.Json :=
  let xs := (g.household.raw.getObjValD TaxKernel.K.«adults».name).getArr?.toOption.getD #[]
  (xs[i]?).getD Lean.Json.null

def adultFlag (g : CanonGlobal) (i : Nat) (key : String) (fallback : Bool := false) : Bool :=
  ((adultRaw g i).getObjValAs? Bool key).toOption.getD fallback

/-- An explicit zero business result needs chSelfActive=true; a negative result
already declares an activity. AHVG8(2): "Mindestbeitrag ... es sei denn,
dieser Betrag sei bereits auf seinem massgebenden Lohn entrichtet worden".
2025 notice1.2025 section2 and 2026 leaflet2.02 section4:
"weniger als 10 100 Franken ... Mindestbeitrag von 530 Franken". -/
def selfActive (g : CanonGlobal) (i : Nat) (a : Adult) : Bool :=
  a.selfEmployment != 0 || adultFlag g i "chSelfActive"

def nonEmployedBasis (g : CanonGlobal) : Int :=
  let declared := (g.raw.getObjValAs? Int "chAhvNetWealth").toOption.getD
    (((g.raw.getObjValD TaxKernel.K.«netWealth».name).getObjValAs? Int "net").toOption.getD 0)
  let pensions := g.household.adults.foldl (fun s a => s + pos a.pension) 0
  let b := pos declared + 20 * pensions
  if g.household.married then b / 2 else b

/- chAhvInsured/chAhvFullYear default to the ordinary resident full-year
profile. chAhvExempt declares a proved exemption; chAhvSpouseMinimumPaid
jointly attests an employed insured spouse and paid double minimum under
AHVG3(3). chAhvMinimumOnly declares a category under AHVG10(2).
AHVG3(3),10; official2025notice1.2025 and2026leaflet2.03 sections3-4:
"Vermögen und dem 20-fachen jährlichen Renteneinkommen.";
"Bei Verheirateten ... Hälfte des ehelichen Vermögens".
Unmarried non-working adults are assessed individually even when another adult
works. For unrelated multiple adults, adult chAhvNetWealth and own pension
form the basis; absent individual wealth defaults its component to zero,
so the contribution based on own pension is a lower-bound estimate,
not an allocation of household wealth. chAhvNonEmployed retains
explicit non-employment assessment for married/other mixed households. Partial-year and
reference-age-transition assessment is not computed. -/
/-- AHVG3(1bis),21 and AHV21 transitional provision(a), both2025/2026:
"Sie dauert bis zum Ende des Monats ... das Referenzalter ... erreichen".
Input age64 does not establish a whole-calendar contribution period: the
sex/birthdate/reference transition must be established. For one unmarried
adult, chAhvNonEmployedFullYearReferenceLiabilityConfirmed attests liability
through all twelve contribution months, including the reference-age month
where applicable. Other insurance/activity/exemption conditions still apply.
Official dated URLs/hashes/words: ownch/Xad26cf0d_reference_sources.json and
Xad26cf0d_transition_annual_quotes.json. Annual indexed schedule unchanged. -/
def nonEmployedReferenceFullYear (g : CanonGlobal) (i : Nat) (a : Adult) : Bool :=
  a.age < 64 || (a.age == 64 && !g.household.married &&
    g.household.adults.length == 1 &&
    adultFlag g i "chAhvNonEmployedFullYearReferenceLiabilityConfirmed")

def nonEmployedReferenceIssues (g : CanonGlobal) : List Lean.Json :=
  if (g.year != 2025 && g.year != 2026) || g.entity != .household ||
      g.household.married || g.household.adults.length != 1 then [] else
  (g.household.adults.zipIdx).filterMap fun (a,i) =>
    let raw := adultRaw g i
    let amount := fun key => (raw.getObjValAs? Int key).toOption.getD 0
    -- AHVG3(1bis), DBG17(1), both2025/2026: "alle Einkünfte ...
    -- andere geldwerte Vorteile". Concept work benefits are already assessed
    -- as employment remuneration even when pre-concept cash wages are zero.
    -- BVG Art. 1 Abs. 2 / DBG Art. 17 Abs. 1 (2025/2026): zero-earnings employer
    -- pension contribution without special eligibility is assessed as work income.
    let workBenefit := (["employeeShareBenefit", "employerHousingValue",
      "companyCarListPrice"].any fun key => amount key > 0) ||
      (amount "employerPensionContribution" > 0 &&
       (adultFlag g i "employerPensionCurrentRemunerationConfirmed" ||
        !adultFlag g i "employerPensionSpecialEligible"))
    if a.age == 64 && a.wages <= 0 && !workBenefit && !selfActive g i a &&
        adultFlag g i "chAhvInsured" true && adultFlag g i "chAhvFullYear" true &&
        !adultFlag g i "chAhvExempt" && !adultFlag g i "chAhvSpouseMinimumPaid" &&
        !nonEmployedReferenceFullYear g i a then
      some (Lean.Json.mkObj [
        ("code", Lean.Json.str "non_employed_reference_profile_unresolved"),
        ("event", Lean.Json.str s!"adult {i+1}"),
        ("confirmationField", Lean.Json.str "chAhvNonEmployedFullYearReferenceLiabilityConfirmed"),
        ("taxHeads", Lean.toJson (["2100"] : List String)),
        ("reason", Lean.Json.str "AHVG3(1bis)/21 and AHV21 transitional provision(a), 2025/2026: the age64 non-employed contribution period needs sex/birthdate/reference-month facts. No annual waiver is established by the omitted charge. The non-employed assessment remains uncomputed until full-calendar liability or the actual partial contribution period is established.")])
    else none

def selfRate2025 (w : Int) : Int :=
  let bands : List (Int × Int) :=
    [(17600,5371),(23000,5494),(25500,5617),(28000,5741),
     (30500,5864),(33000,5987),(35500,6235),(38000,6481),
     (40500,6728),(43000,6976),(45500,7222),(48000,7469),
     (50500,7840),(53000,8209),(55500,8580),(58000,8951),(60500,9321)]
  ((bands.find? fun p => w < p.1).map Prod.snd).getD 10000

def selfDeclaredNet2025 (g : CanonGlobal) : Int :=
  if g.household.adults.length == 1 then
    pos ((g.raw.getObjValAs? Int "chSelfReportedNetIncome").toOption.getD 0)
  else 0

def selfBasis2025 (g : CanonGlobal) (profit : Int) : Int :=
  let net := selfDeclaredNet2025 g
  let gross := if net > 0 then
    if net < 10100 then net + 530
    else divR .down (net * 100000) (100000 - selfRate2025 net)
    else pos profit
  (gross / 100) * 100

def selfAmount2025 (g : CanonGlobal) (profit : Int) : Int :=
  -- AHVG8(2), official2025notice1.2025section2/2026leaflet2.02section4:
  -- an active loss-making business still owes the CHF530 combined minimum.
  let net := selfDeclaredNet2025 g
  let relevant := if net > 0 then net else profit
  let ancillary := (g.raw.getObjValAs? Bool "chSelfAncillaryExempt").toOption.getD false
  let minimumPaid := (g.raw.getObjValAs? Bool "chSelfMinimumPaidEmployment").toOption.getD false
  if ancillary && relevant <= 2500 then 0 else
  let b := selfBasis2025 g profit
  if b < 10100 && !minimumPaid then 530
  else divR .down (b * selfRate2025 b) 100000

/-- OWN4 2026-11-29 (LR7 REVIEW 08bedfabeaea, 0a3841b7b519). AHVV (SR 831.101) Art. 19, fedlex consolidation of
2026-01-01 (quality/OWN4/law/CH/ahvv_20260101.html, sha256 0326786b15dff881...): «Vom Einkommen aus einer
nebenberuflich ausgeübten selbstständigen Erwerbstätigkeit, das 2500 Franken im Kalenderjahr nicht übersteigt, werden die
Beiträge nur auf Verlangen des Versicherten erhoben», in this wording since 1 Jan 2025 (V vom 28. Aug. 2024, AS 2024
462; footnote 92), so for 2025 and 2026 (the 2026 key runs this family as 2025). Conditions: income of the
self-employment at most 2500 (a loss included), modelled; the self-employment is a side activity, modelled as wages
above the self-employment income when the line does not state chSelfAncillaryExempt (stated: the owner's rule below
applies); a request by the insured, not modelled (none taken). -/
def art19Default (g : CanonGlobal) (a : Adult) : Bool :=
  let net := selfDeclaredNet2025 g
  let relevant := if net > 0 then net else a.selfEmployment
  (g.raw.getObjValAs? Bool "chSelfAncillaryExempt").toOption.isNone &&
    0 < a.wages && a.selfEmployment < a.wages && relevant ≤ 2500

/-- AHVG Art. 3 Abs. 3 lit. a; AHVV Art. 28bis; AHV/IV-Merkblatt 2.03 Ziff. 3 (Stand 1.1.2026,
https://www.ahv-iv.ch/p/2.03.d, held PDF ahv_nonemployed_2026.pdf):
«Sie müssen keine eigenen Beiträge bezahlen, wenn Ihre Ehefrau oder Ihr Ehemann im Sinne der AHV
erwerbstätig ist (siehe «Auf einen Blick») und jährlich mindestens 1 060 Franken (doppelter Mindestbeitrag)
entrichtet.»
Conditions for adult `i` in 2026:
- married (`g.household.married`): modelled;
- explicit `chAhvSpouseMinimumPaid` flag on adult `i`: input flag (overrides computed rule when present);
- other spouse `j != i` is insured (`chAhvInsured`, default true) and aged >= 18 (AHVG Art. 3 Abs. 2 lit. a): modelled;
- other spouse's combined employee+employer AHV/IV/EO contributions on wages (10.6 %, with AHVV Art. 6quater
  Rentnerfreibetrag at age >= 66) plus self-employment AHV/IV/EO contributions are at least CHF 1,060: modelled;
- other spouse is gainfully employed in the AHV sense (permanently fully employed, or passing the
  Vergleichsrechnung `2 * contrib >= nonEmployedAmount (nonEmployedBasis g)`): modelled. -/
def spouseDoubleMinExempt2026 (g : CanonGlobal) (i : Nat) : Bool :=
  match ((adultRaw g i).getObjValAs? Bool "chAhvSpouseMinimumPaid").toOption with
  | some b => b
  | none =>
    g.household.married &&
    (g.household.adults.zipIdx.any fun (s, j) =>
      j != i && s.age >= 18 && adultFlag g j "chAhvInsured" true &&
      (s.wages > 0 || selfActive g j s) &&
      let wageBase := if s.age >= 66 then employerAhvBasis g j s else pos s.wages
      let onWage := divR .halfUp (wageBase * 1060) 10000
      let onSelf :=
        if selfActive g j s && !art19Default g s then
          let sb := ((if s.age >= 66 then pos (s.selfEmployment - 16800) else pos s.selfEmployment) / 100) * 100
          if sb <= 0 then 0
          else if sb < 10100 && s.wages <= 0 then 530
          else divR .down (sb * selfRate2025 sb) 100000
        else 0
      let contrib := onWage + onSelf
      let sNotFull := !selfActive g j s && adultFlag g j "chAhvNotFullyEmployed" (s.wages < 2500)
      let sGainful := !sNotFull || 2 * contrib >= nonEmployedAmount (nonEmployedBasis g)
      sGainful && contrib >= 1060)

def nonEmployedFamily : Family :=
  { name := "2100 AHV/IV/EO non-employed", covers := [.sscEmployee],
    run := fun _ g _ =>
      if (g.year != 2025 && g.year != 2026) || g.entity == .company then [] else
      let noActivity := !(g.household.adults.zipIdx.any fun (a,i) => a.wages > 0 || selfActive g i a)
      ((g.household.adults.zipIdx.filter fun (a,i) =>
        a.age >= 21 && nonEmployedReferenceFullYear g i a && a.wages <= 0 && !selfActive g i a &&
        (noActivity || !g.household.married || adultFlag g i "chAhvNonEmployed") &&
        adultFlag g i "chAhvInsured" true && adultFlag g i "chAhvFullYear" true &&
        !adultFlag g i "chAhvExempt" && !adultFlag g i "chAhvSpouseMinimumPaid").map fun (a,i) =>
        let b := if !g.household.married && g.household.adults.length > 1 then
          pos (((adultRaw g i).getObjValAs? Int "chAhvNetWealth").toOption.getD 0) +
            20 * pos a.pension
          else nonEmployedBasis g
        charge .sscEmployee "AHV/IV/EO Nichterwerbstätige" b id
          (fun x => if adultFlag g i "chAhvMinimumOnly" then 530 else nonEmployedAmount x)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .entity)
          (statute := s!"AHVG3(1bis),(3),10; {g.year} officialAHV/IV contributions: full-year non-employed; wealth plus20-times pension income; minimumCHF530; administration excluded")) ++
      -- 2026: AHVV art. 28bis, AHV/IV leaflet 2.03 (Stand 1 January 2026): a person not permanently fully employed (under
      -- nine months a year or under 50 % of the usual working time) whose contributions on earned income, employer's share
      -- included, are less than half the non-employed contribution pays as a non-employed person, the contributions on the
      -- wage credited; «Der jährlich einzuzahlende Mindestbeitrag beträgt in jedem Fall 530 Franken». Adults with wages and
      -- no self-employment; `chAhvNotFullyEmployed` (default: true when the wage is under CHF 2,500, which no full-time
      -- year of work pays). Married adults are exempt when the other spouse is gainfully employed in the AHV sense and
      -- pays at least CHF 1,060 (double minimum, AHVG Art. 3 Abs. 3 lit. a; Merkblatt 2.03 Ziff. 3).
      (if g.year != 2026 then [] else
      (g.household.adults.zipIdx.filter fun (a,i) =>
        a.age >= 21 && a.wages > 0 && !selfActive g i a && adultFlag g i "chAhvNotFullyEmployed" (a.wages < 2500) &&
        adultFlag g i "chAhvInsured" true && !adultFlag g i "chAhvExempt" && !spouseDoubleMinExempt2026 g i).filterMap fun (a,i) =>
        let b := if g.household.adults.length > 1 then
          pos (((adultRaw g i).getObjValAs? Int "chAhvNetWealth").toOption.getD 0) + 20 * pos a.pension
          else nonEmployedBasis g
        let ne := nonEmployedAmount b
        let onWage := divR .halfUp (a.wages * 1060) 10000
        if 2 * onWage >= ne || ne - onWage <= 0 then none else
        some (flatCharge .sscEmployee "AHV/IV/EO Nichterwerbstätige (nicht dauernd voll erwerbstätig)" (ne - onWage)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .entity) (base := b)
          (statute := "AHVG art. 3(3)(a); AHVV art. 28bis; AHV/IV-Merkblatt 2.03 (Stand 1.1.2026): Vergleichsrechnung, Beiträge auf dem Erwerbseinkommen angerechnet, Mindestbeitrag CHF 530"))) }

def selfFamily2025 : Family :=
  { name := "2300 AHV/IV/EO self-employed", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.year != 2025 || g.entity == .company then [] else
      (g.household.adults.zipIdx.filter fun (a, i) => selfActive g i a && a.age >= 18 && a.age < 64 &&
          !art19Default g a).map fun (a,i) =>
        charge .sscSelf "AHV/IV/EO Selbstständigerwerbende" a.selfEmployment
          (selfBasis2025 g) (fun _ => selfAmount2025 g a.selfEmployment)
          (event := s!"adult {i + 1}") (level := .social) (bearer := .entity)
          (statute := "AHVG8/9; AHVV19/21; IVG3; EOG27;2025 combined scale5.371%..10%, minimumCHF530; WSN2025paras1169-1182") }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }, selfFamily2025, nonEmployedFamily]

def absent : List Absent :=
  []

def notes : List String := ["CH 2200/3000: fedlex 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .household then ["FAK (cantonal), BVG and UVG premiums not modelled", "Non-employed AHV/IV/EO: ordinary insured full-year ages21..63; explicit exemptions and working-spouse payment proof required. Supply chAhvNetWealth or netWealth.net for net assessment wealth; absent wealth defaults to0, so the contribution is a lower bound when wealth is unknown. Pension includes declared ordinary pensions, excluding investment returns; other pension-equivalent receipts and IV exclusions need classified inputs. For an unmarried one-adult age64 input, chAhvNonEmployedFullYearReferenceLiabilityConfirmed attests all twelve liability months; without it the reference profile is explicitly uncomputed. Ages65+, partial years and mixed-employment comparisons remain unrepresented. For unmarried multiple adults, each adult chAhvNetWealth and own pension are assessed separately; missing individual wealth defaults its component to0, so the contribution based on own pension is a lower bound; household wealth is not allocated automatically. Personal contribution income-tax deduction is not added by this family."] else [])
  ++ (if g.entity == .household && g.household.adults.any (fun a => a.age >= 66 && a.wages > 0) then
    ["Employer AHV/IV/EO after reference age: a single-adult ordinary employment input defaults to one insured full-year employer with no effective full-wage election; chAhvEmployerFullWageElection and chAhvFullYear override this profile. Explicit chAhvEmployerFactsComplete/chAhvEmployers details override defaults and cover every distinct ordinary insured employer; wages must sum to adult wages. Each entry supplies activityMonths(1..12), fullCalendarMonths, referenceBeforeYear, ahvInsured, ordinaryWages and effective fullWageElection including continued elections. Incomplete facts retain full wage assessment. Reference transitions within the year, fractional months, special wages and company payroll remain unrepresented by this allowance profile."] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])
  ++ (if g.year == 2025 && g.household.adults.any (·.selfEmployment > 0) then
    ["Self-employed AHV/IV/EO: ordinary full-year insured adults18..63, no investment-interest deduction. Ages64+ need reference-date facts and are not charged by this family. Positive chSelfReportedNetIncome applies only to a single adult, with zero invested equity; otherwise selfEmployment is contribution income before personal contributions. chSelfAncillaryExempt declares ancillary activity with no request for contributions up toCHF2500; chSelfMinimumPaidEmployment declares proof and request under AHVG8(2). Negative business results and explicit chSelfActive zero results owe the ordinary minimum unless a proved exception applies. Partial insurance years, FAK and administrative fees remain unrepresented. Legacy PIT contribution-deduction convention remains separate."] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 2650
#guard c0.amount 200000 == 10600
#guard c1.amount 50000 == 550
#guard c1.amount 200000 == 1630

end ChGlobal.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/avig3_gl_20200926.txt, AVIG Art. 3 (2)-(3): "Bis zum massgebenden ... Höchstbetrag des versicherten Verdienstes der obligatorischen Unfallversicherung beträgt der Beitragssatz 2,2 Prozent. Arbeitgeber und Arbeitnehmer tragen den Beitrag je zur Hälfte" and law/uvv22_gl_20220101.txt, UVV Art. 22 (1): "Der Höchstbetrag des versicherten Verdienstes beläuft sich auf 148 200 Franken im Jahr", quoted): ceiling 148,200, rate 1.1 %: ticks (rate bp x earnings) at 148,199 / 148,200 / 148,201 = 16,301,890 / 16,302,000 / 16,302,000; earnings above 148,200 add nothing, 148,199 counts less
#guard ChGlobal.Social.c1.ticks 148199 == 16301890
#guard ChGlobal.Social.c1.ticks 148200 == 16302000
#guard ChGlobal.Social.c1.ticks 148201 == 16302000
#guard ChGlobal.Social.c1.ticks 148201 == ChGlobal.Social.c1.ticks 148200 && ChGlobal.Social.c1.ticks 296400 == ChGlobal.Social.c1.ticks 148200
#guard decide (ChGlobal.Social.c1.ticks 148199 < ChGlobal.Social.c1.ticks 148200)
-- B4 contribution ceiling statute tests: end
