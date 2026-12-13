import SkGlobal.Y2026.Pit.Params
import TaxKernel.Keys

-- Copied from the vendored 1.x `SkTax/Social.lean` by y2026/tools/pit_copy.py (namespace SkTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Contributions (ZSP 461/2003, ZZP 580/2004), 2025, in cents

**Employee, social** (ZSP §§ 130–136): 1,4 + 4 + 3 + 1 = 9,4 % of the monthly vymeriavací základ (the month's wage,
§ 138 ods. 1), at most 15 730 € a month (§ 138 ods. 10), each insurance's amount rounded down to the cent (§ 129
ods. 2). An annual wage `w` is paid as 11 months of ⌊w/12⌋ and a December of the rest.

**Employee, health** (ZZP § 12 ods. 1 písm. a), § 19): 4 % of the annual base, no ceiling, the ročné zúčtovanie amount
rounded down to the cent.

**SZČO** (steady state: the same income every year, so the base fixed from last year's return equals this year's):
social only above the § 21 ods. 1 income test, monthly base = tax base before contributions / 1,486 / 12 (§ 138 ods. 2)
between 715 € and the 15 730 € shared with any employment (§ 138 ods. 9, 10), 4,4 + 18 + 6 + 4,75 = 33,15 %;
health 14 % of base / 1,486 (ZZP § 13 ods. 2), at least 12 × 715 € unless also an employee (§ 13 ods. 10, 11 písm. a)).

**Health on § 8 income** (ZZP § 10b ods. 1 písm. d), § 12 ods. 1 písm. b), § 13 ods. 7): 14 % of the § 8 tax base
(e.g. a taxable gain on securities). Dividends from profits taxed under ZDP are not "dividendy" of § 10b ods. 1
písm. e) (that letter covers only profit shares "ktoré nie sú predmetom dane").
-/

namespace SkTax26
open TaxKernel

/-- One month's employee social contributions on the month's base `vz` (cents). -/
def eeSocialMonth (vz : Int) : Int :=
  let b := min (pos vz) socMaxMonthly
  pctD b sickEE + pctD b oldEE + pctD b invEE + pctD b unempEE

/-- A year's employee social contributions on annual wages `w` paid evenly (11 × ⌊w/12⌋ + the rest in December). -/
def eeSocialYear (w : Int) : Int := 11 * eeSocialMonth (w / 12) + eeSocialMonth (w - 11 * (w / 12))

/-- The same with the social-insurance ceiling of tax year `y` (`socMaxMonthlyFor`); rates unchanged 2022-2025 (ZSP
§§ 130 a), 131 ods. 1 a), 132 a), 136 a) in the versions of 1. 1. 2022, 2023 and 2024: 1,4 / 4 / 3 / 1 %). -/
def eeSocialMonthY (y : Nat) (vz : Int) : Int :=
  let b := min (pos vz) (socMaxMonthlyFor y)
  pctD b sickEE + pctD b oldEE + pctD b invEE + pctD b unempEE

def eeSocialYearY (y : Nat) (w : Int) : Int := 11 * eeSocialMonthY y (w / 12) + eeSocialMonthY y (w - 11 * (w / 12))

/-- Statutory old-age or early old-age pension already awarded at income-year start, continuing
through ordinary employment. Reads explicit `skStatutoryPensionAtYearStart` ("oldAge"/"earlyOldAge",
or any other string to exclude non-old-age/midyear pension classes); when omitted, canonical
`pension > 0` represents statutory old-age pension at year start consistently with ZDP § 11 ods. 6
and ZZP § 13b.
ZSP§19(3)(b): "starobný dôchodok, predčasný starobný dôchodok"; §128(4)2025/§128(3)2026:
"Poistné na invalidné poistenie neplatí poistenec ... po priznaní starobného dôchodku alebo
predčasného starobného dôchodku". Full official versions/hashes: ownsk/old-age-employee-law.json. -/
def statutoryOldAgeAtYearStart (r : Lean.Json) : Bool :=
  match r.getObjVal? TaxKernel.K.«skStatutoryPensionAtYearStart».name with
  | .ok (.str s) => s == "oldAge" || s == "earlyOldAge"
  | _ =>
    match r.getObjVal? TaxKernel.K.«pension».name with
    | .ok (.num n) => 0 < n.mantissa
    | _ => false

/-- ZSP§19(3)(b),§128(4)2025/§128(3)2026: retain ordinary illness/old-age premiums;
disability and unemployment do not apply to this actual already-awarded pension class.
Same monthly insured base/ceiling and cent rounding; midyear/other pension classes need facts. -/
def eeSocialYearInsuredY (y : Nat) (w : Int) (oldAgeAtStart : Bool) : Int :=
  if (y == 2025 || y == 2026) && oldAgeAtStart then
    let month := fun vz =>
      let b := min (pos vz) (socMaxMonthlyFor y)
      pctD b sickEE + pctD b oldEE
    11 * month (w / 12) + month (w - 11 * (w / 12))
  else eeSocialYearY y w
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem eeSocialYearY_2025 (w : Int) : eeSocialYearY 2025 w = eeSocialYear w := by
  simp [eeSocialYearY, eeSocialYear, eeSocialMonthY, eeSocialMonth, socMaxMonthlyFor_2025]

/-- Flat employee-health amount before §§13a/13b assessment; retained for historical helpers. -/
def eeHealthYear (w : Int) : Int := pctD (pos w) healthEE

/-- ZDP § 5 ods. 8: "Základom dane (čiastkovým základom dane) sú zdaniteľné príjmy zo závislej činnosti znížené o
poistné a príspevky, ktoré je povinný platiť zamestnanec". -/
def zd5Of (w : Int) : Int := pos w - eeSocialYear w - eeHealthYear w

/-- § 5 ods. 8 base for tax year `y` (health 4 % unchanged: ZZP § 12 ods. 1 písm. a), versions 2022-2024). -/
-- Y2026 (builder 2): employee health 5 % in 2026 (ZZP § 12 ods. 1 písm. a), version 1. 1. 2026)
def eeHealthYearY (y : Nat) (w : Int) : Int := if y = 2026 then pctD (pos w) healthEE2026 else eeHealthYear w
def zd5OfY (y : Nat) (w : Int) : Int := pos w - eeSocialYearY y w - eeHealthYearY y w

/-- SZČO monthly social base: (profit before contributions) / 1,486 / 12, rounded down (ZSP § 138 ods. 2, § 138
"Vymeriavací základ sa zaokrúhľuje na najbližší eurocent nadol"), within the minimum and the room left under the
shared maximum by an employment base `eeVz`. -/
def seVzMonthly (profit eeVz : Int) : Int :=
  min (max ((pos profit * 1000) / (seCoef * 12)) seSocialMin2026) (pos (seSocialMax2026 - eeVz))

/-- Actual returns and January insurance status for an ordinary proprietor active throughout
the year. ZSP 461/2003 §139(2): "kalendárny rok, ktorý dva roky predchádza" / "kalendárny
rok predchádzajúci"; §21(1),(2)2025 and §293gma2026 govern insurance and filing extensions.
Profit is the adjusted base before compulsory contributions (§138(2)); all amounts are cents.
Official dated texts/hashes: ownsk/prior-return-social-law[-2025].json. -/
structure SeSocialHistory where
  earlierProfit : Int
  priorProfit : Int
  priorReceipts : Int
  insuredJanuary : Bool
  extendedReturn : Bool := false
  deriving Repr, Inhabited

def seSocialMonth (b : Int) : Int := pctD b sickSE + pctD b oldSE + pctD b invSE + pctD b reserveSE

/-- Steady-income estimate for an ordinary proprietor already active before 2026.
ZSP461/2003 §293gma(1),(2): old income test through June, insurance from July;
zero receipts without actual history do not establish that business activity continues. -/
def seSocialYear (receipts profit eeVz : Int) : Int :=
  -- Existing-business, stable-receipts case; ordinary reassessment on 1 July.
  let full := seSocialMonth (seVzMonthly profit eeVz)
  let first := if seThreshold < receipts then 6 * full else 0
  let later := if receipts > seOrdinaryThreshold2026 then 6 * full
    -- §138(2)(b): "ak nemá vymeriavací základ podľa písmena a)";
    -- §293gma(2): "vzniká 1. júla 2026"; no lower receipts limit for this active profile.
    -- Official 1January2026 text: https://static.slov-lex.sk/static/SK/ZZ/2003/461/20260101.html
    -- Held owners/SK/law/pension_soc461_20260101.html.gz; raw SHA256
    -- 832f78ea2a48a62cc92cc06faec53d0d1c82c7485644e92bdfbd154e40036f8d.
    else if receipts > 0 then
      6 * seSocialMonth (min seMicroBase2026 (pos (seSocialMax2026 - eeVz))) else 0
  first + later

/-- ZSP461/2003 §139(2), §138(2),(3), §293gma(1)-(5), version1January2026.
§293gma(2): "povinné ... poistenie ... vzniká 1. júla 2026" for an existing active
proprietor; §138(2)(b): the special base applies "ak nemá vymeriavací základ podľa písmena a)".
There is no additional lower current-receipts cutoff in this historical assessment.
An extended2025 return keeps the prior assessment throughSeptember; an uninsured January
proprietor uses the special base inJuly-September (§293gma(5)(b)). -/
def seSocialHistoryYear (h : SeSocialHistory) (eeVz : Int) : Int :=
  let first := if h.insuredJanuary then seSocialMonth (seVzMonthly h.earlierProfit eeVz) else 0
  let special := seSocialMonth (min seMicroBase2026 (pos (seSocialMax2026 - eeVz)))
  let later := if seOrdinaryThreshold2026 < h.priorReceipts then
      seSocialMonth (seVzMonthly h.priorProfit eeVz) else special
  if h.extendedReturn then
    6 * first + 3 * (if h.insuredJanuary then first else special) + 3 * later
  else 6 * first + 6 * later

/-- SZČO health contributions for the year (ZZP § 13 ods. 2, 10, 11). `employee`: also an employee all year, so the
minimum base is reduced to nothing (§ 13 ods. 11 písm. a)). -/
def seHealthYear (receipts profit : Int) (employee : Bool) : Int :=
  if receipts ≤ 0 ∧ profit ≤ 0 then 0 else
    let vz := (pos profit * 1000) / seCoef
    pctD (max vz (if employee then 0 else 12 * healthMinMonthly)) healthSE

/-- Health on the § 8 base (ZZP § 13 ods. 7). -/
def otherHealthYear (base8 : Int) : Int := pctD (pos base8) healthSE

/-! Owner health assessment input. Generated into both PIT Social modules by ownsk/apply_health.py.
National Slovakia, ordinary insured adult, supported years2022-2026. Official URLs, dated versions and SHA256:
owners/SK/law/health_sources.json and historical_health_sources.json. The minimum starts in2023.
-/

/-- ZZP 580/2004: 2024/2025 §38ezg(4)(a),(b) "15 % z vymeriavacieho základu";
2026 §38ezk(a),(b) "16 % z vymeriavacieho základu". Ordinary SZČO and taxable §8 income. -/
def healthOtherRateY (y : Nat) : Int :=
  if y = 2026 then 1600 else if y = 2024 ∨ y = 2025 then 1500 else healthSE

/-- §13(2): tax base before compulsory contributions divided by "koeficientu 1,486";
§13(10),(11): existing annual minimum, relieved during concurrent employment. -/
def seHealthBase (receipts profit : Int) (employee : Bool) : Int :=
  if receipts ≤ 0 ∧ profit ≤ 0 then 0 else
    max ((pos profit * 1000) / seCoef) (if employee then 0 else 12 * healthMinMonthly)

/-- ZZP 580/2004 §13(10): "50 % z priemernej mesačnej mzdy".
VšZP annual notices: 2025 "Pre rok 2025 je minimálna výška preddavku: 107,25 eur";
2026 "Pre rok 2026 je minimálna výška preddavku: 121,92 eura" (ordinary insured SZČO).
Divide the published minimum contribution by §38ezg(4)(b)/§38ezk(b)'s 15/16% rate.
Official URLs and dated hashes: ownsk/partial-employment-annual-minima.json. -/
def seHealthMinMonthlyY (y : Nat) : Int :=
  if y = 2025 then 10725 * 10000 / healthOtherRateY y else
  if y = 2026 then 12192 * 10000 / healthOtherRateY y else healthMinMonthly

/-- Calendar months for the supported 2025/2026 monthly assessment. -/
def healthMonthDaysY (y : Nat) : List Int :=
  [31, if y % 4 = 0 then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]

/-- ZZP §11(3): employment is a day-level status; §13(8),(9): minimum for each calendar month;
§13(11)(a): "Minimálny základ podľa odseku 10 sa znižuje o pomernú časť prislúchajúcu
k počtu kalendárnych dní, počas ktorých ... bol poistenec zamestnancom".
The optional twelve monthly day counts describe actual employment in the ordinary full-year SZČO
profile. Without duration facts, the existing full-year employment profile remains the default.
State-insured days, missing-person status and interruptions need their own status facts. -/
def seHealthBaseY (y : Nat) (receipts profit : Int) (employee : Bool)
    (employmentDays : Option (List Int) := none) : Int :=
  if y != 2025 && y != 2026 then seHealthBase receipts profit employee else
  if receipts ≤ 0 ∧ profit ≤ 0 then 0 else
    let monthly := seHealthMinMonthlyY y
    let minimum := match employmentDays with
      | some ds => if ds.length = 12 then
          ((healthMonthDaysY y).zip ds).foldl (fun total p =>
            total + monthly * (p.1 - min p.1 (pos p.2)) / p.1) 0
        else if employee then 0 else 12 * monthly
      | none => if employee then 0 else 12 * monthly
    max ((pos profit * 1000) / seCoef) minimum

def seHealthYearY (y : Nat) (receipts profit : Int) (employee : Bool)
    (employmentDays : Option (List Int) := none) : Int :=
  pctD (seHealthBaseY y receipts profit employee employmentDays) (healthOtherRateY y)

def otherHealthYearY (y : Nat) (base8 : Int) : Int := pctD (pos base8) (healthOtherRateY y)

/-- §12(1)(a): 2025 "zamestnanca 4 %", 2026 "zamestnanca 5 %". -/
def healthEmployeeRateY (y : Nat) : Int := if y = 2026 then 500 else 400

/-- §12(1)(d), versions2022/2023: "zamestnávateľa 10 %". §38ezg(4)(c)2024/2025
and §38ezk(c)2026: "pre zamestnávateľa 11 %". Used only in annual health settlement. -/
def healthEmployerRateY (y : Nat) : Int := if y < 2024 then 1000 else 1100

/-- Actual calendar-year day count; the supported leap year is2024. -/
def healthDaysY (y : Nat) : Int := if y = 2024 then 366 else 365

/-- MPSVR official yearly publication: from 1 July 2024 "273,99 € mesačne ... jednu plnoletú
fyzickú osobu" (149/2024); from 1 July 2025 "284,13 €" (168/2025). §13b uses the amount
"platného k prvému dňu kalendárneho roka": therefore 273.99 for 2025, 284.13 for 2026.
Earlier amounts:227/2022§1(a): "suma podľa § 2 písm. a) zákona je 234,42 eura", effective1July2022,
used at1January2023. 220/2023§1(a): "suma podľa § 2 písm. a) zákona je 268,88 eura",
effective1July2023, used at1January2024. §13b is absent in every held/fetched2022version. -/
def healthLivingMinimumY (y : Nat) : Int :=
  if y = 2026 then 28413 else if y = 2025 then 27399 else if y = 2024 then 26888
  else if y = 2023 then 23442 else 0

/-- §13a(2), versions2022-2026: "Odpočítateľná položka je 4 560 eur v rozhodujúcom období".
`excluded` counts days excluded under §13a(3), including special§11(7)(v) status before1March2022.
§13a(4)-(6): two reductions by "dvojnásobok", use the lower nonnegative amount.
`totalBase` includes the employee, business and other taxable health assessment bases (§13(8)). -/
def healthAllowanceY (y : Nat) (w totalBase excluded : Int) : Int :=
  let days := healthDaysY y
  let cap := (456000 * (days - min days (pos excluded))) / days
  let starting := min (pos w) cap
  pos (min (starting - 2 * pos (totalBase - 456000)) (starting - 2 * pos (w - cap)))

/-- Annual ordinary employee settlement, §§13a,13b and19. Annual wages represent ordinary employment
throughout the year. Excluded-day inputs express the actual statutory eligibility and minimum exemptions;
state-insured status is not inferred from the age of a child. Disability rates and pension status require
separate facts and are outside this ordinary-rate function. Employer base is not reduced (§13(4)).
§38ezg(4)(c)/§38ezk(c),2024-2026: "pre zamestnávateľa 11 %". §13b(3),(4) compares the
minimum with all prescribed employee, employer and other insured-person health contributions.
§19: "Jednotlivé sumy poistného sa zaokrúhľujú na najbližší eurocent nadol". -/
def eeHealthAssessedY (y : Nat) (w otherBase otherDue allowanceExcluded minimumExcluded : Int) : Int :=
  if y < 2022 ∨ 2026 < y then eeHealthYear w else
  if w ≤ 0 then 0 else
    let rate := healthEmployeeRateY y
    let allowance := healthAllowanceY y w (pos w + pos otherBase) allowanceExcluded
    let employee := pctD (pos w - allowance) rate
    let employerRate := healthEmployerRateY y
    let employer := pctD (pos w) employerRate
    let minimumBase := 12 * healthLivingMinimumY y
    let fullMinimum := if y = 2022 then 0 else pctD minimumBase rate + pctD minimumBase employerRate
    let days := healthDaysY y
    let minimum := (fullMinimum * (days - min days (pos minimumExcluded))) / days
    employee + pos (minimum - employee - employer - pos otherDue)

end SkTax26

-- B5 statute tests: begin (cents; expected values by arithmetic from the anchored rates (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (zákon 580/2004 § 12 ods. 1 písm. b): 15 % (2025); § 38ezk písm. a): 16 % "od 1. januára 2026 do 31. decembra 2027" for SZČO and payers on other income, via anchor anchor_SkTax26_healthOtherRateY_2026): base 10 000,00 / 12 345,67 eur
#guard SkTax26.otherHealthYearY 2026 1000000 == 160000
#guard SkTax26.otherHealthYearY 2026 1234567 == 197530
#guard SkTax26.otherHealthYearY 2025 1000000 == 150000
#guard SkTax26.otherHealthYearY 2025 1234567 == 185185
-- B5 statute tests: end

-- B6 statute tests: begin (cents, 2026 annual employee health settlement; expected values by arithmetic from the anchored rates and allowance (SkGlobal/Anchors.lean) and zákon 580/2004; not the model's output)
/- Zákon 580/2004 § 13b: the deductible allowance 12 x 380 = 4 560 eur, reduced by twice the excess of the income over
   4 560; § 38ezk (2026): employee 5 %, employer 11 %. The minimum contribution (16 % of 12 x 284,13) does not bind here.
   pay 5 000: allowance 4 560 - 880 = 3 680, 5 % x 1 320 = 66,00; pay 6 000: allowance 1 680, 5 % x 4 320 = 216,00;
   pay 7 000: allowance 0, 5 % x 7 000 = 350,00. -/
-- provenance: statute (zákon 580/2004 § 13b, § 38ezk, via anchors anchor_SkTax26_healthEmployeeRateY_2026 / anchor_SkTax26_healthAllowanceY_2026 / anchor_SkTax26_healthEmployerRateY_2026)
#guard SkTax26.eeHealthAssessedY 2026 500000 0 0 0 0 == 6600
#guard SkTax26.eeHealthAssessedY 2026 600000 0 0 0 0 == 21600
#guard SkTax26.eeHealthAssessedY 2026 700000 0 0 0 0 == 35000
-- B6 statute tests: end
