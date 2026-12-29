import DeGlobal.Y2026.Pit.Social
import DeTax.CapitalProof
import DeTax.CompensationTariff

-- Copied from the vendored 1.x `DeTax/Assess.lean` by y2026/tools/pit_copy.py (namespace DeTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# The assessment (Veranlagung) of a household, VZ 2025

The order of EStG § 2:

* (1)–(2) **Einkünfte** of each kind: wages less the Arbeitnehmer-Pauschbetrag (§ 19, § 9a Nr. 1a), profit from
  selbständige Arbeit (§ 18, taken as given), the taxable part of a statutory pension less 102 € (§ 22 Nr. 1
  Satz 3 a aa, § 9a Nr. 3), rents (§ 21, taken as net), capital income less the Sparer-Pauschbetrag (§ 20 (9)) —
  the last only if the household asks for the tariff (§ 32d (6)); otherwise it stays outside (§ 2 (5b)) and is
  taxed at 25 % (§ 32d (1)).
* (3) **Gesamtbetrag der Einkünfte** = Summe der Einkünfte − Altersentlastungsbetrag (§ 24a) − Entlastungsbetrag
  für Alleinerziehende (§ 24b).
* (4) **Einkommen** = Gesamtbetrag − Sonderausgaben (Vorsorgeaufwendungen § 10 (1) Nr. 2, 3, 3a with (3), (4);
  donations § 10b (1) within 20 % of the Gesamtbetrag, or the Pauschbetrag of § 10c).
* (5) **zu versteuerndes Einkommen** = Einkommen − Freibeträge für Kinder (§ 32 (6)) where they beat the
  Kindergeld (§ 31 Satz 4).
* (6) **festzusetzende Einkommensteuer** = tariff tax (§ 32a (1) or (5)) + Kindergeld added back (§ 2 (6)
  Satz 3) + tax under § 32d (3)/(4).

Surtaxes: SolZG § 3 (2) and EStG § 51a (2) take the tax *with* the Freibeträge for every child, whatever the
Günstigerprüfung chose. § 32d (6) compares the "Einkommensteuer einschließlich Zuschlagsteuern" of both ways.

Mapping of the canonical household (stated assumptions):
* two married adults are assessed jointly (§ 26b, splitting § 32a (5)); otherwise each adult on their own;
* household-level amounts (interest, dividends, gains, rents, donations, pension contributions) are split equally
  between two adults;
* children under 18, and 18–24 taken to be in education (§ 32 (4) Nr. 2 a), count for Kindergeld and Freibeträge;
  older children do not;
* joint parents have both child allowances. For a lone parent, `childAllowanceSharesPerChild` is the assessed
  number of shares for each eligible child (one, or two under § 32 (6)); a missing share retains the legacy
  full-entitlement assumption. The § 31 add-back follows that share, independently of the cash Kindergeld;
* the Günstigerprüfung runs child by child, the Freibeträge of each further child tested on the income left after
  the earlier ones (R 31 (1) EStR-reading; see FINDINGS);
* wages of at most 6 672 € a year are a Minijob taxed at 2 % by the employer (§ 40a (2)) and stay out of the
  assessment (§ 40 (3)) — the employer's flat tax is not shown;
* the pension is a statutory pension; in 2025/2026 a supplied start year determines the cohort and a documented
  current exempt amount applies after commencement. Otherwise the disclosed cohort approximation is used;
* pension contributions are to a Basisrente (§ 10 (1) Nr. 2 b aa), deductible within § 10 (3) with the statutory
  ones; donations are to bodies of § 10b (1).
-/

namespace DeTax26

/-- EStG § 33b Abs. 1–3 (in force VZ 2021–2026): Behinderten-Pauschbetrag in euros by Grad der Behinderung
("von mindestens: 20 384 Euro, 30 620 Euro, 40 860 Euro, 50 1 140 Euro, 60 1 440 Euro, 70 1 780 Euro,
80 2 120 Euro, 90 2 460 Euro, 100 2 840 Euro"; hilflos/blind/taubblind: 7 400 Euro, not cumulative).
Official sources/hashes: owners/DE/Q21_FIELDS30_LAW_READY.json. -/
def behindertenPauschbetrag33b (gdb : Int) (helplessOrBlind : Bool := false) : Int :=
  if helplessOrBlind then 7400
  else if gdb ≥ 100 then 2840
  else if gdb ≥ 90 then 2460
  else if gdb ≥ 80 then 2120
  else if gdb ≥ 70 then 1780
  else if gdb ≥ 60 then 1440
  else if gdb ≥ 50 then 1140
  else if gdb ≥ 40 then 860
  else if gdb ≥ 30 then 620
  else if gdb ≥ 20 then 384
  else 0

structure Adult where
  age : Int
  wages : Int := 0
  ordinaryTermination : Int := 0 -- EStG §§19,24: taxable compensation separate from contributory wages
  pensionPayrollOnly : Int := 0 -- SvEV §1(1) Nr.9: contributory but not taxable current funding
  selfEmployment : Int := 0
  pension : Int := 0
  /-- part of `pension` paid from a Basisrente contract (EStG § 10 (1) Nr. 2 b aa): taxed as the pension, but not a
  Versorgungsbezug (SGB V § 229 (1)), so outside the contribution base of a compulsorily insured pensioner (§ 237) -/
  basisrentePayout : Int := 0
  occupationalCapital : Int := 0
  pensionStartYear : Int := 0
  pensionAnnualTaxFreeCents : Option Int := none
  /-- EStG § 19 (2): Versorgungsbezüge (a civil-service pension, or a direct occupational pension paid by the former
  employer for reaching an age limit from 63, reduced earning capacity or as survivor's pension), annual EUR -/
  versorgungsbezug : Int := 0
  /-- the year the Versorgungsbezug began (Jahr des Versorgungsbeginns); 0: the tax year -/
  versorgungsbeginn : Int := 0
  minijobPensionInsured : Bool := false -- SGB VI §6(1b): confirmed insured
  minijobIndividuallyTaxed : Bool := false
  minijobFlatTax : Bool := false
  agriculturalPensionInsured : Bool := false -- confirmed farmer coverage and no exemption
  agriculturalPensionFullYear : Bool := false -- twelve insured months
  agriculturalPensionNoSubsidy : Bool := false -- confirmed no contribution subsidy
  voluntaryGkvNoSickPay : Bool := false -- confirmed voluntary coverage without sick pay
  voluntaryGkvAssessedIncomeComplete : Bool := false -- all relevant receipts supplied
  voluntaryGkvPriorCapitalEqualsCurrent : Bool := false -- prior verified capital equals supplied amount
  voluntaryGkvVerifiedCapitalNet : Option Int := none
  voluntaryGkvCapitalProofFullYear : Bool := false
  voluntaryGkvHealthBp : Int := 0 -- confirmed full health rate including fund supplement
  voluntaryGkvFundSupplementKnown : Bool := false
  voluntaryGkvFundSupplementBp : Int := 0 -- confirmed fund supplement
  voluntaryGkvMainSelfEmployment : Bool := false -- insurer confirmed main occupation
  principalSelfEmployment : Option Bool := none -- SGB V §5(5): explicit false differs from absent
  voluntaryGkvEvenMonthlyIncome : Bool := false -- confirmed full-year monthly amounts
  voluntaryGkvSingleMinijob : Bool := false -- confirmed single regular minijob
  voluntaryGkvPensionHealthBp : Int := 0 -- confirmed general rate and fund supplement
  voluntaryGkvPensionSubsidyKnown : Bool := false
  voluntaryGkvPensionSubsidyCents : Int := 0 -- confirmed annual tax-free subsidy
  voluntaryGkvCapitalExpenses : Int := 0 -- documented capital expenses above statutory amount
  progressionIncome : Int := 0 -- EStG §32b, outside taxable income
  tariffInterest : Int := 0 -- net capital income governed by EStG §32d(2)(1), euros
  disabilityDegree : Int := 0 -- EStG §33b(2),(3), Grad der Behinderung
  helplessOrBlind : Bool := false -- EStG §33b(3)S3, hilflos/blind/taubblind
  /-- (30 Nov 2026): the deductible Vorsorgeaufwendungen (EStG § 10 (1) Nr. 2, 3, 3a after (3), (4)) this adult
  states as paid (adult key `vorsorgeaufwendungen`, euros; 0 = none paid), cents. § 10 (1) deducts the contributions
  actually paid ("Beiträge ... geleistet"): a privately insured person or a civil servant pays other amounts than the
  statutory employee contributions the model otherwise assumes. `none` = not stated (the model's own computation). -/
  vorsorgeStatedC : Option Int := none
  /-- EStG § 3 Nr. 21 (Aktivrente): the tax-free part of `wages`, euros. The wages themselves stay the wages of the job:
  they decide whether it is a Minijob and what contributions are paid. -/
  taxExemptWages : Int := 0
  /-- the contributions on the taxable part of the wages, when part of them is tax-free (set by `units`): § 10 (2) Satz 1
  Nr. 1 allows Vorsorgeaufwendungen only where they "nicht in unmittelbarem wirtschaftlichen Zusammenhang mit
  steuerfreien Einnahmen stehen" -/
  taxableSv : Option Sv := none
  /-- further Sonderausgaben of § 10 (1) in excess of the Pauschbetrag of § 10c (Schulgeld, Nr. 9), euros -/
  otherSonderausgaben : Int := 0
  deriving Repr

structure Household where
  id : String := ""
  year : Int := 2025
  adults : List Adult
  married : Bool := false
  children : List Int := []
  interest : Int := 0
  dividends : Int := 0
  capitalGains : Int := 0
  rentalIncome : Int := 0
  charitable : Int := 0
  pensionContributions : Int := 0
  childAllowanceSharesPerChild : Int := 0
  childDisabilityPauschC : Int := 0 -- EStG §33b(5) transferable child Pauschbetrag (cents)
  deriving Repr

/-- SGB V §240; GKV Selbstzahler §§3(1b),5(2): confirmed full-year
voluntary cover, with a confirmed total health rate and complete receipts.
Business, rent and capital may be combined; capital alone needs verified history. -/
def voluntaryGkvOther (h : Household) (a : Adult) : Option Int :=
  let capital := h.interest + h.dividends + h.capitalGains
  -- GKV Selbstzahler §§3,5; BSG B 12 KR 20/01 R and B 12 P 2/06 R: only care includes the regular Minijob pay.
  -- SGB V §240; Selbstzahler §§3,5,7(3): include assessed business income and net rent; the single regular minijob enters only care.
  -- Selbstzahler §5(2) S.3: assess current capital receipts alongside the member’s business income.
  let businessWage := a.selfEmployment > 0
  -- SGB V §240; Selbstzahler §§3(1b),(3),5(2): only the expenses of earning rent reduce assessed rent.
  let separateRent := h.rentalIncome > 0 && capital == 0 && a.voluntaryGkvVerifiedCapitalNet.isNone &&
    a.principalSelfEmployment == some false && a.voluntaryGkvPensionSubsidyCents == 0
  let currentNet := max 0 (capital - max 51 a.voluntaryGkvCapitalExpenses)
  let assessed := if businessWage || h.rentalIncome > 0 then some currentNet else
    GermanCapitalProof.assessed currentNet (capital > 0) a.voluntaryGkvPriorCapitalEqualsCurrent
      a.voluntaryGkvCapitalProofFullYear a.voluntaryGkvVerifiedCapitalNet
  -- Selbstzahler §5(2) Satz 3: assessed rent also coexists with a regular minijob in 2025.
  let wageCase := h.year == 2026 || (h.year == 2025 && (businessWage || h.rentalIncome > 0 ||
    ((capital > 0 || a.voluntaryGkvVerifiedCapitalNet.isSome) && h.rentalIncome == 0 && assessed.isSome)))
  if (h.year == 2025 || h.year == 2026) && h.adults.length == 1 &&
      a.voluntaryGkvNoSickPay && a.voluntaryGkvAssessedIncomeComplete &&
      a.voluntaryGkvEvenMonthlyIncome && a.voluntaryGkvFundSupplementKnown &&
      0 ≤ a.voluntaryGkvFundSupplementBp && a.voluntaryGkvFundSupplementBp < a.voluntaryGkvHealthBp &&
      a.voluntaryGkvHealthBp ≤ 10000 &&
      (a.wages == 0 || (wageCase && a.voluntaryGkvSingleMinijob &&
        a.wages > 0 && a.wages ≤ 12 * (ypFor h.year).minijobMonat)) &&
      a.pension == 0 && (a.selfEmployment ≥ 0 || separateRent) &&
      a.progressionIncome == 0 && a.tariffInterest == 0 &&
      h.rentalIncome ≥ 0 && h.interest ≥ 0 && h.dividends ≥ 0 && h.capitalGains ≥ 0 then
    assessed.map (h.rentalIncome + ·)
  else none

/-- GKV Selbstzahler §7(3), §8: confirmed main business and pension,
full-year even income, known rates and subsidy; no minimum allocation. -/
def voluntaryGkvPensionCase (h : Household) (a : Adult) : Bool :=
  let P := ypFor h.year
  -- §7(3): apply the ceiling to main business first, then the statutory pension.
  let businessC := min (ct (max 0 a.selfEmployment)) (ct P.bbgKV)
  let pensionC := min (ct (max 0 a.pension)) (max 0 (ct P.bbgKV - businessC))
  let extra := a.voluntaryGkvFundSupplementBp
  let healthTotal := 12 * (rndHalf ((a.voluntaryGkvHealthBp - extra) * businessC) 120000 +
    rndHalf ((a.voluntaryGkvPensionHealthBp - extra) * pensionC) 120000 +
    rndHalf (extra * (businessC + pensionC)) 120000)
  (h.year == 2025 || h.year == 2026) && h.adults.length == 1 &&
    a.voluntaryGkvNoSickPay && a.voluntaryGkvAssessedIncomeComplete &&
    a.voluntaryGkvMainSelfEmployment && a.voluntaryGkvEvenMonthlyIncome &&
    a.voluntaryGkvFundSupplementKnown && a.voluntaryGkvPensionSubsidyKnown && a.wages == 0 &&
    a.selfEmployment > 0 && a.pension > 0 &&
    ct (a.selfEmployment + a.pension) ≥ P.mindestBemessungJahrC &&
    0 ≤ a.voluntaryGkvFundSupplementBp && a.voluntaryGkvFundSupplementBp < a.voluntaryGkvHealthBp &&
    a.voluntaryGkvHealthBp < a.voluntaryGkvPensionHealthBp && a.voluntaryGkvPensionHealthBp ≤ 10000 &&
    0 ≤ a.voluntaryGkvPensionSubsidyCents &&
    a.voluntaryGkvPensionSubsidyCents ≤ healthTotal &&
    a.progressionIncome == 0 && a.tariffInterest == 0 && h.rentalIncome == 0 &&
    h.interest == 0 && h.dividends == 0 && h.capitalGains == 0

/-- ALG §§1,68,114; EStG §10(1) Nr.2(a): confirmed unsubsidized
full-year insured farmer, 2026 only; one adult without wages or pension. -/
def agriculturalPensionCase (h : Household) (a : Adult) : Bool :=
  h.year == 2026 && h.adults.length == 1 && a.agriculturalPensionInsured &&
    a.agriculturalPensionFullYear && a.agriculturalPensionNoSubsidy &&
    a.wages == 0 && a.pension == 0 && !a.voluntaryGkvNoSickPay

structure Opts where
  /-- Kirchensteuer rate in basis points (800 Bavaria/Baden-Württemberg, 900 elsewhere); 0: not a member. -/
  kistBp : Int := 0
  /-- Assess a married couple jointly (default) or individually (§ 26a, for comparison). -/
  joint : Bool := true
  /-- § 31 Günstigerprüfung child by child (default) or for all children together (GETTSIM's reading). -/
  perChild : Bool := true
  /-- Apply the § 32d (6) Günstigerprüfung for capital income (default; GETTSIM does not). -/
  opt32d6 : Bool := true
  /-- GETTSIM 1.3 readings everywhere they differ from the statute (tariff, Vorsorge, § 24a, contributions), to
  reproduce that referee and so attribute every difference; never used for results. -/
  g : Bool := false
  /-- The GETTSIM readings one at a time (for counting their effects): tariff, Vorsorge, § 24a, contributions. -/
  gTariff : Bool := false
  gVors : Bool := false
  gAlte : Bool := false
  gSv : Bool := false
  soleCompensationNetC : Int := 0
  deriving Repr

/-- Children who count (§ 32 (3), (4) Satz 1 Nr. 2 a): under 25. -/
def eligibleKids (h : Household) : Int := (h.children.filter (· < 25)).length

/-- One assessment unit: one person, or a jointly assessed couple. Amounts in euros unless `C`. -/
structure VUnit where
  members : List (Adult × Sv)
  joint : Bool
  /-- Capital income, rents, donations, Basisrente contributions of the unit, in cents. -/
  capital : Int
  rental : Int
  charitable : Int
  basisrente : Int
  kids : Int
  /-- Freibeträge of § 32 (6) per child for this unit (9 600 € or 4 800 €). -/
  fbPerChild : Int
  /-- Kindergeld per child set against them in the Günstigerprüfung (3 060 € or 1 530 €). -/
  kgPerChild : Int
  alleinerziehend : Bool
  /-- Veranlagungszeitraum (round 2). -/
  yr : Int := 2025
  /-- Kindergeld of each child of the unit, oldest first (euros a year; round 4, ranks differ in 2022). -/
  kgList : List Int := []
  kindergeldCashOnlyC : Int := 0
  childBehinderungC : Int := 0
  deriving Repr

/-- Cohort anchor for the2026 dated key; earlier copied lines retain their previous convention.
Generated by ownde/generate_cohort.py from owners/DE/COHORT_INPUT.json.
EStG22 Nr.1 S.3 a aa: "nach dem Jahr des Rentenbeginns"; official table2026 "84,0".
The age-65 convention is the fallback when no valid start year is supplied. -/
def cohortYear (yr : Int) : Int := yr

def rentenbeginn (age : Int) (yr : Int := 2025) : Int :=
  let year := cohortYear yr
  min year (year - age + 65)

/-- EStG §22 Nr.1 Satz 3 a aa, Sätze 3–7: use the recipient's cohort and established exempt amount. -/
def pensionStartFor (a : Adult) (yr : Int) : Option Int :=
  if (yr == 2025 || yr == 2026) && a.pensionStartYear > 0 && a.pensionStartYear ≤ yr then
    some a.pensionStartYear else none

def establishedPensionFreeC (a : Adult) (yr : Int) : Option Int := do
  let start ← pensionStartFor a yr
  let amount ← a.pensionAnnualTaxFreeCents
  if start < yr && amount ≥ 0 && amount ≤ ct a.pension then some amount else none

def taxablePensionC (a : Adult) (yr : Int) : Int :=
  match establishedPensionFreeC a yr with
  | some amount => ct a.pension - amount
  | none =>
    let start := (pensionStartFor a yr).getD (rentenbeginn a.age yr)
    ct a.pension * (ypFor yr).besteuerungsanteil start / 1000

/-- EStG § 19 (2) Satz 3 table (gesetze-im-internet.de, read 3 Dec 2026): by the year the Versorgungsbezug began, the
Versorgungsfreibetrag in ‰ of the Bezüge, its Höchstbetrag and the Zuschlag (EUR): to 2005 40,0 % / 3 000 / 900, then
-1,6 points / -120 / -36 a year to 2020 (16,0 % / 1 200 / 360), 2021 15,2 % / 1 140 / 342, 2022 14,4 % / 1 080 / 324,
from 2023 -0,4 points / -30 / -9 a year (2026: 12,8 % / 960 / 288), 0 from 2058. -/
def vfbRow (start : Int) : Int × Int × Int :=
  if start ≤ 2005 then (400, 3000, 900)
  else if start ≤ 2020 then (400 - 16 * (start - 2005), 3000 - 120 * (start - 2005), 900 - 36 * (start - 2005))
  else if start == 2021 then (152, 1140, 342)
  else if start == 2022 then (144, 1080, 324)
  else if start ≥ 2058 then (0, 0, 0)
  else (140 - 4 * (start - 2023), 1050 - 30 * (start - 2023), 315 - 9 * (start - 2023))

/-- EStG § 19 (1) Nr. 2, (2): Versorgungsbezüge are wages less the Versorgungsfreibetrag and its Zuschlag (the Zuschlag at
most the Bezüge left after the Freibetrag), and less the Werbungskosten-Pauschbetrag of § 9a Satz 1 Nr. 1 b (102 EUR);
they are not a pension of § 22 Nr. 1. EUR. -/
def versorgungE19 (a : Adult) (yr : Int) : Int :=
  let vb := a.versorgungsbezug
  if vb ≤ 0 then 0 else
  let start := if a.versorgungsbeginn > 0 && a.versorgungsbeginn ≤ yr then a.versorgungsbeginn else yr
  let (pct, cap, zus) := vfbRow start
  let vfb := min cap (vb * pct / 1000)
  pos (pos (vb - vfb - zus) - 102)

/-- Einkünfte of one member, in cents: (wages § 19, self-employment § 18, pension § 22, wage counted for § 24a). -/
def memberEinkuenfte (a : Adult) (s : Sv) (yr : Int := 2025) : Int × Int × Int × Int :=
  let P := ypFor yr
  -- EStG §§19(1),40(3) Satz 3,40a(2),(5): only flat-taxed wages are excluded.
  let individual := (yr == 2025 || yr == 2026) && a.minijobIndividuallyTaxed && !a.minijobFlatTax
  let w := (if s.minijob && !individual then 0 else a.wages - min (pos a.taxExemptWages) (pos a.wages)) + pos a.ordinaryTermination -- EStG §§19,24,9a
  -- 2022: the Energiepreispauschale (EStG § 119 (1)) is part of an employee's Einnahmen
  let we := if w > 0 then w + P.epp else w
  let e19 := we - min P.arbeitnehmerPausch we + versorgungE19 a yr
  let rentC := taxablePensionC a yr
  let e22C := rentC - min (ct P.wkPausch22) rentC
  (ct e19, ct a.selfEmployment, e22C, ct w)

/-- **§ 24a**: for a member who "vor dem Beginn des Kalenderjahres ... das 64. Lebensjahr vollendet hatte" (aged 65
or more at the end of 2025), the percentage and cap of the year after the 64th birthday (`2090 − age`), applied to
the wage and the positive sum of the other Einkünfte except the pension; rounded up to the euro (as the PAP's
MRE4ALTE does). Result in cents.

`g` (GETTSIM 1.3, comparison only): the row of the year of the 64th birthday (`2089 − age`), nothing for rows before
2005, gross capital income in the base whatever its taxation (`capGrossC`), no rounding. -/
/- EStG24a: "Das auf die Vollendung des64. Lebensjahres folgende Kalenderjahr";
official2026 row "12,8" / "608",2025 row "13,2" / "627". Same income exclusions. -/
def altersentlastungC (age wageC otherC : Int) (g : Bool := false) (capGrossC : Int := 0)
    (yr : Int := 2025) : Int :=
  let year := cohortYear yr
  if age < 65 then 0
  else if g then
    if year + 64 - age < 2005 then 0 else
    let (rate, cap) := P.altersentlastung (year + 64 - age)
    min ((wageC + pos (otherC + capGrossC)) * rate / 1000) (ct cap)
  else
    let (rate, cap) := P.altersentlastung (year + 65 - age)
    ct (min (cdiv ((wageC + pos otherC) * rate) 100000) cap)

/-- **GETTSIM 1.3's tariff for 2025** (comparison only). GETTSIM does not use the statute's coefficients: it takes
the marginal rates at the thresholds (14 %, 23,97 %, 42 %, 45 %), derives each quadratic term as "(rate_fiv −
rate_iv) / (2 × (upper_thres − low_thres))" (0,0997 / 10 694 and 0,1803 / 102 074 instead of 932,30·10⁻⁸ and
176,64·10⁻⁸), makes the pieces continuous, evaluates them at the unrounded income `x = xC / (100·n)` (`n` = 2 for
splitting) and rounds once, `⌊n·f(x)⌋`. Exact rational arithmetic here; GETTSIM itself uses floating point. -/
def gettsimTariff (n xC : Int) : Int :=
  let q := 100 * n
  -- c2 = f(17 443) = 0,14·5 347 + 0,0997/10 694 · 5 347², as c2N / 106 940 000
  let c2N : Int := 14 * 1069400 * 5347 + 997 * 5347 * 5347
  -- c3 = f(68 480) = c2 + 0,2397·51 037 + 0,1803/102 074 · 51 037², as c3N / (106 940 000 · 1 020 740 000)
  let c3N : Int := c2N * 1020740000 + 2397 * 51037 * 102074 * 106940000 + 1803 * 51037 * 51037 * 106940000
  let D3 : Int := 106940000 * 1020740000
  -- c4 = c3 + 0,42·209 345
  let c4N : Int := c3N + 42 * 209345 * (D3 / 100)
  if xC < 12096 * q then 0
  else if xC < 17443 * q then
    let dN := xC - 12096 * q
    (n * (14 * 1069400 * dN * q + 997 * dN * dN)) / (106940000 * q * q)
  else if xC < 68480 * q then
    let eN := xC - 17443 * q
    (n * (c2N * 1020740000 * q * q + 2397 * eN * 102074 * 106940000 * q + 1803 * eN * eN * 106940000))
      / (D3 * q * q)
  else if xC < 277825 * q then
    (n * (c3N * q + 42 * (xC - 68480 * q) * (D3 / 100))) / (D3 * q)
  else
    (n * (c4N * q + 45 * (xC - 277825 * q) * (D3 / 100))) / (D3 * q)

/-- Per-member intermediate amounts in cents (EStG §§ 2 (3), 19, 22, 24a, 33b). -/
structure MemberResult where
  wk19 : Int := 0
  e19 : Int := 0
  steuerpflichtigeRente22 : Int := 0
  e22 : Int := 0
  summe : Int := 0
  alte : Int := 0
  gdE : Int := 0
  behinderung33b : Int := 0
  deriving Repr

/-- The result of assessing one unit one way (capital income at 25 % or in the tariff). Cents unless noted. -/
structure UnitResult where
  capInTariff : Bool
  summeEinkuenfte : Int
  altersentlastung : Int
  entlastungAE : Int
  gesamtbetrag : Int
  vorsorge : Int
  sonderausgabenOther : Int
  einkommen : Int
  /-- Number of children for whom the Freibeträge beat the Kindergeld. -/
  kidsFB : Int
  /-- zu versteuerndes Einkommen, whole euros. -/
  zve : Int
  /-- Tariff tax, whole euros. -/
  tarif : Int
  kindergeldAddBack : Int
  abgeltung : Int
  /-- SolZG § 3 (2) base (tariff part), whole euros. -/
  soliBase : Int
  soli : Int
  kist : Int
  /-- Kindergeld this unit keeps after the Günstigerprüfung (cents, a year). -/
  kindergeldKept : Int
  behinderung33b : Int := 0
  memberResults : List MemberResult := []
  deriving Repr

/-- festzusetzende ESt (with the Kindergeld added back) plus surtaxes: what § 32d (6) compares. -/
def UnitResult.burden (r : UnitResult) : Int :=
  ct r.tarif + r.kindergeldAddBack + r.abgeltung + r.soli + r.kist

/-- The contributions on the taxable part `r` of wages `w` (euros), of which the rest is tax-free. Above the upper limit
of the Übergangsbereich the ordinary rates apply to `r` itself, within the ceilings (`full`: the contributions on `r`).
Up to it the rates that apply are those of the job, so the wage part of its contributions is taken in the proportion
`r / w`: `r` is not a job of its own, and so no Minijob. -/
def taxablePart (upper w r : Int) (actual full : Sv) : Sv :=
  if r > upper || w ≤ 0 then full else
  let part (x : Int) : Int := rndHalf (x * pos r) w
  { actual with
    rv := actual.onAgriculturalPension + part (actual.rv - actual.onAgriculturalPension)
    rvEmployer := part actual.rvEmployer
    av := part actual.av
    kv := actual.kv - actual.kvWage + part actual.kvWage
    kvBasis := actual.kvBasis - actual.kvBasisWage + part actual.kvBasisWage
    pv := actual.pv - actual.pvWage + part actual.pvWage }

/-- **§ 10 (1) Nr. 2, 3, 3a; (3); (4)**: the deductible Vorsorgeaufwendungen of a unit, in cents. -/
def vorsorgeC (u : VUnit) : Int :=
  let u := { u with members := u.members.map fun (a, s) => (a, a.taxableSv.getD s) }
  let P := ypFor u.yr
  let n : Int := u.members.length
  let rvAll := (u.members.map fun (_, s) => s.rv + s.rvEmployer).foldl (· + ·) 0
  let rvEmployer := (u.members.map fun (_, s) => s.rvEmployer).foldl (· + ·) 0
  -- (3): "bis zu dem Höchstbeitrag zur knappschaftlichen Rentenversicherung"; doubled for spouses; "vermindert um
  -- den nach § 3 Nummer 62 steuerfreien Arbeitgeberanteil"
  -- (3) Satz 4-6: 94 % of the capped amount in 2022 (100 % from 2023), less the employer's share
  let nr2 := (P.altQuoteBp * min (rvAll + u.basisrente) (ct (n * P.hb10_3))) / 10000 - rvEmployer
  let nr3 := (u.members.map fun (_, s) => s.kvBasis + s.pv).foldl (· + ·) 0
  let nr3a := (u.members.map fun (_, s) => s.av + (s.kv - s.kvBasis - s.kvTaxFreeSubsidy)).foldl (· + ·) 0
  let hb4 := ct ((u.members.map fun (_, s) => s.hb4).foldl (· + ·) 0)
  -- (4) Satz 4: if Nr. 3 alone exceeds the cap, it is deducted in full and Nr. 3a not at all
  let nr34 := max nr3 (min (nr3 + nr3a) hb4)
  pos nr2 + nr34

/-- GETTSIM 1.3's Vorsorgeaufwendungen (comparison only): RV of the employee plus private contributions up to the
cap, *without* the employer's share (§ 10 (3) Satz 1, 5 counts it against the cap); 4 % off every KV contribution
(also pensioners' and the self-employed's, who have no Krankengeld); 1 900 € a person; rounded up to the euro. -/
def vorsorgeGettsimC (u : VUnit) : Int :=
  let P := ypFor u.yr
  let n : Int := u.members.length
  let sum (f : Sv → Int) : Int := (u.members.map fun (_, s) => f s).foldl (· + ·) 0
  let alters := min (sum (·.rv) + u.basisrente) (ct (n * P.hb10_3))
  -- in 1/100 cent: PV + 96 % of KV
  let basis := 100 * sum (·.pv) + 96 * sum (·.kv)
  let sonst := 100 * min (sum (·.av) + sum (·.pv) + sum (·.kv)) (ct (n * P.hb10_4Employee))
  ct (cdiv (100 * alters + max basis sonst) 10000)

/-- Assess one unit with capital income at 25 % (`capInTariff = false`) or in the tariff (`true`). -/
def assessUnit (o : Opts) (u : VUnit) (capInTariff : Bool) : UnitResult :=
  let P := ypFor u.yr
  let n : Int := u.members.length
  let ordinaryTarif (x : Int) : Int := if u.joint then P.tarif.estSplit x else P.tarif.est x
  let progression := (u.members.map (fun (a, _) => a.progressionIncome)).foldl (· + ·) 0
  -- EStG §32b(2): the special rate uses this assessment's own base; §31 then compares the resulting taxes.
  let tarif (x : Int) : Int :=
    if progression == 0 then ordinaryTarif x else
    let combined := x + progression
    if x ≤ 0 || combined ≤ 0 then 0 else x * ordinaryTarif combined / combined
  -- the tariff on an amount in cents: § 32a (1) Satz 1 rounds it down to the euro first (GETTSIM does not)
  let tarifC (xC : Int) : Int := if o.g || o.gTariff then gettsimTariff (if u.joint then 2 else 1) xC else
    GermanCompensation.tax (fun amount => tarif (euroDown amount)) o.soleCompensationNetC xC
  -- capital income after the Sparer-Pauschbetrag (§ 20 (9): 1 000 €, 2 000 € jointly)
  let sparer := if u.joint then 2 * P.sparerPausch else P.sparerPausch
  let capNet := pos (u.capital - min (ct sparer) u.capital)
  let capShareC := if capInTariff then capNet / n else 0
  let rentShareC := u.rental / n
  -- § 24b (2): 4 260 €, plus 240 € for each further child
  let eab := if u.alleinerziehend ∧ u.kids > 0 then ct (P.entlastungAE + P.entlastungAEWeiteres * (u.kids - 1))
    else 0
  let per : List MemberResult := u.members.map fun (a, s) =>
    let (e19, e18, e22, wageC) := memberEinkuenfte a s u.yr
    let weC := if wageC > 0 then wageC + ct P.epp else wageC
    let wk19C := min (ct P.arbeitnehmerPausch) weC
    let rentGrossC := taxablePensionC a u.yr
    let ordinaryCapital := ct a.tariffInterest
    -- EStG §22 Nr.5 Satz 1, §9a Satz 1 Nr.3: one allowance on the recipient's taxable receipts.
    let payout := if u.yr == 2025 || u.yr == 2026 then
      pos (ct a.occupationalCapital - pos (ct P.wkPausch22 - rentGrossC)) else 0
    let sum := e19 + e18 + e22 + payout + rentShareC + capShareC + ordinaryCapital
    let alte := altersentlastungC a.age wageC (e18 + payout + rentShareC + capShareC + ordinaryCapital) (o.g || o.gAlte) (u.capital / n) u.yr
    let behC := ct (behindertenPauschbetrag33b a.disabilityDegree a.helplessOrBlind)
    let mGdE := sum - alte - (if n = 1 then eab else 0)
    { wk19 := wk19C, e19, steuerpflichtigeRente22 := rentGrossC, e22, summe := sum, alte, gdE := mGdE, behinderung33b := behC }
  let summe := (per.map (·.summe)).foldl (· + ·) 0
  let alte := (per.map (·.alte)).foldl (· + ·) 0
  let gdE := summe - alte - eab
  let behTotalC := (per.map (·.behinderung33b)).foldl (· + ·) 0 + u.childBehinderungC
  let statedV := u.members.map fun (a, _) => a.vorsorgeStatedC
  let vors := if !statedV.isEmpty && statedV.all Option.isSome then (statedV.map (·.getD 0)).foldl (· + ·) 0
    else if o.g || o.gVors then vorsorgeGettsimC u else vorsorgeC u
  -- § 10b (1): within 20 % of the Gesamtbetrag; § 10c: at least 36 € a person (72 € jointly)
  let spenden := min u.charitable (pos (gdE * P.spendenQuoteBp / 10000))
  -- § 2 (4), § 10 (1) Nr. 9: deducted from the Gesamtbetrag der Einkünfte, so wages and contributions are untouched
  let saFurther := ct ((u.members.map (fun (a, _) => pos a.otherSonderausgaben)).foldl (· + ·) 0)
  let saOther := max (ct (P.sonderausgabenPausch * n)) spenden + saFurther
  let eink := gdE - vors - saOther - behTotalC
  -- § 31 Satz 4: child by child, the Freibeträge are deducted when they save more tax than the Kindergeld
  let fbC := ct u.fbPerChild
  let kgC := ct u.kgPerChild
  let kgAt (k : Nat) : Int := ct (u.kgList.getD k u.kgPerChild)
  let kgSum (lo hi : Nat) : Int := ((List.range hi).filter (· ≥ lo)).foldl (fun s i => s + kgAt i) 0
  let rec choose (k : Nat) (fuel : Nat) : Int :=
    match fuel with
    | 0 => k
    | f + 1 =>
      if (k : Int) ≥ u.kids then k
      else
        let saving := tarifC (eink - (k : Int) * fbC) - tarifC (eink - ((k : Int) + 1) * fbC)
        if ct saving > kgAt k then choose (k + 1) f else k
  -- the other reading: one comparison for all the children together (all Freibeträge or none)
  let allTogether : Int :=
    if ct (tarifC eink - tarifC (eink - u.kids * fbC)) > kgSum 0 u.kids.toNat then u.kids else 0
  let kFB : Int := if o.perChild then choose 0 (u.kids.toNat + 1) else allTogether
  let zve := if o.g || o.gTariff then pos (euroDown (eink - kFB * fbC)) else euroDown (eink - kFB * fbC)
  let t := tarifC (eink - kFB * fbC)
  -- surtax base: Freibeträge for every child (SolZG § 3 (2); EStG § 51a (2))
  let soliBase := tarifC (eink - u.kids * fbC)
  -- § 32d (1): 25 %, or (e − 4q)/(4 + k) under church tax
  let abg := if capInTariff then 0 else (capNet * 10000) / (40000 + o.kistBp)
  let fg := ct (P.soliFreigrenze u.joint)
  let aC := ct soliBase
  let soliTarifMille := if aC > fg then min (P.soliRate * aC) (P.soliMilderung * (aC - fg)) else 0
  let soli := (soliTarifMille + P.soliRate * abg) / 1000
  let kist := (o.kistBp * (aC + abg)) / 10000
  { capInTariff, summeEinkuenfte := summe, altersentlastung := alte, entlastungAE := eab, gesamtbetrag := gdE,
    vorsorge := vors, sonderausgabenOther := saOther, einkommen := eink, kidsFB := kFB, zve, tarif := t,
    kindergeldAddBack := kgSum 0 kFB.toNat, abgeltung := abg, soliBase, soli, kist,
    kindergeldKept := u.kindergeldCashOnlyC + kgSum kFB.toNat u.kids.toNat, behinderung33b := behTotalC, memberResults := per }

/-- **§ 32d (6)**: the tariff for capital income "wenn dies zu einer niedrigeren Einkommensteuer einschließlich
Zuschlagsteuern führt". -/
def bestUnit (o : Opts) (u : VUnit) : UnitResult :=
  let a := assessUnit o u false
  if u.capital ≤ 0 ∨ !o.opt32d6 then a else
  let b := assessUnit o u true
  if b.burden < a.burden then b else a

/-- The units of a household and each adult's contributions. -/
def units (o : Opts) (h : Household) : List VUnit :=
  let P := ypFor h.year
  let kids := eligibleKids h
  let childless := h.children.isEmpty
  let under25 : Int := (h.children.filter (· < 25)).length
  let kgL : List Int := (List.range kids.toNat).map fun i => 12 * P.kgRank (i + 1) + P.kinderbonus
  let svs := h.adults.map fun member =>
    let a := if h.year == 2025 || h.year == 2026 then
      { member with wages := member.wages + member.pensionPayrollOnly } else member
    let other := voluntaryGkvOther h a
    let businessPay := if other.isSome && !(o.g || o.gSv) then max 0 a.selfEmployment else a.selfEmployment
    -- SGB V § 237 S. 1, § 229 (1): a Basisrente payout is not in the KVdR contribution base
    let s := svPerson a.age a.wages businessPay (a.pension - min (pos a.basisrentePayout) (pos a.pension)) childless under25 (o.g || o.gSv)
      h.year a.minijobPensionInsured other a.voluntaryGkvHealthBp a.voluntaryGkvFundSupplementBp a.principalSelfEmployment
    let s := if voluntaryGkvPensionCase h a && !(o.g || o.gSv) then
      -- GKV Selbstzahler §9: monthly base-rate rounding; fund supplement on combined base.
      let extra := a.voluntaryGkvFundSupplementBp
      let businessC := min (ct a.selfEmployment) (ct P.bbgKV)
      let pensionC := min (ct a.pension) (max 0 (ct P.bbgKV - businessC))
      let extraAll := rndHalf (extra * (businessC + pensionC)) 120000
      let extraBusiness := rndHalf (extra * businessC) 120000
      let kb := 12 * (rndHalf ((a.voluntaryGkvHealthBp - extra) * businessC) 120000 + extraBusiness)
      let kp := 12 * (rndHalf ((a.voluntaryGkvPensionHealthBp - extra) * pensionC) 120000 + extraAll - extraBusiness)
      let careRate := pvRateP P true a.age childless under25 false
      let pb := 12 * rndHalf (careRate * businessC) 12000000
      let pp := 12 * (rndHalf (careRate * (businessC + pensionC)) 12000000 - rndHalf (careRate * businessC) 12000000)
      { s with kv := kb + kp, pv := pb + pp, kvBasis := kb + kp - a.voluntaryGkvPensionSubsidyCents, kvTaxFreeSubsidy := a.voluntaryGkvPensionSubsidyCents, hb4 := P.hb10_4, onPension := kp + pp, onSelfEmployment := kb + pb, onVoluntaryOther := 0, kind := 4 }
      else s
    -- ALG §68: 2026 SVLFG rate is 325 EUR/month for an insured farmer.
    let farmC := if agriculturalPensionCase h a && !(o.g || o.gSv) then ct (12 * 325) else 0
    let s := { s with rv := s.rv + farmC, onAgriculturalPension := farmC }
    -- EStG §§ 3 Nr. 21, 10 (2) Satz 1 Nr. 1: only the contributions on the taxable part of the wages are deductible.
    let r := a.wages - min (pos a.taxExemptWages) (pos a.wages)
    let member := if r == a.wages then member else
      let full := svPerson a.age r businessPay (a.pension - min (pos a.basisrentePayout) (pos a.pension)) childless under25 (o.g || o.gSv)
        h.year a.minijobPensionInsured other a.voluntaryGkvHealthBp a.voluntaryGkvFundSupplementBp a.principalSelfEmployment
      { member with taxableSv := some (taxablePart (12 * P.uebergangOG) a.wages r s { full with rv := full.rv + farmC, onAgriculturalPension := farmC }) }
    (member, s)
  let capital := h.interest + h.dividends + h.capitalGains
  let n : Int := h.adults.length
  if h.adults.length = 2 ∧ h.married ∧ o.joint then
    [{ members := svs, joint := true, capital := ct capital, rental := ct h.rentalIncome, charitable := ct h.charitable,
       basisrente := ct h.pensionContributions, kids, fbPerChild := 2 * (P.kinderfreibetrag + P.bea),
       kgPerChild := 12 * P.kindergeldMonat, alleinerziehend := false, yr := h.year, kgList := kgL,
       childBehinderungC := h.childDisabilityPauschC }]
  else if h.adults.length = 2 then
    -- two adults assessed apart: each a parent with the single Freibeträge and half the Kindergeld
    svs.map fun m =>
      { members := [m], joint := false, capital := ct capital / n, rental := ct h.rentalIncome / n,
        charitable := ct h.charitable / n, basisrente := ct h.pensionContributions / n, kids,
        fbPerChild := P.kinderfreibetrag + P.bea, kgPerChild := 6 * P.kindergeldMonat, kgList := kgL.map (· / 2),
        alleinerziehend := false, yr := h.year, childBehinderungC := h.childDisabilityPauschC / n }
  else
    -- EStG §32(6) S.1–3,6 and §31 S.4: separate assessment uses the parent's allowance share, not the cash share.
    let divisor : Int := if h.adults.length == 1 && h.childAllowanceSharesPerChild == 1 then 2 else 1
    let assessedKg := kgL.map (· / divisor)
    svs.map fun m =>
      { members := [m], joint := false, capital := ct capital, rental := ct h.rentalIncome, charitable := ct h.charitable,
        basisrente := ct h.pensionContributions, kids, fbPerChild := 2 * (P.kinderfreibetrag + P.bea) / divisor,
        kgPerChild := 12 * P.kindergeldMonat / divisor, alleinerziehend := h.adults.length = 1, yr := h.year, kgList := assessedKg,
        kindergeldCashOnlyC := ct (kgL.sum - assessedKg.sum),
        childBehinderungC := h.childDisabilityPauschC }

/-- The household's result (cents). -/
structure Result where
  units : List (VUnit × UnitResult)
  incomeTax : Int
  soli : Int
  kist : Int
  employeeSocial : Int
  employerSocial : Int := 0
  kindergeldPaid : Int
  kindergeldKept : Int
  deriving Repr

def assess (o : Opts) (h : Household) : Result :=
  let P := ypFor h.year
  let us := units o h
  let rs := us.map fun u => (u, bestUnit o u)
  let sum (f : UnitResult → Int) : Int := (rs.map fun (_, r) => f r).foldl (· + ·) 0
  let sv := (us.map fun u => (u.members.map fun (_, s) => s.total).foldl (· + ·) 0).foldl (· + ·) 0
  let erSv := (us.map fun u => (u.members.map fun (_, s) => s.erTotal).foldl (· + ·) 0).foldl (· + ·) 0
  { units := rs,
    incomeTax := sum fun r => ct r.tarif + r.abgeltung,
    soli := sum (·.soli), kist := sum (·.kist), employeeSocial := sv, employerSocial := erSv,
    kindergeldPaid := ct (((List.range (eligibleKids h).toNat).map fun i => 12 * P.kgRank (i + 1) + P.kinderbonus).foldl (· + ·) 0),
    kindergeldKept := sum (·.kindergeldKept) }

end DeTax26

-- B5 statute tests: begin (cents unless stated; expected values by arithmetic from the anchored tables (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (EStG § 24a Satz 5 table: the year after the 64th birthday 2025: 13,2 % höchstens 627 Euro; 2026: 12,8 % höchstens 608 Euro, of Arbeitslohn and positive other income, rounded up to the full euro, via anchor anchor_DeTax26_P_altersentlastung): tax year 2026, aged 64 / 65 (2026 row) / 66 (2025 row), wages 3 000 / 20 000 euros
#guard DeTax26.altersentlastungC 64 2000000 0 (yr := 2026) == 0
#guard DeTax26.altersentlastungC 65 300000 0 (yr := 2026) == 38400
#guard DeTax26.altersentlastungC 65 2000000 0 (yr := 2026) == 60800
#guard DeTax26.altersentlastungC 66 300000 0 (yr := 2026) == 39600
#guard DeTax26.altersentlastungC 66 2000000 0 (yr := 2026) == 62700
-- provenance: statute (EStG § 19 (2) Satz 3 table: Versorgungsbeginn 2025: 13,2 % höchstens 990 Euro + Zuschlag 297 Euro; 2026: 12,8 % höchstens 960 Euro + 288 Euro; § 9a Satz 1 Nr. 1 b): Werbungskosten-Pauschbetrag 102 Euro, via anchor anchor_DeTax26_vfbRow): Versorgungsbezüge 5 000 / 10 000 euros a year, began 2026 / 2025 (euros)
#guard DeTax26.versorgungE19 { age := 66, versorgungsbezug := 5000, versorgungsbeginn := 2026 } 2026 == 3970
#guard DeTax26.versorgungE19 { age := 66, versorgungsbezug := 10000, versorgungsbeginn := 2026 } 2026 == 8650
#guard DeTax26.versorgungE19 { age := 66, versorgungsbezug := 5000, versorgungsbeginn := 2025 } 2026 == 3941
#guard DeTax26.versorgungE19 { age := 66, versorgungsbezug := 10000, versorgungsbeginn := 2025 } 2026 == 8611
-- provenance: statute (EStG § 22 Nr. 1 Satz 3 a) aa) table: Besteuerungsanteil 50 % for a pension beginning in 2005 or earlier, 83,5 % in 2025, 84 % in 2026, via anchor anchor_DeTax26_P_besteuerungsanteil): gesetzliche Rente 20 000 euros a year, beginning 2005 / 2025 / 2026
#guard DeTax26.taxablePensionC { age := 80, pension := 20000, pensionStartYear := 2005 } 2026 == 1000000
#guard DeTax26.taxablePensionC { age := 67, pension := 20000, pensionStartYear := 2025 } 2026 == 1670000
#guard DeTax26.taxablePensionC { age := 67, pension := 20000, pensionStartYear := 2026 } 2026 == 1680000
-- provenance: statute (SGB V § 241: allgemeiner Beitragssatz 14,6 %, employee half 7,3 %, via anchor anchor_DeTax26_P_kvEmployeeBp; § 242a with the BMG notices: durchschnittlicher Zusatzbeitragssatz 2,5 % (2025) / 2,9 % (2026), half each): wage 50 000 euros (below the BBG)
#guard (DeTax26.svPerson 40 50000 0 0 false 1).kv == 427500
#guard (DeTax26.svPerson 40 50000 0 0 false 1 (yr := 2026)).kv == 437500
-- B5 statute tests: end

-- B9 statute tests: begin (2026 assessment: § 32d and § 24a at non-round amounts, wrong-number detection)
/- B9 (euro cents, 2026): EStG § 32d (1) (law/estg___32d.txt: "Die Einkommensteuer für Einkünfte aus Kapitalvermögen ... beträgt
25 Prozent"; Sätze 3-4: with Kirchensteuer (e - 4q) / (4 + k)) with § 20 (9) 1 000 Euro: a single employee earning 100 000
adds interest of 12 345: 25 % x 11 345 = 2 836,25; with 9 % Kirchensteuer 11 345 / 4,09 = 2 773,83 and 9 % of it 249,64 more
Kirchensteuer; interest 1 000 adds nothing, 1 001 adds 0,25 (through assess, the difference with and without the interest).
EStG § 24a (law/estg___24a_20261211.txt), row of the year after the 64th birthday, wages 4 250 (amounts exact to the euro):
aged 70 (row 2021, 15,2 %) 646; 69 (2022, 14,4 %) 612; 68 (2023, 14,0 %) 595; 67 (2024, 13,6 %) 578; 66 (2025, 13,2 %) 561;
wages 10 000: the row caps 722 / 684 / 665 / 646 / 627 (the existing guards test ages 64-66 only). -/
section B9Assess
private def b9h (i : Int) : DeTax26.Household := { year := 2026, adults := [{ age := 40, wages := 100000 }], interest := i }
-- provenance: statute (EStG § 32d (1) Sätze 1, 3-4, § 20 (9), law/estg___32d.txt, via anchor anchor_DeTax26_P_abgeltungBp_a22)
#guard (DeTax26.assess {} (b9h 12345)).incomeTax - (DeTax26.assess {} (b9h 0)).incomeTax == 283625
#guard (DeTax26.assess { kistBp := 900 } (b9h 12345)).incomeTax - (DeTax26.assess { kistBp := 900 } (b9h 0)).incomeTax == 277383
#guard (DeTax26.assess { kistBp := 900 } (b9h 12345)).kist - (DeTax26.assess { kistBp := 900 } (b9h 0)).kist == 24964
#guard (DeTax26.assess {} (b9h 1000)).incomeTax - (DeTax26.assess {} (b9h 0)).incomeTax == 0
#guard (DeTax26.assess {} (b9h 1001)).incomeTax - (DeTax26.assess {} (b9h 0)).incomeTax == 25
-- provenance: statute (EStG § 24a Sätze 1, 3, 5, law/estg___24a_20261211.txt, via anchor anchor_DeTax26_P_altersentlastung)
#guard [(70, 64600, 72200), (69, 61200, 68400), (68, 59500, 66500), (67, 57800, 64600), (66, 56100, 62700)].all fun (age, a, cap) =>
  DeTax26.altersentlastungC age 425000 0 (yr := 2026) == a && DeTax26.altersentlastungC age 1000000 0 (yr := 2026) == cap
end B9Assess
-- B9 statute tests: end
