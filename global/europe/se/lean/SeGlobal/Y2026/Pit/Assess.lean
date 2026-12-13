import SeGlobal.Y2026.Pit.Fees
import TaxKernel.Keys

-- Copied from the vendored 1.x `SETax/Assess.lean` by y2026/tools/pit_copy.py (namespace SETax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# One person, one household: the assessment (slutlig skatt) for inkomstår 2025

Sweden taxes individuals; there is no joint assessment or splitting. For each adult:

1. Inkomst av tjänst = wages + pension; näringsverksamhet = self-employment profit less egenavgifter (`Fees`).
   No allmänna avdrag are modelled (private pension saving is deductible only for those without pension rights in
   employment, IL 59 kap. 3 §; listed in `unsupported` when given).
2. Fastställd förvärvsinkomst (1 kap. 5 §), grundavdrag (63 kap.), beskattningsbar förvärvsinkomst (BFI).
3. Kommunal inkomstskatt = BFI × (kommunalskatt + regionskatt) (65 kap. 3 §), statlig inkomstskatt 20 % of BFI
   above the skiktgräns (65 kap. 5 §), statlig skatt på kapital 30 % of the capital surplus (65 kap. 7 §); taxes in
   whole kronor, öretal dropped.
4. Skattereduktioner in the order of 67 kap. 2 § (`Reductions.applyReductions`).
5. Fees: allmän pensionsavgift, public service-avgift, begravningsavgift.

The household's interest, dividends, capital gains (listed shares, 30 % with no exemption: IL 42 kap., 48 kap.) and
rental income are split equally between two adults (contract). Rental income is taken as letting of a private home
(IL 42 kap. 30-31 §§: deduction "40 000 kronor per år" per dwelling, once per household here, plus "20 procent av
intäkten"). Optional extension fields: `interestPaid` (ränteutgifter, deductible in inkomstslaget kapital),
`seKommunBp` (the municipal rate in basis points, default Stockholm 3060), `seBegravningBp`.

Age convention: the contract's `age` is the age reached during 2025 (at 31 December). "Har fyllt 66 år vid
beskattningsårets ingång" (63 kap. 3 a §, 67 kap. 8 §) is then `age ≥ 67`; public service "vid beskattningsårets
ingång har fyllt 18 år" is `age ≥ 19`.
-/

namespace SETax26
open TaxKernel

/-- Everything one adult's assessment produces. -/
structure PersonResult where
  old : Bool
  tjanst : Int
  naring : Int
  passiveRental : Int
  egenavg : Int
  ffi : Int
  ga : Int
  bfi : Int
  kapital : Int
  municipalTax : Int
  stateTaxEarned : Int
  stateTaxCapital : Int
  fee : Int
  jsaAmount : Int
  fiAmount : Int
  deficitAmount : Int
  giftAmount : Int
  used : CreditsUsed
  publicServiceFee : Int
  burialFee : Int
  deriving Repr, Inhabited

/-- One adult. `kap` = this adult's capital surplus (negative: underskott); `gifts` = this adult's gifts. -/
def person (p : Params) (stateFirst : Bool) (age : Nat) (wages selfEmp pension kap gifts : Int)
    (pensionOnlyContribution : Bool := false) (employeePensionWages : Option Int := none)
    (passiveRentalProfit : Int := 0) (selfReductionEligible : Bool := false) : PersonResult :=
  let old := age ≥ p.oldAge
  -- SAL (2000:980) transition 6; Lag (1994:1744), transition 1998:680 point 3.
  -- SKV 433 2025/2026 section 7.4: "födda 1937 eller tidigare" pay no pension fee.
  -- Age is attained during the year; source versions and hashes: owners/SE/sources/COHORT_1937.md.
  let exemptCohort := (p.year == 2025 || p.year == 2026) && p.year ≤ age + 1937
  -- SAL 3:14: "avgiftsunderlaget understiger 1 000 kronor". In the existing
  -- business-only input profile, profit before the current deduction below 1000
  -- also bounds the final base below 1000. Larger-profit base timing stays open.
  -- Both-year sources and scope: owners/SE/sources/SMALL_BUSINESS_THRESHOLD.md.
  let smallBusinessBase := (p.year == 2025 || p.year == 2026) && 0 < selfEmp && selfEmp < 1000
  let eg := if exemptCohort || smallBusinessBase then 0 else egenavgifter age selfEmp p.year pensionOnlyContribution selfReductionEligible
  let naring := pos selfEmp - eg
  let tjanst := pos wages + pos pension
  -- IL 13 kap. 1 §: declared passive taxable profit is earned income, not pensionable active income.
  let passive := pos passiveRentalProfit
  let f := ffi (tjanst + naring + passive)
  let g := ga p old f
  let b := pos (f - g)
  let kt := (municipalSchedule p).ticks b / BP
  let st := (stateSchedule p).ticks b / BP
  let ct := (dual p).capitalTicks kap / BP
  -- SFB 59:22 point 2 and Lag (1994:1744) 3 § exclude that business component;
  -- pension fees on wages and ordinary income taxes are retained.
  -- Lag (1994:1744) 2–3 §§ and SFB 59 kap. 8, 34 §§: covered wages can be income-tax exempt.
  let feeWages := pos (employeePensionWages.getD wages)
  let fee := if exemptCohort then 0 else pensionFeeOn p feeWages (if smallBusinessBase then 0 else naring)
  -- 67 kap. 6 §: arbetsinkomster are wages (SFB 59 kap. 8-12 §§) and self-employment income, not pensions
  let j := jsa p old (pos wages + naring) g
  let fi := fiCredit b
  let dc := deficitCredit p (pos (-kap))
  let gc := giftCredit gifts
  let u0 := applyReductions stateFirst { municipal := kt, state := st + ct } fee j fi dc gc
  -- lag (2021:930) 6-7 §§: made after the IL reductions, against municipal and state income tax
  let (usedTemporary, left2) := useBoth stateFirst (tempCredit p.year (arbetsinkomst (pos wages + naring))) u0.left
  let u := { u0 with temporary := usedTemporary, left := left2 }
  { old, tjanst, naring, passiveRental := passive, egenavg := eg, ffi := f, ga := g, bfi := b, kapital := kap, municipalTax := kt,
    stateTaxEarned := st, stateTaxCapital := ct, fee, jsaAmount := j, fiAmount := fi, deficitAmount := dc,
    giftAmount := gc, used := u, publicServiceFee := publicService p (age ≥ 19) b,
    burialFee := begravningsavgift p b }

/-- Municipal tax left after the credits allocated to it (kommunal inkomstskatt to pay). -/
def PersonResult.municipalNet (r : PersonResult) : Int := r.used.left.municipal
/-- State income tax left (earned + capital). -/
def PersonResult.stateNet (r : PersonResult) : Int := r.used.left.state
/-- Social contributions: allmän pensionsavgift + egenavgifter. -/
def PersonResult.social (r : PersonResult) : Int := r.fee + r.egenavg
/-- Everything this person pays (taxes, fees, contributions). -/
def PersonResult.total (r : PersonResult) : Int :=
  r.municipalNet + r.stateNet + r.social + r.publicServiceFee + r.burialFee

/-- IL 2 kap. 8, 14 and 23 §§: an explicit declaration identifies passive business property. -/
def rentalBusinessDeclared (c : HouseholdLine) : Bool :=
  (c.raw.getObjValAs? Bool "seRentalBusinessProperty").toOption == some true

/-- IL 42 kap. 30–32 §§: the private-property deduction applies only when its conditions hold. -/
def capitalSurplus (c : HouseholdLine) : Int :=
  let r := pos c.rentalIncome
  let business := rentalBusinessDeclared c
  let rentNet := if business then 0 else pos (r - min r (40000 + 20 * r / 100))
  let paid := pos ((c.int? "interestPaid").getD 0)
  -- IL 16 kap. 1 §: declared business interest already included in the net business profit is not a capital expense.
  let businessInterest := if business then min paid (pos ((c.int? "seRentalBusinessInterestInInterestPaid").getD 0)) else 0
  -- 2 Dec 2026: IL 48 kap. 20 a § "Till den del en kapitalförlust på marknadsnoterade
  -- delägarrätter inte kan dras av enligt 20 §, ska 70 procent dras av" (48 kap. 24 § for other assets): a net loss in
  -- the household's capitalGains is deducted at 70 %, so the 67 kap. 10 § reduction is 30 % of 70 % of it.
  c.interest + c.dividends + (if c.capitalGains < 0 then -((-c.capitalGains) * 70 / 100) else c.capitalGains) + rentNet - (paid - businessInterest)

/-- IL 13 kap. 1 §: supplied net taxable profit after business deductions, by owner. -/
def passiveRentalProfitAt (c : HouseholdLine) (i : Nat) : Int :=
  if !rentalBusinessDeclared c then 0 else
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => match a[i]? with
    | some j => (j.getObjValAs? Int "sePassiveRentalTaxableProfit").toOption.getD 0
    | none => 0
  | _ => 0

/-- Lag (2023:748) 3 §: this adult declares all reduction eligibility conditions for the active business base. -/
def selfEmploymentReductionAt (c : HouseholdLine) (i : Nat) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => match a[i]? with
    | some j => (j.getObjValAs? Bool "seSelfEmploymentReductionEligible").toOption == some true
    | none => false
  | _ => false

/-- IL 16 kap. 29–30 §§ and 40 kap. 2 §: annual contribution timing and business losses need further facts. -/
def selfEmploymentNotes (c : HouseholdLine) : List String :=
  (if c.adults.any (fun a => decide (a.selfEmployment > 0)) then [
    "2100: self-employment contributions use a steady-state approximation; actual annual base and relief conditions remain incomplete (grade C).",
    "1100: the related self-employment deduction uses a steady-state approximation; the tax result is provisional (grade C)."] else []) ++
  (if c.adults.any (fun a => decide (a.selfEmployment < 0)) then [
    "1100: self-employment losses and their carry-forward are not modelled; the tax result is provisional (grade C).",
    "2100: self-employment contribution bases with business losses are incomplete; the result is provisional (grade C)."] else [])

/-- IL 2 kap. 8/14/23 §§, 13 kap. 1 § and 42 kap. 30–32 §§: classification and base facts are needed. -/
def rentalNotes (c : HouseholdLine) : List String :=
  if c.rentalIncome < 0 then [
    "1100: negative rental income or a business loss is not modelled; the result is provisional (grade C).",
    "3000: the passive-business tax base may require loss adjustments; the result is provisional (grade C)."]
  else if decide (c.rentalIncome = 0) && !rentalBusinessDeclared c then [] else
  let privateEligible := (c.raw.getObjValAs? Bool "seRentalPrivatePropertyEligible").toOption == some true
  if rentalBusinessDeclared c then
    let adults := match c.raw.getObjVal? TaxKernel.K.«adults».name with | .ok (.arr a) => a.toList | _ => []
    let missingBase := adults.any fun a =>
      match (a.getObjValAs? Int "sePassiveBusinessTaxBase").toOption with
      | none => true
      | some x => decide (x < 0)
    ["1100: business rental income and deductions require declared net profit, interest allocation and other business adjustments; the result is provisional (grade C)."] ++
      (if missingBase || privateEligible then ["3000: the final passive-business tax base or property classification is incomplete; the result is provisional (grade C)."] else [])
  else if privateEligible then [] else [
    "1100: rental property classification and private-property deduction conditions are unstated; the result is provisional (grade C).",
    "3000: passive-business property and its payroll-tax base are unstated; the result is provisional (grade C)."]

/-- Household result. -/
structure HouseResult where
  persons : List PersonResult
  barnbidrag : Int
  deriving Repr, Inhabited

/-- Optional per-adult extension arrays (`"seKapital": [k1, k2]` overrides the equal split of the capital surplus;
`"seGifts": [g1, g2]` the split of gifts): used by the planning searches (who holds the loan, who gives). -/
def perAdult (c : HouseholdLine) (k : String) (i : Nat) : Option Int :=
  match c.raw.getObjVal? k with
  | .ok (.arr a) => match a[i]? with
    | some (.num n) => some (numToInt n)
    | _ => none
  | _ => none

/-- Internal covered-employment base used by the foreign-work layer; absent means the ordinary wage. -/
def employeePensionWagesAt (c : HouseholdLine) (i : Nat) : Option Int :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => match a[i]? with
    | some j => (j.getObjValAs? Int "__seEmployeePensionWages").toOption
    | none => none
  | _ => none

/-- Per-adult receipt of full general pension under SFB for the entire income year.
The explicit boolean fact is separate from the amount/type of generic pension income.
See owners/SE/sources/FULL_YEAR_PENSION.md for SAL 3:16 and both year pages. -/
def fullYearGeneralPensionAt (c : HouseholdLine) (i : Nat) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«seFullYearGeneralPension».name with
  | .ok (.arr a) => match a[i]? with
    | some (.bool b) => b
    | _ => false
  | _ => false

/-- SAL 3:16 second sentence: full sickness or activity compensation under SFB
during any part of the current income year. Partial awards do not establish it.
This status does not classify the benefit amount as pension income. -/
def fullSicknessOrActivityCompensationAt (c : HouseholdLine) (i : Nat) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«seFullSicknessOrActivityCompensation».name with
  | .ok (.arr a) => match a[i]? with
    | some (.bool b) => b
    | _ => false
  | _ => false

/-- IL (1999:1229) 42 kap. 36 § and 48 § (Lag 2024:1132, in force 2026): ISK capital base per adult;
2026 schablonintäkt rate is SLR on 2025-11-28 (2.55 %, Riksgälden) + 1.00 % = 3.55 % (floor 1.25 %);
tax-free base allowance SEK 300,000 per person. -/
def iskBaseAt (c : HouseholdLine) (i : Nat) : Int :=
  let fromAdult := match c.raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr a) => match a[i]? with
      | some j => (j.getObjValAs? Int "seIskBase").toOption.getD 0
      | none => 0
    | _ => 0
  if fromAdult > 0 then fromAdult else if i == 0 then (c.int? "seIskBase").getD 0 else 0

def household (p : Params) (stateFirst : Bool) (c : HouseholdLine) : HouseResult :=
  let kap := capitalSurplus c
  let gifts := pos c.charitable
  let n := c.adults.length
  let one (i : Nat) (a : Adult) : PersonResult :=
    let k0 := if n = 2 then (if i = 0 then half1 kap else half2 kap) else kap
    let g0 := if n = 2 then (if i = 0 then half1 gifts else half2 gifts) else gifts
    let iskSchablon := if p.year == 2026 then pos (iskBaseAt c i - 300000) * 355 / 10000 else 0
    let k := (perAdult c "seKapital" i).getD k0 + iskSchablon
    let g := (perAdult c "seGifts" i).getD g0
    let fullPension := (p.year == 2025 || p.year == 2026) && a.pension > 0
      && fullYearGeneralPensionAt c i
    let fullCompensation := (p.year == 2025 || p.year == 2026)
      && fullSicknessOrActivityCompensationAt c i
    -- IL (1999:1229) 11 kap. 22-23 a §§ (Lag 2024:1131, in force 2026): 25 % of wages exempt upon
    -- Forskarskattenämnden approval (competence or monthly wage > 1.5 x PBB 59,200 = 88,800 SEK/mo).
    let expertApproved := match c.raw.getObjVal? TaxKernel.K.«adults».name with
      | .ok (.arr arr) => match arr[i]? with
        | some j => (j.getObjValAs? Bool "seExpertTaxApproved").toOption == some true
        | none => false
      | _ => false
    let taxWages := if p.year == 2026 && expertApproved then a.wages * 75 / 100 else a.wages
    person p stateFirst a.age taxWages a.selfEmployment a.pension k g (fullPension || fullCompensation)
      (employeePensionWagesAt c i) (passiveRentalProfitAt c i)
      ((p.year == 2025 || p.year == 2026) && selfEmploymentReductionAt c i)
  { persons := (c.adults.zipIdx).map fun (a, i) => one i a,
    -- SFB 15 kap. 4 § (barnbidrag to the quarter the child turns 16); 15 kap. 8 § flerbarnstillägg counts children with barnbidrag or förlängt barnbidrag;
    -- Studiestödslagen (1999:1395) 2 kap. 7 § "Studiebidrag lämnas med 1 250 kronor i månaden", 10 months, from age 16 (3 §) to the first half-year of age 20.
    barnbidrag := 12 * (barnbidragMonth * (c.childrenUnder 16 : Nat) + flerbarnstillaggMonth (c.childrenUnder 20))
      + 12500 * (c.childrenUnder 20 - c.childrenUnder 16 : Nat) }

/-- IL 65 kap. 3 § and Begravningslagen 9 kap. 3–4 §§: an explicitly named place without a mapped rate
must not receive another municipality's rate. A named Stockholm municipality is the known default. -/
def unmappedNamedPlace (c : HouseholdLine) : Bool :=
  let municipality := (c.str? "municipality").getD ""
  let region := (c.str? "region").getD ""
  let stockholm := municipality == "Stockholm" || municipality == "stockholm"
  let matchingRegion := region == "" || region == "Stockholm" || region == "stockholm"
  if municipality == "" then region != "" else !stockholm || !matchingRegion

def missingMunicipalRate (c : HouseholdLine) : Bool :=
  unmappedNamedPlace c && (c.int? "seKommunBp").isNone

def missingBurialRate (c : HouseholdLine) : Bool :=
  unmappedNamedPlace c && (c.int? "seBegravningBp").isNone && (c.int? "seBegravning100k").isNone

def localityNotes (c : HouseholdLine) : List String :=
  (if missingMunicipalRate c then ["1100: named municipality or region is unmapped; local income tax and associated state credit allocation are incomplete (grade C)."] else []) ++
  (if missingBurialRate c then ["1100: named municipality or region has no mapped burial rate; burial fee is unread (grade C)."] else [])

/-- Begravningslagen 9 kap. 3–4 §§: Stockholms stad, Kommunalskatten, updated 2026-04-08,
confirms the 2026 Stockholm burial rate is 7 öre per 100 kronor. Other places and convention rates are separate. -/
def stockholmBurialSourceNotes (_c : HouseholdLine) : List String := []

/-- Explicit local and burial rate inputs override the selected default. -/
def paramsFor (base : Params) (c : HouseholdLine) : Params :=
  let q := yearParams base c.year
  { q with kommun := (c.int? "seKommunBp").getD (if missingMunicipalRate c then 0 else q.kommun),
           begravning := (c.int? "seBegravningBp").getD (if missingBurialRate c then 0 else q.begravning),
           begravning100k := match c.int? "seBegravning100k" with
             | some r => some r
             | none => if missingBurialRate c then some 0 else if (c.int? "seBegravningBp").isSome then none else q.begravning100k }

end SETax26
