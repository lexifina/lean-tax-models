import ESTax.Assess
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# The contract household → Spanish declaraciones (Comunidad de Madrid resident, ejercicio 2025)

Mapping (`cmp/shared/CONTRACT.md`; choices stated here and in FINDINGS "model notes"):
* wages = rendimientos íntegros del trabajo (contrato indefinido, Régimen General); pension = art. 17.2 a) 1.º;
  selfEmployment = rendimiento neto de actividades económicas (own RETA cuotas assumed already deducted; no
  contributions computed).
* interest + dividends + capitalGains = base del ahorro (art. 46), split equally between two adults (first gets the odd
  cent); rentalIncome = rendimiento neto del capital inmobiliario, split equally, reduced by `rentalReductionPct`
  (art. 23.2, 50/60/70/90) if the input gives it; pensionContributions and charitable split equally.
* children: every child aged under 25 is a descendant giving the mínimo (art. 58; no own income); in a two-adult
  household both adults are the parents (art. 61 1.ª: prorated "por partes iguales").
* the "mother" for art. 81 (maternidad, women only) is adult 2 in a couple, the adult in a one-adult household; an input
  field `"mother": 1|2` overrides. Children under 3 give the Madrid birth deduction (art. 4: year of birth and the two
  following).
* married → the couple may file jointly (art. 82 1.ª); one adult with minor children, not married → joint
  monoparental (art. 82 2.ª, art. 84.2 4.º). The model computes every allowed option and keeps the cheapest (as the
  AEAT's Renta Web shows both); `--separate` / `--joint` or `"filing": "separate"|"joint"` force one.
* Amounts in the input may have cents (read from the raw JSON); the kernel's `HouseholdLine` keeps whole euros.
-/

namespace ESTax
open TaxKernel Lean

/-- A JSON number as cents, half up. -/
def numCents (n : JsonNumber) : Int :=
  let d : Int := (10 : Int) ^ n.exponent
  (2 * 100 * n.mantissa + d) / (2 * d)

def centsField (j : Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => numCents n
  | _ => 0

def optionalCentsField (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => some (numCents n)
  | _ => none

def optionalGroupField (j : Json) (k : String) : Option Nat :=
  match j.getObjVal? k with
  | .ok (.num n) =>
      let c := numCents n
      if c >= 100 && c <= 1100 && c % 100 == 0 then some (c / 100).toNat else none
  | _ => none

def ordinaryPlanTaxpayer (adult : Json) : Bool :=
  adult.getObjValD TaxKernel.K.«taxResident».name != Json.bool false &&
    !["impatriateRegime", "inboundRegimeElected", "art93EligibilityConfirmed"].any (fun key => adult.getObjValD key == Json.bool true)

def employerPlanCents (year : Nat) (adult : Json) : Int :=
  if (year == 2025 || year == 2026) && ordinaryPlanTaxpayer adult then pos (centsField adult "employerPensionContribution") else 0

def annualCashMinimum? : Nat → Option Int
  | 2025 => some 16576 -- RD 87/2025 arts. 1, 3.1: «únicamente la retribución en dinero»; «16 576 euros».
  | 2026 => some 17094 -- RD 126/2026 arts. 1, 3.1: «únicamente la retribución en dinero»; «17 094 euros».
  | _ => none

/-- Annual cash-pay shortfall in cents when an ordinary full-year full-time group 4–7 employee reports
cash wages below the applicable annual cash minimum (LGSS art. 147.1; ET art. 26.1; RD 87/2025 and
RD 126/2026 arts. 1, 3.1). -/
def cashPayShortfallCents? (year : Nat) (adult : Json) : Option Int := do
  let minimum ← annualCashMinimum? year
  let car := centsField adult "companyCarListPrice" > 0
  let paid ← match adult.getObjVal? TaxKernel.K.«wages».name with
    | .ok value => value.getInt?.toOption
    | .error _ => if car then some 0 else none
  let agreed ← match adult.getObjVal? TaxKernel.K.«esOrdinaryContractAnnualCashPay».name with
    | .ok value => value.getInt?.toOption
    | .error _ => if paid > 0 && (adult.getObjValAs? Nat "hoursPerWeek").toOption == some 40 then some minimum else none
  let group ← (adult.getObjValAs? Nat "contributionGroup").toOption
  let pension ← if (adult.getObjVal? TaxKernel.K.«pension».name).isOk then optionalCentsField adult "pension" else some 0
  let compatible := pension == 0 || (pension > 0 && adult.getObjValD TaxKernel.K.«esCompatibleWidowhoodPension».name == Json.bool true)
  if adult.getObjValD TaxKernel.K.«esFullYearFullTime».name != Json.bool true || group < 4 || group > 7 || paid < 0 || agreed < 0 ||
      centsField adult "selfEmployment" != 0 || !compatible then none
  else some (pos (max agreed minimum - paid) * 100)

/-- Annual company car benefit in kind in cents (LIRPF art. 43.1.1.º(b); RIRPF art. 48 bis; LGSS art. 147.1). -/
def companyCarBenefitCents (adult : Json) : Int :=
  bpOf (if (adult.getObjValAs? String "carFuelType").toOption == some "electric" then 1400 else 2000)
    (centsField adult "companyCarListPrice")

def paidWorkContributions (year : Nat) (adult : Json) : Option Int := do
  guard ((year == 2025 || year == 2026) && ordinaryPlanTaxpayer adult)
  let wages := centsField adult "wages"
  let paid ← optionalCentsField adult "esEmployeeWorkContributionsPaid"
  guard (wages > 0 && paid >= 0 && paid <= wages)
  return paid

def workerFamilyContributions (adult : Json) : Option Int := do
  guard (ordinaryPlanTaxpayer adult && centsField adult "wages" > 0 && centsField adult "pension" == 0 && centsField adult "selfEmployment" == 0)
  let accrued ← optionalCentsField adult "esArt81bisAccruedContributions"
  guard (accrued ≥ 0)
  return accrued

def familyContributionsNote : String :=
  "Art. 81 bis.2: the estimated payroll contributions limit this family credit. For an ordinary salaried claimant entitled only through work, adults[].esArt81bisAccruedContributions is the claimant's full annual Social Security and mutual-fund contributions accrued before rebates, including the employer share. It does not establish entitlement or transfer another claimant's contributions."

def rawAdults (c : HouseholdLine) : List Json :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => a.toList
  | _ => []

def largeFamilyParts (c : HouseholdLine) : Option (Int × Int) := do
  let [adult] := rawAdults c | none
  let children := (c.children.filter (·.age < 25)).length
  guard (children ≥ 3 && ordinaryPlanTaxpayer adult && centsField adult "wages" > 0 &&
    centsField adult "pension" == 0 && centsField adult "selfEmployment" == 0)
  let claim ← (c.raw.getObjVal? TaxKernel.K.«esArt81bisLargeFamily».name).toOption
  guard (claim.getObjValD TaxKernel.K.«soleClaimantNoAdvance».name == Json.bool true)
  let general ← (claim.getObjValAs? Nat "generalMonths").toOption
  let special ← (claim.getObjValAs? Nat "specialMonths").toOption
  let excess ← (claim.getObjValAs? Nat "excessChildMonths").toOption
  let eligible := general + special
  guard (eligible ≤ 12 && excess ≤ eligible * (children - 1))
  return (famNum * (eligible : Int) / 12, (famNum * (special : Int) + famNumHijoExtra * (excess : Int)) / 12) -- LIRPF art. 81 bis.1(c), .2: «proporcional al número de meses»; ambos incrementos «no se tendrá[n] en cuenta a efectos del límite».

def largeFamilyMonthsNote : String :=
  "Art. 81 bis.1(c), .2: child count alone estimates a full year in one category. A sole ordinary salaried claimant with at least three listed dependants may supply esArt81bisLargeFamily: soleClaimantNoAdvance=true confirms the sole entitlement, no transfer and no advance; generalMonths and specialMonths count distinct months with title and qualifying registered work simultaneously; excessChildMonths sums the documented children above the title's applicable minimum in those months. Only the ordinary portion is contribution-limited."

def familyMemberFiledIndividually (c : HouseholdLine) : Bool :=
  let filed := fun (person : Json) => person.getObjValD TaxKernel.K.«esFamilyUnitMemberFilesIndividually».name == Json.bool true
  (rawAdults c).any filed || (TaxKernel.K.«children».arr c.raw).toList.any (fun child =>
    filed child && ((child.getObjValAs? Nat "age").toOption.any (· < 18))) -- LIRPF arts. 82.1/.3, 83.2: «Si uno de ellos presenta declaración individual, los restantes deberán utilizar el mismo régimen».

def cohabitingJointParents (c : HouseholdLine) : List Nat :=
  let parents := rawAdults c
  let children := (TaxKernel.K.«children».arr c.raw).toList
  let optionalBool := fun (person : Json) (key : String) (fallback : Bool) =>
    match person.getObjVal? key with
    | .error _ => some fallback
    | .ok value => (fromJson? (α := Bool) value).toOption
  let available := fun person => optionalBool person "esFamilyUnitMemberFilesIndividually" false == some false
  let resident := fun person => optionalBool person "taxResident" true == some true
  let represented := fun (child : Json) => match child with
    | .obj fields => fields.toList.all fun (key, _) => ["age", "taxResident", "esFamilyUnitMemberFilesIndividually"].contains key
    | _ => false
  if c.raw.getObjValD TaxKernel.K.«married».name != Json.bool false || parents.length != 2 || children.isEmpty ||
      !(parents.all fun parent => resident parent && ordinaryPlanTaxpayer parent && (parent.getObjValAs? Nat "age").toOption.any (· ≥ 18)) ||
      !(children.all fun child => represented child && resident child && available child && (child.getObjValAs? Nat "age").toOption.any (· < 18)) then []
  else (List.range parents.length).filterMap fun index =>
    if available (parents.getD index Json.null) then some (index + 1) else none -- LIRPF arts. 82.1.2.ª, 82.2 y 83.2: «el padre o la madre y todos los hijos»; el otro progenitor declara fuera de la unidad.

def individualFilingNote : String :=
  "Art. 83.2: a member of this family unit filed an individual return for the tax year, so a joint return is unavailable. esFamilyUnitMemberFilesIndividually confirms an actual filing by a listed adult or by a minor belonging to the unit at 31 December. It does not supply the child's taxable income or establish entitlement to a descendant minimum."

def maternityCalendar (c : HouseholdLine) (claimant : Json) : List (Nat × Nat) :=
  if c.year < 2023 || c.year > 2026 || !ordinaryPlanTaxpayer claimant then [] else
  (TaxKernel.K.«children».arr c.raw).toList.filterMap fun child => do
    let age ← (child.getObjValAs? Nat "age").toOption
    let months ← (child.getObjValAs? Nat "esArt81OrdinaryQualifyingMonths").toOption
    guard (age ≤ 3 && months ≤ (if age == 3 then 11 else 12)) -- RIRPF art. 60: «su situación el último día de cada mes».
    return (age, months)

def modernMaternity (underThree : Nat) (working : Bool) (calendar : List (Nat × Nat)) : Int :=
  let estimatedChildren := underThree - (calendar.filter (fun entry => entry.1 < 3)).length
  let months := (calendar.map Prod.snd).sum + (if working then 12 * estimatedChildren else 0)
  maternidad * (months : Int) / 12 -- LIRPF art. 81.1, .3: «hasta en 1.200 euros anuales por cada hijo», «proporcional al número de meses».

def maternityCalendarNote : String :=
  "Art. 81.1/.3 (2023–2026): for a birth child, esArt81OrdinaryQualifyingMonths on the child declares the designated claimant's eligible months (0–12; at most 11 when turning three). Count only months meeting the registration or unemployment, descendant-minimum and child-benefit conditions. Without a valid calendar the estimate uses twelve months per child under three for a worker and zero otherwise. The late-registration supplement, childcare increment and advance payments are not included in this calendar."

def maternityClaims2022 (c : HouseholdLine) (claimant : Json) : List (Nat × Option Nat × Option Int) :=
  if c.year != 2022 || !ordinaryPlanTaxpayer claimant then [] else
  (TaxKernel.K.«children».arr c.raw).toList.filterMap fun child => do
    let age ← (child.getObjValAs? Nat "age").toOption
    guard (age ≤ 3)
    let months := (child.getObjValAs? Nat "esArt81Pre2023QualifyingMonths").toOption.bind
      (fun count => if count ≤ (if age == 3 then 11 else 12) then some count else none)
    let cap := (optionalCentsField child "esArt81PostBirthAccruedContributions").bind
      (fun amount => if amount ≥ 0 then some amount else none)
    guard (months.isSome || cap.isSome)
    return (age, months, cap)

def maternity2022Note : String :=
  "Art. 81.1/.3 (2022): for each birth child, esArt81Pre2023QualifyingMonths counts months in which the designated claimant met the applicable activity, registration and descendant-minimum requirements; esArt81PostBirthAccruedContributions is that claimant's total gross Social Security and mutual-fund contributions accrued in the tax year after that child's birth, before rebates. Without dates or amounts, months and the post-birth ceiling are estimates: the default uses year-end age, work income and, for wages, full-year payroll contributions. The 2023 ordinary-month declaration does not establish 2022 eligibility."

/-- The household after mapping: members without the shared income, and the household totals in cents. -/
structure HH where
  ages : List Nat
  wages : List Int
  pensions : List Int
  selfEmp : List Int
  /-- optional weekly hours per adult, hundredths -/
  hoursPerWeek : List (Option Int) := []
  /-- optional Social Security contribution group (1–11) per adult -/
  contributionGroup : List (Option Nat) := []
  fullYearFullTime : List Bool := []
  sscWages : List (Option Int) := []
  employerPlans : List Int := []
  workContributionsPaid : List (Option Int) := []
  familyContributions : List (Option Int) := []
  savings : Int
  ownedDividends : List Int := []
  rental : Int
  pensionContrib : Int
  charitable : Int
  married : Bool
  hasNonresidentAdult : Bool := false
  memberFiledIndividually : Bool := false
  singleParentMonths : Option Nat := none
  declaredFamilyParts : Option (Int × Int) := none
  confirmedMaternityMonths : List (Nat × Nat) := []
  maternityClaimsOld : List (Nat × Option Nat × Option Int) := []
  kids : List Nat     -- ages of descendants (under 25), oldest first
  mother : Nat        -- 0-based index
  /-- ejercicio (round 5): `c.year`; 2022-2025 have their own `YP` -/
  year : Nat := 2025
  deriving Repr, Inhabited

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys

def sortDesc (l : List Nat) : List Nat := l.foldl (fun acc x => insertDesc x acc) []

def toHH (c : HouseholdLine) : HH :=
  let ra := rawAdults c
  let n := c.adults.length
  let ages := c.adults.map (·.age)
  let fld (k : String) : List Int := (List.range n).map fun i => centsField (ra.getD i Json.null) k
  let hours := (List.range n).map fun i => optionalCentsField (ra.getD i Json.null) "hoursPerWeek"
  let groups := (List.range n).map fun i => optionalGroupField (ra.getD i Json.null) "contributionGroup"
  let full := (List.range n).map fun i => (ra.getD i Json.null).getObjValD TaxKernel.K.«esFullYearFullTime».name == Json.bool true
  let pct := (c.int? "rentalReductionPct").getD 0
  let rental := centsField c.raw "rentalIncome"
  let rentalNet := if rental > 0 then rental - mulDiv rental pct 100 else rental
  let mother := match c.int? "mother" with
    | some 1 => 0
    | some 2 => (if n == 2 then 1 else 0)
    | _ => (if n == 2 then 1 else 0)
  let employerPlans := (List.range n).map fun index => employerPlanCents c.year (ra.getD index Json.null)
  let wages := (fld "wages").zipWith (· + ·) employerPlans
  let sscWages := (List.range n).map fun i =>
    let adult := ra.getD i Json.null
    match cashPayShortfallCents? c.year adult with
    | some shortfall =>
        if shortfall > 0 then some (wages.getD i 0 + shortfall + companyCarBenefitCents adult) else none
    | none => none
  { ages, wages, employerPlans, pensions := fld "pension", selfEmp := fld "selfEmployment", -- LIRPF art. 17.1(e): «contribuciones o aportaciones satisfechas por los promotores».
    hoursPerWeek := hours, contributionGroup := groups, fullYearFullTime := full, sscWages,
    workContributionsPaid := ra.map (paidWorkContributions c.year),
    familyContributions := ra.map workerFamilyContributions,
    declaredFamilyParts := largeFamilyParts c,
    ownedDividends := (c.raw.getObjValAs? (List Int) "_esRoutedOwnedDividendsCents").toOption.getD [],
    savings := centsField c.raw "interest" + centsField c.raw "dividends" + centsField c.raw "capitalGains"
      -- LIRPF art. 46 b): ganancias patrimoniales en transmisiones forman parte de la renta del ahorro
      + (match c.raw.getObjVal? TaxKernel.K.«disposals».name with
         | .ok (.arr a) => a.toList.foldl (fun acc d =>
             acc + centsField d "proceeds" - centsField d "cost" - centsField d "costs") 0
         | _ => 0),
    rental := rentalNet, pensionContrib := centsField c.raw "pensionContributions",
    charitable := centsField c.raw "charitable", married := c.married,
    hasNonresidentAdult := ra.any (fun adult => adult.getObjValD TaxKernel.K.«taxResident».name == Json.bool false),
    memberFiledIndividually := familyMemberFiledIndividually c,
    singleParentMonths := (c.raw.getObjValAs? Nat "esArt81bisSingleParentMonths").toOption.bind
      (fun months => if months ≤ 12 then some months else none),
    confirmedMaternityMonths := maternityCalendar c (ra.getD mother Json.null),
    maternityClaimsOld := maternityClaims2022 c (ra.getD mother Json.null),
    kids := sortDesc ((c.children.map (·.age)).filter (· < 25)), mother, year := c.year }

def HH.n (h : HH) : Nat := h.ages.length
def HH.yp (h : HH) : YP := ypFor h.year

/-- Share `x` of adult `i` among `n` adults (first gets the odd cent). -/
def share (n i : Nat) (x : Int) : Int := if n ≤ 1 then x else if i == 0 then half1 x else half2 x

def HH.member (h : HH) (i : Nat) : Member :=
  { age := h.ages.getD i 40, wages := h.wages.getD i 0, pension := h.pensions.getD i 0,
    selfEmp := h.selfEmp.getD i 0, rental := share h.n i h.rental,
    savings := h.ownedDividends.getD i 0 + share h.n i (h.savings - sumL h.ownedDividends), -- LIRPF art. 11.3: allocate identified dividends before sharing the unattributed remainder.
    pensionContrib := share h.n i h.pensionContrib, employerPlan := h.employerPlans.getD i 0, charitable := share h.n i h.charitable,
    hoursPerWeek := h.hoursPerWeek.getD i none, contributionGroup := h.contributionGroup.getD i none,
    workContributionsPaid := h.workContributionsPaid.getD i none,
    fullYearFullTime := h.fullYearFullTime.getD i false,
    sscWages := h.sscWages.getD i none,
    year := h.year }

/-! ## Mínimos -/

def minPersonal (age : Nat) : Int :=
  minContribuyente + (if age > 65 then minMas65 else 0) + (if age > 75 then minMas75 else 0)
def minPersonalMad (age : Nat) : Int :=
  minContribuyenteMad + (if age > 65 then minMas65Mad else 0) + (if age > 75 then minMas75Mad else 0)
def minPersonalMadY (yp : YP) (age : Nat) : Int :=
  yp.minContribuyenteMad + (if age > 65 then yp.minMas65Mad else 0) + (if age > 75 then yp.minMas75Mad else 0)

/-- Mínimo por descendientes for the whole family (art. 58 / Madrid art. 2 bis). -/
def minDescTotal (amts : List Int) (under3 : Int) (kids : List Nat) : Int :=
  sumL ((List.range kids.length).map (ordinal amts)) + under3 * (kids.filter (· < 3)).length

def HH.descEst (h : HH) : Int := minDescTotal minDesc minDescMenor3 h.kids
def HH.descMad (h : HH) : Int := minDescTotal h.yp.minDescMad h.yp.minDescMenor3Mad h.kids
def HH.under3 (h : HH) : Nat := (h.kids.filter (· < 3)).length
def HH.minors (h : HH) : Nat := (h.kids.filter (· < 18)).length

/-! ## Refundable deductions (art. 81, 81 bis) -/

def HH.worker (h : HH) (i : Nat) : Bool := h.wages.getD i 0 + h.selfEmp.getD i 0 > 0
def HH.entitled81bis (h : HH) (i : Nat) : Bool := h.worker i || h.pensions.getD i 0 > 0

/-- art. 81 bis.1 c): (part subject to the art. 81 bis.2 limit, part outside it) for the family. -/
def HH.famNumParts (h : HH) : Int × Int :=
  let k := h.kids.length
  if let some parts := h.declaredFamilyParts then parts -- LIRPF art. 81 bis.1(c), .2.
  else if k ≥ 5 then (famNum, famNum + famNumHijoExtra * (k - 5))
  else if k ≥ 3 then (famNum, famNumHijoExtra * (k - 3))
  else if k == 2 && h.n == 1 && !h.married then
    (famNum * (h.singleParentMonths.getD 12 : Int) / 12, 0) -- LIRPF art. 81 bis.1(c), .2: «hasta 1.200 euros anuales», «proporcional al número de meses».
  else (0, 0)

/-- Individual family credit and whether the estimated contribution ceiling limits it. -/
def HH.familyCreditResult (h : HH) (i : Nat) : Int × Bool :=
  let ent := (List.range h.n).filter h.entitled81bis
  if !(ent.contains i) then (0, false) else
  let k : Int := ent.length
  let (lim, extra) := h.famNumParts
  let limShare := lim / k
  let w := h.wages.getD i 0
  let hours := h.hoursPerWeek.getD i none
  let group := h.contributionGroup.getD i none
  let accrued := h.familyContributions.getD i none
  let cap := if w > 0 then accrued.getD ((h.member i).ss + ssEmployerLBProfileY h.yp w hours group (h.fullYearFullTime.getD i false))
    else limShare -- LIRPF art. 81 bis.2: «cotizaciones y cuotas totales ... devengadas en cada período impositivo», «por sus importes íntegros».
  (min limShare cap + extra / k, accrued.isNone && cap < limShare)

def HH.famNumOf (h : HH) (i : Nat) : Int := (h.familyCreditResult i).1

/-- Spain, 2022: Ley 6/2018 art. 61, LIRPF art. 81.1/.3: «hasta en 1.200 euros anuales por cada hijo»,
«proporcional al número de meses», «tendrá como límite para cada hijo las cotizaciones y cuotas totales […]
devengadas en cada período impositivo con posterioridad al nacimiento o adopción», «por sus importes íntegros».
From 01/01/2023 Ley 31/2022 art. 64 removed this ceiling. -/
def HH.maternidadOf (h : HH) (i : Nat) : Int :=
  if i != h.mother then 0
  else if h.year ≥ 2023 then modernMaternity h.under3 (h.worker i) h.confirmedMaternityMonths
  else
    let w := h.wages.getD i 0
    let hours := h.hoursPerWeek.getD i none
    let group := h.contributionGroup.getD i none
    let working := h.worker i
    let estimatedCap := if w > 0 then ssEmployeeProfileY h.yp w hours group + ssEmployerLBProfileY h.yp w hours group
      else if working then maternidad else 0
    let unspecified := h.under3 - (h.maternityClaimsOld.filter (fun claim => claim.1 < 3)).length
    min maternidad estimatedCap * unspecified + sumL (h.maternityClaimsOld.map fun (age, months, cap) =>
      let count := months.getD (if working && age < 3 then 12 else 0)
      min (maternidad * (count : Int) / 12) (cap.getD estimatedCap)) -- LIRPF art. 81.3 (2022): «tendrá como límite para cada hijo».

/-! ## Madrid deductions (DLeg 1/2010 arts. 4, 14, 18) -/

def HH.biOf (h : HH) (i : Nat) : Int := (h.member i).biAlone
def HH.biSum (h : HH) : Int := sumL ((List.range h.n).map h.biOf)

def HH.fam2 (h : HH) (taxableSum : Int) : Bool := h.kids.length ≥ 2 && taxableSum ≤ h.yp.madFam2Lim

def HH.birthAmount (h : HH) : Int :=
  sumL ((h.kids.filter (· < 3)).map fun age =>
    if h.year ≥ 2023 && h.year - age < 2023 then yp2022.madNacimiento else h.yp.madNacimiento) -- Madrid DLeg 1/2010 art. 4.1, DF quinta: «a los hijos nacidos o adoptados a partir de dicha fecha».

/-- Art. 4 for an individual return of adult `i` (prorated "por partes iguales" when both parents live with the
child); art. 18.1 limits. -/
def HH.nacInd (h : HH) (i : Nat) : Int :=
  let full := h.birthAmount
  if h.biOf i ≤ h.yp.madLimInd && h.biSum ≤ h.yp.madLimUnidad then
    share h.n i full -- Madrid DLeg 1/2010 art. 4.3: «se prorrateará por partes iguales».
  else 0

def HH.nacJoint (h : HH) (taxableSum : Int) : Int :=
  if taxableSum ≤ h.yp.madLimConj && h.biSum ≤ h.yp.madLimUnidad then -- Madrid DLeg 1/2010 art. 18.1
    h.birthAmount
  else 0

/-! ## The declaraciones -/

def HH.separateRets (h : HH) : List Ret :=
  (List.range h.n).map fun i =>
    { members := [h.member i],
      minEst := minPersonal (h.ages.getD i 40) + share h.n i h.descEst,
      minMad := minPersonalMadY h.yp (h.ages.getD i 40) + share h.n i h.descMad,
      madNac := h.nacInd i, madFam2 := h.fam2 h.biSum,
      maternidad := h.maternidadOf i, famNum := h.famNumOf i, year := h.year }

/-- The joint declaración, if the household may file one: married (art. 82 1.ª, reduction 3.400 €) or one
unmarried adult with minor children (art. 82 2.ª, reduction 2.150 €). One mínimo del contribuyente (art. 84.2 2.º),
the age increases of each spouse, the full mínimo por descendientes. -/
def HH.ageExtraEst (h : HH) : Int := sumL (h.ages.map (fun a => minPersonal a - minContribuyente))
def HH.ageExtraMad (h : HH) : Int := sumL (h.ages.map (fun a => minPersonalMadY h.yp a - h.yp.minContribuyenteMad))

def HH.jointBase (h : HH) (ordinaryWorkExpense : Option Int := none) : Ret :=
  let idx := List.range h.n
  let members := idx.map h.member
  let bases := incomeBases h.yp members ordinaryWorkExpense
  let taxableSum := bases.general + bases.savings
  { members, ordinaryWorkExpense,
    minEst := minContribuyente + h.ageExtraEst + h.descEst,
    minMad := h.yp.minContribuyenteMad + h.ageExtraMad + h.descMad,
    madNac := h.nacJoint taxableSum, madFam2 := h.fam2 taxableSum, -- Madrid DLeg 1/2010 art. 14: «tanto si declaran individual como conjuntamente», «la suma de la base imponible general y del ahorro».
    maternidad := sumL (idx.map h.maternidadOf), famNum := sumL (idx.map h.famNumOf), year := h.year }

def HH.jointRet? (h : HH) : Option Ret :=
  if h.hasNonresidentAdult then none -- LIRPF art. 83.1: «siempre que todos sus miembros sean contribuyentes por este impuesto».
  else if h.memberFiledIndividually then none -- LIRPF art. 83.2: «los restantes deberán utilizar el mismo régimen».
  else if h.married then some { h.jointBase with redJoint := redConjunta }
  else if h.n == 1 && h.minors > 0 then some { h.jointBase with redJoint := redMonoparental }
  else none

inductive Filing where | separate | joint
  deriving Repr, DecidableEq, Inhabited

def Filing.name : Filing → String
  | .separate => "individual"
  | .joint => "conjunta"

structure JointWorkExpense where
  memberExpenses : Int
  ordinaryExpense : Int
  generalBase : Int
  jointTax : Int
  deriving Repr, Inhabited

structure Result where
  filing : Filing
  liqs : List Liq
  sepTotal : Int
  jointTotal : Option Int
  jointWorkExpense : Option ESTax.JointWorkExpense := none
  ss : Int
  deriving Repr, Inhabited

def totalOf (ls : List Liq) : Int := sumL (ls.map Liq.total)

/-- Compute every allowed filing and keep the cheapest (or the forced one if allowed). -/
def assess (h : HH) (force : Option Filing := none) : Result :=
  let sep := h.separateRets.map liquidate
  let st := totalOf sep
  let ss := sumL ((List.range h.n).map fun i => (h.member i).ss)
  match h.jointRet? with
  | none => { filing := .separate, liqs := sep, sepTotal := st, jointTotal := none, ss }
  | some jr =>
    let jl := liquidate jr
    let memberExpenses := sumL (jr.members.map Member.otros)
    let ordinaryExpense := min otrosGastos (pos (sumL (jr.members.map Member.rnt20))) -- LIRPF arts. 19.2(f), 84.2: «2.000 euros anuales», «sin que proceda su elevación o multiplicación».
    let revised := if memberExpenses == ordinaryExpense then jl else
      liquidate { h.jointBase (some ordinaryExpense) with redJoint := jr.redJoint }
    let joint := if force == some .joint then revised else jl -- LIRPF arts. 19.2(f), 83.2, 84.2: «sin que proceda su elevación o multiplicación».
    let jt := joint.total
    let jointWorkExpense : Option ESTax.JointWorkExpense := if memberExpenses == ordinaryExpense then none else
      some { memberExpenses, ordinaryExpense, generalBase := revised.big, jointTax := revised.total }
    let useJoint := match force with
      | some .joint => true
      | some .separate => false
      | none => jt < st
    if useJoint then { filing := .joint, liqs := [joint], sepTotal := st, jointTotal := some jt, jointWorkExpense, ss }
    else { filing := .separate, liqs := sep, sepTotal := st, jointTotal := some jt, jointWorkExpense, ss }

end ESTax

-- B11 2026 figures: begin (RD 126/2026 art. 3.1; RIRPF art. 48 bis; LIRPF arts. 43.1.1.º b), 58.1, 81, 81 bis, 82, 83; texts ../law/boe_smi_2026.html, ../law/rirpf_boe_20261211.txt, ../law/lirpf_boe_20261211.txt)
namespace ESTax.B11
open Lean
private def hh (s : String) : Option TaxKernel.HouseholdLine :=
  match Json.parse s with
  | .ok j => (match TaxKernel.parseCanon ((j.getObjVal? "household").toOption.getD Json.null) with | .ok g => some g | .error _ => none)
  | .error _ => none
private def adultJ (s : String) : Json := (Json.parse s).toOption.getD Json.null
-- provenance: statute (RD 126/2026 art. 3.1: «sin que en ningún caso pueda considerarse una cuantía anual inferior a 17 094 euros»). Full-year full-time group 5, 40 h/week, wages 12,345, no agreed pay: shortfall 17,094 - 12,345 = 4,749 EUR = 474,900 cents; at 39 h/week no agreed pay is read (none); 2025 key: 16,576 - 12,345 = 4,231 EUR = 423,100 cents (RD 87/2025 art. 3.1 «16 576 euros»)
#guard ESTax.cashPayShortfallCents? 2026 (adultJ "{\"wages\":12345,\"hoursPerWeek\":40,\"contributionGroup\":5,\"esFullYearFullTime\":true}") == some 474900
#guard ESTax.cashPayShortfallCents? 2026 (adultJ "{\"wages\":12345,\"hoursPerWeek\":39,\"contributionGroup\":5,\"esFullYearFullTime\":true}") == none
#guard ESTax.cashPayShortfallCents? 2025 (adultJ "{\"wages\":12345,\"hoursPerWeek\":40,\"contributionGroup\":5,\"esFullYearFullTime\":true}") == some 423100
-- provenance: statute (LIRPF art. 43.1.1.º b): «el 20 por ciento anual del coste»; RIRPF art. 48 bis: «La reducción será del 30 por ciento cuando se trate de ... Vehículo eléctrico de batería (BEV)», 20 % x 0.70 = 14 %). List price 34,567: electric 34,567 x 14 % = 4,839.38 EUR = 483,938 cents; other 34,567 x 20 % = 6,913.40 EUR = 691,340 cents
#guard ESTax.companyCarBenefitCents (adultJ "{\"companyCarListPrice\":34567,\"carFuelType\":\"electric\"}") == 483938
#guard ESTax.companyCarBenefitCents (adultJ "{\"companyCarListPrice\":34567,\"carFuelType\":\"diesel\"}") == 691340
-- provenance: statute (LIRPF art. 58.1 «descendientes menores de veinticinco años»; art. 81 bis.1 c) «hasta 1.200 euros anuales», «incrementará en un 100 por ciento», «hasta en 600 euros anuales por cada uno de los hijos ... que exceda», .2 «proporcional al número de meses»). One salaried claimant, children 24, 10, 8; 6 general + 6 special months, 5 excess-child months: (1,200 x 12 / 12, (1,200 x 6 + 600 x 5) / 12) = (1,200, 850) EUR = (120,000, 85,000) cents; a child aged 25 leaves 2 children: none; 7 + 6 = 13 months: none
#guard (hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":45,\"wages\":30000}],\"children\":[{\"age\":24},{\"age\":10},{\"age\":8}],\"esArt81bisLargeFamily\":{\"soleClaimantNoAdvance\":true,\"generalMonths\":6,\"specialMonths\":6,\"excessChildMonths\":5}}}").bind ESTax.largeFamilyParts == some (120000, 85000)
#guard (hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":45,\"wages\":30000}],\"children\":[{\"age\":25},{\"age\":10},{\"age\":8}],\"esArt81bisLargeFamily\":{\"soleClaimantNoAdvance\":true,\"generalMonths\":6,\"specialMonths\":6,\"excessChildMonths\":5}}}").bind ESTax.largeFamilyParts == none
#guard (hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":45,\"wages\":30000}],\"children\":[{\"age\":24},{\"age\":10},{\"age\":8}],\"esArt81bisLargeFamily\":{\"soleClaimantNoAdvance\":true,\"generalMonths\":7,\"specialMonths\":6,\"excessChildMonths\":5}}}").bind ESTax.largeFamilyParts == none
-- provenance: statute (LIRPF art. 81.1 «hasta en 1.200 euros anuales por cada hijo menor de tres años», .3 «proporcional al número de meses»; RIRPF art. 60 «su situación el último día de cada mes»: a child turning three has at most 11 months). 2026: child aged 3 with 11 months kept, with 12 dropped; child aged 4 dropped; 7 months: 1,200 x 7 / 12 = 700 EUR = 70,000 cents; working, 2 under three, one declared with 5 months: 5 + 12 = 17 months, 1,200 x 17 / 12 = 1,700 EUR = 170,000 cents
#guard ((hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":35,\"wages\":30000}],\"children\":[{\"age\":3,\"esArt81OrdinaryQualifyingMonths\":11},{\"age\":3,\"esArt81OrdinaryQualifyingMonths\":12},{\"age\":2,\"esArt81OrdinaryQualifyingMonths\":12},{\"age\":4,\"esArt81OrdinaryQualifyingMonths\":5}]}}").map fun c => ESTax.maternityCalendar c (adultJ "{\"age\":35}")) == some [(3, 11), (2, 12)]
-- provenance: statute (LIRPF art. 81.3 «proporcional al número de meses»: at most 12 months a year). Child aged 2 declared with 13 months is dropped; with 12 kept: [(2, 12)]
#guard ((hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":35,\"wages\":30000}],\"children\":[{\"age\":2,\"esArt81OrdinaryQualifyingMonths\":13},{\"age\":1,\"esArt81OrdinaryQualifyingMonths\":12}]}}").map fun c => ESTax.maternityCalendar c (adultJ "{\"age\":35}")) == some [(1, 12)]
#guard ESTax.modernMaternity 0 false [(2, 7)] == 70000
#guard ESTax.modernMaternity 2 true [(1, 5)] == 170000
-- provenance: statute (LIRPF art. 82.1.2.ª «los hijos menores»; 83.2 «Si uno de ellos presenta declaración individual, los restantes deberán utilizar el mismo régimen»). A filed member aged 17 counts, aged 18 does not; unmarried parents aged 18 with a child aged 17: both may file with the child ([1, 2]); a parent aged 17 or a child aged 18: none
#guard (hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000}],\"children\":[{\"age\":17,\"esFamilyUnitMemberFilesIndividually\":true}]}}").map ESTax.familyMemberFiledIndividually == some true
#guard (hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000}],\"children\":[{\"age\":18,\"esFamilyUnitMemberFilesIndividually\":true}]}}").map ESTax.familyMemberFiledIndividually == some false
#guard (hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"married\":false,\"adults\":[{\"age\":18,\"wages\":20000},{\"age\":18,\"wages\":10000}],\"children\":[{\"age\":17}]}}").map ESTax.cohabitingJointParents == some [1, 2]
#guard (hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"married\":false,\"adults\":[{\"age\":17,\"wages\":20000},{\"age\":18,\"wages\":10000}],\"children\":[{\"age\":16}]}}").map ESTax.cohabitingJointParents == some []
#guard (hh "{\"id\":\"t\",\"year\":2026,\"household\":{\"id\":\"t\",\"year\":2026,\"married\":false,\"adults\":[{\"age\":18,\"wages\":20000},{\"age\":18,\"wages\":10000}],\"children\":[{\"age\":18}]}}").map ESTax.cohabitingJointParents == some []
end ESTax.B11
-- B11 2026 figures: end
