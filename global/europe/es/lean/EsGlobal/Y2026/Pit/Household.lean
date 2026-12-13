import EsGlobal.Y2026.Pit.Assess
import ESTax.Household
import TaxKernel.Keys

-- Copied from the vendored 1.x `ESTax/Household.lean` by y2026/tools/pit_copy.py (namespace ESTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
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

namespace ESTax26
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

def rawAdults (c : HouseholdLine) : List Json :=
  match c.raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => a.toList
  | _ => []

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
  let employerPlans := (List.range n).map fun index => ESTax.employerPlanCents c.year (ra.getD index Json.null)
  let wages := (fld "wages").zipWith (· + ·) employerPlans
  let sscWages := (List.range n).map fun i =>
    let adult := ra.getD i Json.null
    match ESTax.cashPayShortfallCents? c.year adult with
    | some shortfall =>
        if shortfall > 0 then some (wages.getD i 0 + shortfall + ESTax.companyCarBenefitCents adult) else none
    | none => none
  { ages, wages, employerPlans, pensions := fld "pension", selfEmp := fld "selfEmployment", -- LIRPF art. 17.1(e): «contribuciones o aportaciones satisfechas por los promotores».
    hoursPerWeek := hours, contributionGroup := groups, fullYearFullTime := full, sscWages,
    workContributionsPaid := ra.map (ESTax.paidWorkContributions c.year),
    familyContributions := ra.map ESTax.workerFamilyContributions,
    declaredFamilyParts := ESTax.largeFamilyParts c,
    ownedDividends := (c.raw.getObjValAs? (List Int) "_esRoutedOwnedDividendsCents").toOption.getD [],
    savings := centsField c.raw "interest" + centsField c.raw "dividends" + centsField c.raw "capitalGains",
    rental := rentalNet, pensionContrib := centsField c.raw "pensionContributions",
    charitable := centsField c.raw "charitable", married := c.married,
    hasNonresidentAdult := ra.any (fun adult => adult.getObjValD TaxKernel.K.«taxResident».name == Json.bool false),
    memberFiledIndividually := ESTax.familyMemberFiledIndividually c,
    singleParentMonths := (c.raw.getObjValAs? Nat "esArt81bisSingleParentMonths").toOption.bind
      (fun months => if months ≤ 12 then some months else none),
    confirmedMaternityMonths := ESTax.maternityCalendar c (ra.getD mother Json.null),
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

def HH.maternidadOf (h : HH) (i : Nat) : Int :=
  if i == h.mother then ESTax.modernMaternity h.under3 (h.worker i) h.confirmedMaternityMonths else 0 -- LIRPF art. 81.3.

/-! ## Madrid deductions (DLeg 1/2010 arts. 4, 14, 18) -/

def HH.biOf (h : HH) (i : Nat) : Int := (h.member i).biAlone
def HH.biSum (h : HH) : Int := sumL ((List.range h.n).map h.biOf)

def HH.fam2 (h : HH) (taxableSum : Int) : Bool := h.kids.length ≥ 2 && taxableSum ≤ h.yp.madFam2Lim

/-- Art. 4 for an individual return of adult `i` (prorated "por partes iguales" when both parents live with the
child); art. 18.1 limits. -/
def HH.nacInd (h : HH) (i : Nat) : Int :=
  let full := h.yp.madNacimiento * h.under3
  if h.biOf i ≤ h.yp.madLimInd && h.biSum ≤ h.yp.madLimUnidad then share h.n i full else 0

def HH.nacJoint (h : HH) (taxableSum : Int) : Int :=
  if taxableSum ≤ h.yp.madLimConj && h.biSum ≤ h.yp.madLimUnidad then -- Madrid DLeg 1/2010 art. 18.1
    h.yp.madNacimiento * h.under3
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

end ESTax26

-- B2 statute tests: begin (cents; expected values hand-computed from the BOE text quoted in Params.lean; not the model's output)
-- provenance: statute (LIRPF art. 63.1 1.º escala general estatal, rows as quoted in Params.lean: 0 0 9.5 / 12,450 1,182.75 12 / 20,200 2,112.75 15 / 35,200 4,362.75 18.5 / 60,000 8,950.75 22.5 / 300,000 62,950.75 24.5): tax in cents at each band start and 100 euros above it
#guard ESTax26.tableTax ESTax26.escalaEstatal 1245000 == 118275
#guard ESTax26.tableTax ESTax26.escalaEstatal 1255000 == 119475
#guard ESTax26.tableTax ESTax26.escalaEstatal 2020000 == 211275
#guard ESTax26.tableTax ESTax26.escalaEstatal 2030000 == 212775
#guard ESTax26.tableTax ESTax26.escalaEstatal 3520000 == 436275
#guard ESTax26.tableTax ESTax26.escalaEstatal 3530000 == 438125
#guard ESTax26.tableTax ESTax26.escalaEstatal 6000000 == 895075
#guard ESTax26.tableTax ESTax26.escalaEstatal 6010000 == 897325
#guard ESTax26.tableTax ESTax26.escalaEstatal 30000000 == 6295075
#guard ESTax26.tableTax ESTax26.escalaEstatal 30010000 == 6297525
-- provenance: statute (DLeg 1/2010 (Madrid) art. 1 escala autonómica, rows as quoted in Params.lean: 0 0 8.5 / 13,362.22 1,135.79 10.7 / 19,004.63 1,739.53 12.8 / 35,425.68 3,841.42 17.4 / 57,320.4 7,651.1 20.5): tax in cents at each band start and 100 euros above it
#guard ESTax26.tableTax ESTax26.escalaMadrid 1336222 == 113579
#guard ESTax26.tableTax ESTax26.escalaMadrid 1346222 == 114649
#guard ESTax26.tableTax ESTax26.escalaMadrid 1900463 == 173953
#guard ESTax26.tableTax ESTax26.escalaMadrid 1910463 == 175233
#guard ESTax26.tableTax ESTax26.escalaMadrid 3542568 == 384142
#guard ESTax26.tableTax ESTax26.escalaMadrid 3552568 == 385882
#guard ESTax26.tableTax ESTax26.escalaMadrid 5732040 == 765110
#guard ESTax26.tableTax ESTax26.escalaMadrid 5742040 == 767160
-- provenance: statute (LIRPF art. 66.1 1.º escala del ahorro (from 1-1-2025), rows as quoted in Params.lean: 0 0 9.5 / 6,000 570 10.5 / 50,000 5,190 11.5 / 200,000 22,440 13.5 / 300,000 35,940 15): tax in cents at each band start and 100 euros above it
#guard ESTax26.tableTax ESTax26.escalaAhorroEstatal 600000 == 57000
#guard ESTax26.tableTax ESTax26.escalaAhorroEstatal 610000 == 58050
#guard ESTax26.tableTax ESTax26.escalaAhorroEstatal 5000000 == 519000
#guard ESTax26.tableTax ESTax26.escalaAhorroEstatal 5010000 == 520150
#guard ESTax26.tableTax ESTax26.escalaAhorroEstatal 20000000 == 2244000
#guard ESTax26.tableTax ESTax26.escalaAhorroEstatal 20010000 == 2245350
#guard ESTax26.tableTax ESTax26.escalaAhorroEstatal 30000000 == 3594000
#guard ESTax26.tableTax ESTax26.escalaAhorroEstatal 30010000 == 3595500
-- provenance: statute (LIRPF art. 57: mínimo del contribuyente 5.550 euros, aumentado en 1.150 euros si es mayor de 65 años y en 1.400 euros más si es mayor de 75; art. 58: 2.400 / 2.700 / 4.000 / 4.500 euros por el primer a cuarto y siguientes descendientes, más 2.800 euros por cada uno menor de tres años, quoted): ages 40 / 70 / 80; one to five children (the fifth aged 2)
#guard ESTax26.minPersonal 40 == 555000
#guard ESTax26.minPersonal 70 == 670000
#guard ESTax26.minPersonal 80 == 810000
#guard ESTax26.minDescTotal ESTax26.minDesc ESTax26.minDescMenor3 [10] == 240000
#guard ESTax26.minDescTotal ESTax26.minDesc ESTax26.minDescMenor3 [10, 8] == 510000
#guard ESTax26.minDescTotal ESTax26.minDesc ESTax26.minDescMenor3 [10, 8, 6] == 910000
#guard ESTax26.minDescTotal ESTax26.minDesc ESTax26.minDescMenor3 [10, 8, 6, 4] == 1360000
#guard ESTax26.minDescTotal ESTax26.minDesc ESTax26.minDescMenor3 [10, 8, 6, 4, 2] == 2090000
-- B2 statute tests: end

-- B7 statute tests: begin (euro cents, 2026; expected values from the anchored Madrid amounts (EsGlobal/Anchors.lean); not the model's output)
/- Comunidad de Madrid DLeg 1/2010 art. 2 (Ley 13/2023), 2026: mínimo del contribuyente 5.956,65 euros, increased by
   1.234,26 "cuando el contribuyente tenga una edad superior a 65 años" and by 1.502,58 more above 75: age 65 -> 5.956,65;
   66 -> 7.190,91; 75 -> 7.190,91; 76 -> 8.693,49. -/
-- provenance: statute (Madrid DLeg 1/2010 art. 2, via anchor anchor_ESTax26_minPersonalMad)
#guard [65, 66, 75, 76].map ESTax26.minPersonalMad == [595665, 719091, 719091, 869349]
-- B7 statute tests: end

-- O2C tests (13 Dec 2026): pins of literal sites in the 2026 household reader. Expected values worked by hand.
private def o2cLine (s : String) : TaxKernel.HouseholdLine :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.parseCanon j with | .ok c => c | .error _ => default
  | .error _ => default
private def o2cNum (s : String) : Lean.JsonNumber :=
  match Lean.Json.parse s with | .ok (.num n) => n | _ => 0
/- Half-up cents of a JSON euro amount: 12.345 = 12345 x 10^-3; (2*100*12345 + 1000) / 2000 = 2470000/2000 = 1235;
   12.344 -> (2468800 + 1000)/2000 = 1234 (integer division); 7 -> 700. -/
-- provenance: property (euro amounts are read to the cent, half up)
#guard [o2cNum "12.345", o2cNum "12.344", o2cNum "7"].map ESTax26.numCents == [1235, 1234, 700]
/- Contribution groups run 1 to 11 (Orden PJC/297/2026 art. 3, «Grupo de cotización» 1 ... 11): 0 and 12 are refused,
   1 and 11 kept. -/
-- provenance: statute (Orden PJC/297/2026 art. 3 table of grupos de cotización 1-11)
#guard ["{\"g\":0}", "{\"g\":1}", "{\"g\":11}", "{\"g\":12}"].map
    (fun s => match Lean.Json.parse s with | .ok j => ESTax26.optionalGroupField j "g" | _ => some 99) == [none, some 1, some 11, none]
/- Rental reduction (LIRPF art. 23.2: «se reducirá en un 60 por ciento» when the input states pct 60): net rent
   10.000,37 € = 1.000.037 cents; 60 % = 600.022,2 -> 600.022 (half up); remainder 1.000.037 - 600.022 = 400.015.
   One adult, so his rental share is the whole. -/
-- provenance: statute (LIRPF art. 23.2, reduction percentage supplied as input)
#guard (ESTax26.toHH (o2cLine "{\"id\":\"o2c1\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000}],\"rentalIncome\":10000.37,\"rentalReductionPct\":60}")).rental == 400015
/- Descendants counted under 25 (LIRPF art. 58.1 «menores de veinticinco años»); minors under 18 (art. 84.2.4.º /
   tributación conjunta monoparental «hijos menores»): ages 25, 24, 18, 17 -> kids [24, 18, 17], minors 1 (only 17 is under 18). -/
-- provenance: statute (LIRPF art. 58.1; art. 82.1.2.º / 84.2.4.º «hijos menores»)
#guard (let h := ESTax26.toHH (o2cLine "{\"id\":\"o2c2\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000}],\"children\":[{\"age\":25},{\"age\":24},{\"age\":18},{\"age\":17}]}"); (h.kids, h.minors)) == ([24, 18, 17], 1)
/- Art. 81 bis.1(c), .2: one unmarried parent with two children, «hasta 1.200 euros anuales» prorated «de forma
   proporcional al número de meses»: 7 months -> 1.200 x 7 / 12 = 700 € = 70.000 cents; months absent -> 12 -> 120.000;
   13 is not a month count (input refused, the twelve-month estimate stands) -> 120.000; 12 -> 120.000. -/
-- provenance: statute (LIRPF art. 81 bis.1 c) and .2)
#guard ["7", "13", "12"].map (fun m => (ESTax26.toHH (o2cLine ("{\"id\":\"o2c3\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000}],\"children\":[{\"age\":10},{\"age\":8}],\"esArt81bisSingleParentMonths\":" ++ m ++ "}"))).famNumParts) == [(70000, 0), (120000, 0), (120000, 0)]
#guard (ESTax26.toHH (o2cLine "{\"id\":\"o2c4\",\"year\":2026,\"adults\":[{\"age\":40,\"wages\":30000}],\"children\":[{\"age\":10},{\"age\":8}]}")).famNumParts == (120000, 0)
/- Madrid mínimo personal for 2026 through the year record (DLeg 1/2010 art. 2 a) 5.956,65, b) +1.234,26 «superior a 65
   años», +1.502,58 «superior a 75 años»): 65 -> 5.956,65; 66 -> 7.190,91; 75 -> 7.190,91; 76 -> 8.693,49. -/
-- provenance: statute (Madrid DLeg 1/2010 art. 2 a), b); yp2026 carries the yp2025 Madrid amounts)
#guard [65, 66, 75, 76].map (ESTax26.minPersonalMadY (ESTax26.ypFor 2026)) == [595665, 719091, 719091, 869349]
