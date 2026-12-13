import AdTax.Params
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Andorra 2025: IRPF (10 % with a 24 000 € personal minimum and a 50 % bonus up to 40 000 €), CASS contributions

Unit: the individual (each obligat tributari); a spouse with no income lets the other use up to 40 000 € (art. 35.1;
when the spouse has some general income, any transfer is limited so the two applied personal reductions do not
exceed 40 000 €: art. 35.1 third paragraph, redacció Llei 42/2014 art. 3; both 2025 and 2026). For2025/2026 child reductions are shared equally among entitled parents, including those unable to use a share (art35.3).
Work income: gross pay less the employee's CASS contributions and 3 % other expenses (max 2 500 €) (art. 13).
Savings income forms the savings base, less 3 000 € per taxpayer (art. 37), at 10 %. For2025/2026,
global interest/dividend records use actual recipients and art5(j)/23 classification; unassigned household
aggregates retain the existing equal-share convention.
Tax: 10 % of each base (art. 41-42), less the bonus of art. 46 on the general base, not below 0 (art. 47).
-/

namespace AdTax
open TaxKernel

/-- Employee CASS: general branch (art. 100.1 as replaced by Llei 2/2016 DF 6a: 3 %; `old`: Llei 18/2014's 2 %) +
retirement branch 3,5 %. -/
def cass (old : Bool) (w : Int) : Int :=
  if w ≤ 0 then 0 else divR .halfUp (w * ((if old then cassGeneral2014 else cassGeneral) + cassRetirement)) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cass false 40000 = 2600 ∧ cass true 40000 = 2200

def workNet (old : Bool) (w : Int) : Int :=
  if w ≤ 0 then 0 else pos (w - cass old w - min otherExpCap (divR .halfUp (w * otherExpRate) BP))

def tenPct (x : Int) : Int := divR .halfUp (pos x * rate) BP

structure Person where
  general : Int
  reductions : Int
  quota : Int
  bonus : Int
  savingsTax : Int
  tax : Int

/-- Quota, bonus and savings tax are computed in cents (the euro amounts of arts. 41-47 carry cents; no rounding rule
in the law) and the household's tax is rounded half-up to the euro once, at the end (round 2 fix of FINDINGS F4). -/
def tenPctC (x : Int) : Int := divR .halfUp (pos x * 100 * rate) BP

def person (general reductions savings : Int) (minimum : Int := personalMin) (savingsExtraC : Int := 0) : Person :=
  let quotaC := tenPctC (general - reductions)
  let bonusC := min (bonusCap * 100) (divR .halfUp (pos (general - minimum) * 100 * rate * bonusShare) (BP * BP))
  let stC := divR .halfUp (pos ((savings - savingsMin) * 100 + savingsExtraC) * rate) BP
  { general, reductions, quota := divR .halfUp quotaC 100, bonus := divR .halfUp bonusC 100,
    savingsTax := divR .halfUp stC 100, tax := pos (quotaC - bonusC) + stC }

/-- Llei 5/2014 art. 35.1 (Llei 42/2014 art. 3): "sense que l'import conjunt de la reducció
 aplicable per tots dos cònjuges ... pugui excedir ... 40.000 euros". The recipient already has
 the applicable personal minimum; the other spouse uses its own general income first.
 National rule, 2025/2026; official enactment and source hash in owners/AD/FIXES.md. -/
def spouseTransfer (otherGeneral : Int) (minimum : Int := personalMin) : Int :=
  pos (couplePersonalMin - minimum - pos otherGeneral)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard spouseTransfer 0 == 16000
#guard spouseTransfer 10000 == 6000
#guard spouseTransfer 16000 == 0
#guard spouseTransfer 24000 == 0

/-- National IRPF35(2)-(3), Llei5/2025 art79(3),2025/2026:
"1.000 euros per cada descendent"; equal shares among legally entitled claimants, even if a share cannot be used.
Household children are ordinary cohabiting direct descendants with no undeclared income; the extra facts below
state exceptions, disability, other claimants and actual annual income. Official guide Renda2025 pp26-27
publishes 17,367.96 euros as the 2025 annual income ceiling (Decret 4/2025, BOPA 6, 16 Jan 2025: 1,447.33 EUR/mo * 12).
For 2026, the annual statutory minimum wage ceiling is 18,564.00 euros (Decret 8/2026, BOPA 3, 14 Jan 2026: 1,525.33 EUR/mo from 1 Jan 2026;
Decret 253/2026, BOPA 77, 8 Jul 2026: 1,568.67 EUR/mo from 1 Jul 2026; 6 * 1,525.33 + 6 * 1,568.67 = 18,564.00 EUR).
Source URL/hash and all conditions: owners/AD/FAMILY_REVIEW.md. -/
def familyCurrent (c : HouseholdLine) : Bool := c.year == 2025 || c.year == 2026

/-- IRPF35(1)/46, Llei42/2014arts3/5, unchanged2025/2026:
"s'incrementa a30.000euros ... situacio d'incapacitat". The same personal amount
is used for art46; spouse/family additions do not enlarge the bonus reduction.
Adult adConavaDisability means competent CONAVA recognition, not disability age
or a generic impairment percentage. Full-calendar resident input convention.
Sources/conditions and independent2025guide example3: owners/AD/DISABILITY_REVIEW.md. -/
def personalMinimum (c : HouseholdLine) (i : Nat) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if familyCurrent c && TaxKernel.K.«adConavaDisability».bool j && TaxKernel.K.«taxResident».bool j true
  then 30000 else personalMin


def childAnnualCents (j : Lean.Json) : Int :=
  TaxKernel.K.«adAnnualIncomeCents».int j
    (100 * TaxKernel.K.«adAnnualIncome».int j (TaxKernel.K.«childEarnings».int j + TaxKernel.K.«childInvestmentIncome».int j))

/-- Llei 5/2014 IRPF art. 35(2)(a)-(d) (amended by Llei 5/2025 art. 79(3)): annual dependent-income ceiling
equals the annual statutory minimum wage ("no percebi rendes anuals superiors al salari mínim interprofessional").
- 2025: Decret 4/2025 (BOPA 6, 16 Jan 2025): 1,447.33 EUR/mo * 12 = 17,367.96 EUR (1736796 cents).
- 2026: Decret 8/2026 (BOPA 3, 14 Jan 2026: 1,525.33 EUR/mo from 1 Jan 2026) and Decret 253/2026
  (BOPA 77, 8 Jul 2026: 1,568.67 EUR/mo from 1 Jul 2026): 6 * 1,525.33 + 6 * 1,568.67 = 18,564.00 EUR
  (1856400 cents). -/
def dependentIncomeCeilingCents (year : Nat) : Int :=
  if year == 2025 then 1736796 else if year == 2026 then 1856400 else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dependentIncomeCeilingCents 2025 == 1736796
#guard dependentIncomeCeilingCents 2026 == 1856400

/-- IRPF7/35(3): only entitled resident taxpayers share a family reduction.
The government2025guide p27 gives the resident parent the whole reduction when
its other parent is nonresident. The stated external count already includes only
legally entitled taxpayers. Ordinary household parents remain resident by default. -/
def familyEntitledHere (c : HouseholdLine) (selected i : Nat) : Bool :=
  (selected == 0 || selected == i + 1) &&
    boolField ((TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null) "taxResident" true

def familyEntitledInside (c : HouseholdLine) (selected : Nat) : Nat :=
  (c.adults.zipIdx.filter fun (_,i) => familyEntitledHere c selected i).length

def familyReduction (c : HouseholdLine) (i : Nat) : Int :=
  sumInts (c.children.zipIdx.map fun (child, index) =>
    let j := (TaxKernel.K.«children».arr c.raw).getD index Lean.Json.null
    let disability := TaxKernel.K.«adConavaDisability».bool j
    let relationship := !(TaxKernel.K.«adLivesSeparately».bool j && TaxKernel.K.«adNotDependent».bool j) && !TaxKernel.K.«adAffinityOnly».bool j
    let incomeCents := childAnnualCents j
    let incomeOk := decide (incomeCents ≤ dependentIncomeCeilingCents c.year)
    let selected := TaxKernel.K.«adClaimantAdult».nat j
    let inside := familyEntitledInside c selected
    let claimants := inside + TaxKernel.K.«adOtherEntitledClaimants».nat j
    let thisClaimant := familyEntitledHere c selected i
    let annualAmount : Int := if disability then 1500 else 1000
    let days : Int := if TaxKernel.K.«adChildDiedDuringYear».bool j then min 365 (pos (TaxKernel.K.«adDaysBeforeDeath».int j)) else 365
    let amount := divR .halfUp (annualAmount * days) 365
    if (decide (child.age < childAge) || disability) && relationship && incomeOk && thisClaimant && decide (0 < claimants)
    then divR .halfUp amount (Int.ofNat claimants) else 0)

def familyUnknown (c : HouseholdLine) : List String :=
  if !familyCurrent c then [] else
  let js := TaxKernel.K.«children».arr c.raw
  (if js.any (fun j => TaxKernel.K.«adChildDiedDuringYear».bool j && decide (TaxKernel.K.«adDaysBeforeDeath».int j ≤ 0)) then
    ["IRPF art36(2): eligible days before child death not supplied; that child reduction is not computed"] else []) ++
  (if js.any (fun j => decide (c.adults.length < TaxKernel.K.«adClaimantAdult».nat j)) then
    ["IRPF art35: child claimant adult index is outside this household"] else [])

/-- IRPF35(2)(d), Llei5/2025art79(3): "un maxim de300euros per les matricules
... formacions d'ensenyament superior", descendantunder25 andqualifyingannualincome.
The300cap is shared equally by entitled payers, not multiplied by parent count.
Formal higher-education enrolment fees are supplied separately from generic school
spending; both2025/2026, full-calendarperiod. Sources and complete conditions:
owners/AD/TUITION_REVIEW.md. Recogniseddisability does not waive the age test in(d). -/
def tuitionFeesKnown (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adHigherEducationFees».name with
  | .error _ => true
  | .ok (.num n) => decide (n.mantissa >= 0 ∧ n.mantissa % ((10 : Int) ^ n.exponent) = 0)
  | _ => false

def tuitionSelected (j : Lean.Json) : Nat := TaxKernel.K.«adTuitionClaimantAdult».nat j (TaxKernel.K.«adClaimantAdult».nat j)
def tuitionExternal (j : Lean.Json) : Nat := TaxKernel.K.«adTuitionOtherEntitledClaimants».nat j (TaxKernel.K.«adOtherEntitledClaimants».nat j)

def tuitionReduction (c : HouseholdLine) (i : Nat) : Int :=
  if !familyCurrent c then 0 else
  sumInts (c.children.zipIdx.map fun (child,index) =>
    let j := (TaxKernel.K.«children».arr c.raw).getD index Lean.Json.null
    let fees := min 300 (pos (TaxKernel.K.«adHigherEducationFees».int j))
    let selected := tuitionSelected j
    let claimants := familyEntitledInside c selected + tuitionExternal j
    let relationship := !(TaxKernel.K.«adLivesSeparately».bool j && TaxKernel.K.«adNotDependent».bool j) && !TaxKernel.K.«adAffinityOnly».bool j
    let incomeOk := decide (childAnnualCents j ≤ dependentIncomeCeilingCents c.year)
    if child.age < 25 && relationship && incomeOk && tuitionFeesKnown j &&
       !TaxKernel.K.«adTuitionUnresolved».bool j && !TaxKernel.K.«adChildDiedDuringYear».bool j &&
       familyEntitledHere c selected i && claimants > 0
    then divR .halfUp fees (Int.ofNat claimants) else 0)

def tuitionUnknown (c : HouseholdLine) : List String :=
  if !familyCurrent c then [] else
  let js := TaxKernel.K.«children».arr c.raw
  (if TaxKernel.K.«tuitionPaid».int c.raw > 0 then
    ["IRPF35(2)(d): aggregate school/university spending does not identify qualified descendant enrolment fees and payers; only separately stated child fees are computed"] else []) ++
  (if js.any (fun j => !tuitionFeesKnown j || TaxKernel.K.«adTuitionUnresolved».bool j) then
    ["IRPF35(2)(d): malformed, fractional, negative or unresolved higher-education fees are not computed"] else []) ++
  (if js.any (fun j => TaxKernel.K.«adHigherEducationFees».int j > 0 && TaxKernel.K.«adChildDiedDuringYear».bool j) then
    ["IRPF35/36: tuition relief in a descendant-death period is not computed"] else []) ++
  (if js.any (fun j => tuitionSelected j > c.adults.length) then
    ["IRPF35(2)(d): tuition claimant index outside household; no represented claimant receives that share"] else []) ++
  (if !c.children.isEmpty && (TaxKernel.K.«adults».arr c.raw).any (fun j => !TaxKernel.K.«taxResident».bool j true) then
    ["IRPF7/35: nonresident parents excluded from family and tuition entitlements; separate IRNR taxation is not computed by this correction"] else [])

/-- IRPF35(2)(b)/(c),35(3), Llei5/2025art79(3),2025/2026:
"1.000euros per cada ascendent ... major de65anys"; sameamountforlegalguardianship
or fostercare. "coeficient d'1,5" requires CONAVA/COVASS; anascendantnotassessed
before65 needsrecogniseddependency. Completefacts/quotes/versionhashes:
owners/AD/RELATIVES_REVIEW.md. Actualincome andrepresentedlegalclaimants are required;
a spouse is not presumed entitled to a partner's parent. -/
def relativeKind (j : Lean.Json) : String :=
  match j.getObjVal? TaxKernel.K.«kind».name with
  | .ok (.str value) => value
  | _ => ""

def relativeWhole (j : Lean.Json) (k : String) (nonnegative : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.num n) => decide (n.mantissa % ((10 : Int) ^ n.exponent) = 0) && (!nonnegative || n.mantissa >= 0)
  | _ => false

def relativeIncomeKnown (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adAnnualIncomeCents».name with
  | .error _ => relativeWhole j "adAnnualIncome"
  | _ => relativeWhole j "adAnnualIncomeCents"

def relativeIncomeCents (j : Lean.Json) : Int := TaxKernel.K.«adAnnualIncomeCents».int j (100 * TaxKernel.K.«adAnnualIncome».int j)

def relativeSelected (c : HouseholdLine) (j : Lean.Json) : Option Nat :=
  match j.getObjVal? TaxKernel.K.«adRelativeClaimantAdult».name with
  | .error _ => if c.adults.length == 1 then some 1 else none
  | _ =>
    let sel := TaxKernel.K.«adRelativeClaimantAdult».nat j
    if relativeWhole j "adRelativeClaimantAdult" true && sel <= c.adults.length then some sel else none

def relativeExternalKnown (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adOtherEntitledClaimants».name with
  | .error _ => true
  | _ => relativeWhole j "adOtherEntitledClaimants" true

def relativeEnhanced (j : Lean.Json) : Bool :=
  TaxKernel.K.«adCovassDependency».bool j ||
    (TaxKernel.K.«adConavaDisability».bool j &&
      (relativeKind j != "ascendant" || TaxKernel.K.«adConavaBefore65».bool j ||
        (relativeWhole j "age" true && TaxKernel.K.«age».int j < 65)))

def relativeKnown (c : HouseholdLine) (j : Lean.Json) : Bool :=
  ["ascendant", "tutored", "foster"].contains (relativeKind j) &&
  relativeIncomeKnown j && (relativeSelected c j).isSome && relativeExternalKnown j &&
  !TaxKernel.K.«adDependentPeriodUnresolved».bool j &&
  (relativeKind j != "ascendant" || relativeEnhanced j || relativeWhole j "age" true)

def relativeReduction (c : HouseholdLine) (i : Nat) : Int :=
  if !familyCurrent c then 0 else
  sumInts ((TaxKernel.K.«adDependentRelatives».arr c.raw).toList.map fun j =>
    let enhanced := relativeEnhanced j
    let ageOk := relativeKind j != "ascendant" || enhanced || TaxKernel.K.«age».int j > 65
    let relation := !(TaxKernel.K.«adLivesSeparately».bool j && TaxKernel.K.«adNotDependent».bool j) &&
      (relativeKind j != "ascendant" || !TaxKernel.K.«adAffinityOnly».bool j)
    let incomeOk := decide (relativeIncomeCents j <= dependentIncomeCeilingCents c.year)
    let selected := (relativeSelected c j).getD 0
    let claimants := familyEntitledInside c selected + TaxKernel.K.«adOtherEntitledClaimants».nat j
    if relativeKnown c j && ageOk && relation && incomeOk && familyEntitledHere c selected i && claimants > 0
    then divR .halfUp (if enhanced then 1500 else 1000) (Int.ofNat claimants) else 0)

def relativesUnknown (c : HouseholdLine) : List String :=
  if !familyCurrent c then [] else
  (match c.raw.getObjVal? TaxKernel.K.«adDependentRelatives».name with
   | .error _ => []
   | .ok (.arr _) => []
   | _ => ["IRPF35 dependent-relative list is malformed; reductions not computed"]) ++
  ((TaxKernel.K.«adDependentRelatives».arr c.raw).toList.zipIdx.flatMap fun (j,k) =>
    (if !relativeKnown c j then [s!"IRPF35 dependent relative {k+1}: relationship class, income, age/recognition, claimant allocation or period facts unresolved; reduction not computed"] else []) ++
    (if relativeKind j == "ascendant" && TaxKernel.K.«adConavaDisability».bool j && !relativeEnhanced j then
      [s!"IRPF35 dependent relative {k+1}: enhancement requires CONAVA assessment before65 or recognised COVASS dependency; only any ordinary age-qualified amount is computed"] else []))

/-- IRPF38(1)-(4), Llei5/2025art79(4), Llei5/2023art39, 2025/2026:
"50% de les quantitats satisfetes ... per a l'adquisicio"; "5.000 euros anuals".
Actual payments per taxpayer, qualified main home and co-acquired annexes. Census
within twelve months; prior exempt reinvested gain restricts the new home's base.
Sources, original words, versions and input conditions: owners/AD/HOME_INVESTMENT_REVIEW.md. -/
def homeValueKnown (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | _ => relativeWhole j k true

def homeKnown (j : Lean.Json) : Bool :=
  ["adHomeAcquisitionPaid", "adHomeReinvestmentExemptGain", "adHomePriorInvestment"].all (homeValueKnown j) &&
  (TaxKernel.K.«adHomeReinvestmentExemptGain».int j <= 0 || relativeWhole j "adHomePriorInvestment" true) &&
  !TaxKernel.K.«adHomeConditionsUnresolved».bool j

def homeActive (j : Lean.Json) : Bool :=
  TaxKernel.K.«adHomeAcquisitionPaid».int j != 0 || TaxKernel.K.«adHomeReinvestmentExemptGain».int j != 0 ||
  !(["adHomeAcquisitionPaid", "adHomeReinvestmentExemptGain", "adHomePriorInvestment"].all (homeValueKnown j))

def homeReduction (c : HouseholdLine) (i : Nat) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if !familyCurrent c || !homeKnown j || !TaxKernel.K.«taxResident».bool j true ||
    TaxKernel.K.«adHomeUseIneligible».bool j || TaxKernel.K.«adHomeCensusRequirementFailed».bool j then 0 else
  let unconsumed := pos (TaxKernel.K.«adHomeReinvestmentExemptGain».int j - TaxKernel.K.«adHomePriorInvestment».int j)
  let eligible := pos (TaxKernel.K.«adHomeAcquisitionPaid».int j - unconsumed)
  min 5000 (divR .halfUp eligible 2)

def homeUnknown (c : HouseholdLine) : List String :=
  if !familyCurrent c then [] else
  (if ["homeLoanInterest", "mortgageInterest", "ownHomeMortgageInterest"].any (fun k => intField c.raw k > 0) then
    ["IRPF38 aggregate home-loan interest does not resolve acquisition class and actual payer facts; only supplied per-adult acquisition costs are computed, without adding the aggregate again"] else []) ++
  ((TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (j,i) =>
    if !homeActive j then [] else
    (if !homeKnown j then [s!"IRPF38 adult {i+1}: current payment, exempt-gain history or acquisition/period facts unresolved; home reduction not computed"] else []) ++
    (if TaxKernel.K.«adHomeCensusRequirementFailed».bool j then
      [s!"IRPF38 adult {i+1}: census deadline failed; current home reduction excluded, prior reduction and interest recapture not computed"] else []) ++
    (if TaxKernel.K.«adHomeUseIneligible».bool j then
      [s!"IRPF38 adult {i+1}: declared costs do not meet main-home acquisition conditions; home reduction excluded"] else []) ++
    (if !TaxKernel.K.«taxResident».bool j true then
      [s!"IRPF38 adult {i+1}: nonresident income assessment outside this IRPF reduction"] else []))

/-- IRPF39(2), Llei5/2023art40, national2025/2026:
"pensions compensatories satisfetes a favor del conjuge i les anualitats per aliments,
a excepcio de les satisfetes als fills". Actual legally required payments under
civil law, judgment or court-approved/notarised agreement. No pension-plan cap
applies to these payments; article33 limits use to remaining positive general base.
Sources/conditions: owners/AD/MAINTENANCE_REVIEW.md. Recipient income is separate. -/
def maintenanceValuesKnown (j : Lean.Json) : Bool :=
  ["adSpouseCompensationPaid", "adNonChildMaintenancePaid", "adChildMaintenancePaid"].all (homeValueKnown j)

def maintenanceActive (j : Lean.Json) : Bool :=
  !maintenanceValuesKnown j ||
  ["adSpouseCompensationPaid", "adNonChildMaintenancePaid", "adChildMaintenancePaid"].any (fun k => intField j k != 0)

def maintenanceReduction (c : HouseholdLine) (i : Nat) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if !familyCurrent c || !maintenanceValuesKnown j || !TaxKernel.K.«taxResident».bool j true ||
    TaxKernel.K.«adMaintenancePaymentIneligible».bool j || TaxKernel.K.«adMaintenanceConditionsUnresolved».bool j then 0 else
  TaxKernel.K.«adSpouseCompensationPaid».int j + TaxKernel.K.«adNonChildMaintenancePaid».int j

def maintenanceUnknown (c : HouseholdLine) : List String :=
  if !familyCurrent c then [] else
  ((TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (j,i) =>
    if !maintenanceActive j then [] else
    (if !maintenanceValuesKnown j || TaxKernel.K.«adMaintenanceConditionsUnresolved».bool j then
      [s!"IRPF39(2) adult {i+1}: maintenance amount, legal relationship or period facts unresolved; payment reduction not computed"] else []) ++
    (if TaxKernel.K.«adChildMaintenancePaid».int j > 0 then
      [s!"IRPF39(2) adult {i+1}: payments to the taxpayer's own children are excluded from the reduction, regardless of age"] else []) ++
    (if TaxKernel.K.«adMaintenancePaymentIneligible».bool j then
      [s!"IRPF39(2) adult {i+1}: declared payment fails the required civil/judicial/agreement conditions; reduction excluded"] else []) ++
    (if !TaxKernel.K.«taxResident».bool j true then
      [s!"IRPF39(2) adult {i+1}: nonresident income assessment outside this IRPF payment reduction"] else []))

/-- IRPF12(2)(b)/13(2)(b),2025/2026: "pensions compensatories percebudes
pels conjuges" are work income, excluded from the3% other-expense allowance.
Only the country global route creates this internal per-recipient projection from
actual income records; exempt legal maintenance remains in gross cash resources.
Sources/conditions: owners/AD/RECEIPTS_REVIEW.md. -/
def receiptWorkNet (c : HouseholdLine) (i : Nat) : Int :=
  if !familyCurrent c then 0 else
  intField ((TaxKernel.K.«_adReceiptWork».arr c.raw).getD i Lean.Json.null) "amount"

/-- National IRPF12(2)(c)-(e),13(2), DA4/DA5: ordinary pensions enter general income;
no 3% employment-expense allowance applies. Llei42/2014 arts1,7,8, effective2015;
unchanged for2025/2026. Original-language provisions, source dates/hashes and scope:
owners/AD/PENSION_REVIEW.md. A declared capital deduction is the legally allocable
amount for this payment, not the entire contribution pool on each annuity payment. -/
def pensionClass (j : Lean.Json) : String :=
  match j.getObjVal? TaxKernel.K.«adPensionClass».name with
  | .ok (.str value) => value
  | _ => "ordinary"

def pensionKnown (j : Lean.Json) : Bool :=
  ["ordinary", "cassRetirement", "cassLifetimeWidow", "publicDisability", "andorranPublicWidow",
   "andorranPublicOrphan"].contains (pensionClass j)

def pensionExempt (j : Lean.Json) : Bool :=
  ["publicDisability", "andorranPublicWidow", "andorranPublicOrphan", "cassLifetimeWidow"].contains (pensionClass j)

/-- CASS205(3): an actual retirement-pension beneficiary contributes on eligible
wages only to the general branch. Age alone is insufficient. Full-year status or
explicit eligible-period wages; a declared suspension excludes this treatment.
Sources/conditions: owners/AD/RETIREE_REVIEW.md, both2025/2026. -/
def retiredWages (c : HouseholdLine) (i : Nat) (wages : Int) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if !(c.year == 2025 || c.year == 2026) || TaxKernel.K.«adCassRetirementSuspended».bool j then 0 else
  let entitled := pensionClass j == "cassRetirement" || TaxKernel.K.«adCassRetirementBeneficiary».bool j
  min (pos wages) (pos (TaxKernel.K.«adCassRetiredWages».int j (if entitled then pos wages else 0)))

/-- Llei 17/2008 CASS art. 205(3): active retirement-pension beneficiary contributes only to the general
branch (10 % for self-employed, no 12 % retirement-branch contribution) unless suspended. -/
def isCassRetirementBeneficiary (c : HouseholdLine) (i : Nat) : Bool :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  (c.year == 2025 || c.year == 2026) && !TaxKernel.K.«adCassRetirementSuspended».bool j &&
    (pensionClass j == "cassRetirement" || TaxKernel.K.«adCassRetirementBeneficiary».bool j)

def cassFor (c : HouseholdLine) (i : Nat) (wages : Int) : Int :=
  let retired := retiredWages c i wages
  cass ((c.bool? "adCassGeneral2014").getD false) (wages - retired) + divR .halfUp (retired * 3) 100

/-- IRPF12(1)(h), Llei42/2014 art1: "de forma irrevocable i des del moment inicial".
Ordinary employerPensionContribution is additional employer-funded complementary
retirement provision, vested and qualifying under Regulation596/2023 art18.
Exception status describes different actual rights/product facts. CASS98(2)(a)
excludes this retirement-plan funding from the salary contribution base.
National2025/2026; sources/conditions: owners/AD/EMPLOYER_PENSION_REVIEW.md. -/
def employerPensionStatus (j : Lean.Json) : String :=
  match j.getObjVal? TaxKernel.K.«adEmployerPensionStatus».name with
  | .error _ | .ok .null => "ordinary"
  | .ok (.str s) => s
  | _ => "unresolved"

def employerPensionActive (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«employerPensionContribution».name with
  | .error _ | .ok .null => false
  | _ => !relativeWhole j "employerPensionContribution" true || TaxKernel.K.«employerPensionContribution».int j != 0

def employerPensionKnown (j : Lean.Json) : Bool :=
  let resident := match j.getObjVal? TaxKernel.K.«taxResident».name with
    | .error _ => true
    | .ok (.bool b) => b
    | _ => false
  resident && relativeWhole j "employerPensionContribution" true &&
    ["ordinary", "unvested", "vestedNonqualifying"].contains (employerPensionStatus j)

def employerPensionIncome (c : HouseholdLine) (i : Nat) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if familyCurrent c && employerPensionKnown j && employerPensionStatus j != "unvested"
  then TaxKernel.K.«employerPensionContribution».int j else 0

def employerPensionEligible (c : HouseholdLine) (i : Nat) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if employerPensionStatus j == "ordinary" then employerPensionIncome c i else 0

def employerPensionUnknown (c : HouseholdLine) : List String :=
  if !familyCurrent c then
    if (TaxKernel.K.«adults».arr c.raw).any (fun j => TaxKernel.K.«employerPensionContribution».int j != 0) then
      ["IRPF arts12(1)(h)/39: additional employer pension contributions require income/social treatment; not included in this personal-contribution reduction"] else []
  else (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.flatMap fun (j,i) =>
    if !employerPensionActive j then [] else
    if !employerPensionKnown j then
      [s!"IRPF employer pension adult {i+1}: amount, resident status or retirement-plan rights unresolved; this contribution's income and reduction not computed"]
    else if employerPensionStatus j == "unvested" then
      [s!"IRPF employer pension adult {i+1}: no irrevocable rights from inception; no current12(1)(h) income or39 reduction; later vesting/payment is not computed"]
    else if employerPensionStatus j == "vestedNonqualifying" then
      [s!"IRPF employer pension adult {i+1}: vested retirement contribution is work income; declared nonqualifying Regulation18 instrument receives no39 reduction"]
    else []

def workNetFor (c : HouseholdLine) (i : Nat) (wages : Int) : Int :=
  -- IRPF13(2)(b) does not exclude12(1)(h): wages and vested employer
  -- contributions share "un 3 per cent ... fins a un maxim de 2.500 euros".
  let salary := pos wages
  let gross := salary + employerPensionIncome c i
  if gross <= 0 then 0 else pos (gross - cassFor c i salary - min otherExpCap (divR .halfUp (gross * otherExpRate) BP))

/-- CASS106: retirement or lifetime widow pension, beneficiary3% of gross;
the agency's7% is not a charge borne by this beneficiary. National2025/2026. -/
def pensionSocial (c : HouseholdLine) (i : Nat) (pension : Int) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if (c.year == 2025 || c.year == 2026) && ["cassRetirement", "cassLifetimeWidow"].contains (pensionClass j)
  then divR .halfUp (pos pension * 3) 100 else 0

def pensionNet (c : HouseholdLine) (i : Nat) (pension : Int) : Int :=
  if !(c.year == 2025 || c.year == 2026) then 0 else
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if !pensionKnown j || pensionExempt j || TaxKernel.K.«adPensionBasisUnresolved».bool j then 0 else
  let gross := pos pension
  if pensionClass j == "cassRetirement" then
    -- DA5: at least fifteen completed contribution years at retirement; pre2015 fractions round up;
    -- one percent per pre2015 year, at most thirty percent. History is supplied in months.
    let months := pos (TaxKernel.K.«adCassMonthsBefore2015».int j)
    let years := min 30 ((months + 11) / 12)
    let relief := if TaxKernel.K.«adCassMonthsAtRetirement».int j >= 180 then divR .halfUp (gross * years) 100 else 0
    -- CASS106: "un 3% que assumeix la persona beneficiària"; deductible under IRPF13(2)(a).
    pos (gross - relief - pensionSocial c i gross)
  else
    pos (gross - pos (TaxKernel.K.«adPensionCapitalDeduction».int j) - pos (TaxKernel.K.«adPensionPublicSocialPaid».int j))

def pensionUnknown (c : HouseholdLine) : List String :=
  if !(c.year == 2025 || c.year == 2026) then
    if c.adults.any (fun a => a.pension != 0) then ["pension: this rule year is not modelled"] else []
  else c.adults.zipIdx.flatMap fun (a, i) =>
    if a.pension == 0 then [] else
    let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
    (if !pensionKnown j then ["IRPF art12: declared pension class is not modelled; pension income not computed"] else []) ++
    (if TaxKernel.K.«adPensionBasisUnresolved».bool j then ["IRPF art12(3)/DA4: pension basis unresolved; pension income not computed"] else []) ++
    (if pensionClass j == "cassRetirement" && TaxKernel.K.«adCassMonthsBefore2015».int j > 0 && TaxKernel.K.«adCassMonthsAtRetirement».int j <= 0 then
      ["IRPF DA5: total contribution history at retirement missing; pre2015 reduction not computed"] else [])

/-- IRPF4(3)(a),9(2)(b),21(1),31: net property income belongs in general income.
The canonical rentalIncome is already net; no second expense percentage is applied.
National2025/2026. Shared household rent defaults to equal beneficial shares; declared
owner or unequal shares take precedence. Quotes/year evidence: owners/AD/RENTAL_REVIEW.md. -/
def rentalAllocationOk (c : HouseholdLine) : Bool :=
  let owner := TaxKernel.K.«adRentalOwnerAdult».int c.raw
  let share := TaxKernel.K.«adRentalFirstShareBp».int c.raw (if c.adults.length == 2 then 5000 else 10000)
  decide (0 <= owner ∧ owner <= Int.ofNat c.adults.length ∧ 0 <= share ∧ share <= 10000) &&
    !TaxKernel.K.«adRentalBasisUnresolved».bool c.raw

def rentalFor (c : HouseholdLine) (i : Nat) : Int :=
  if !familyCurrent c || !rentalAllocationOk c then 0 else
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if !TaxKernel.K.«taxResident».bool j true then 0 else
  let owner := TaxKernel.K.«adRentalOwnerAdult».int c.raw
  if owner > 0 then if owner == Int.ofNat (i + 1) then c.rentalIncome else 0
  else if c.adults.length != 2 then c.rentalIncome
  else
    let share := TaxKernel.K.«adRentalFirstShareBp».int c.raw 5000
    let first := divR .halfUp (c.rentalIncome * share) 10000
    if i == 0 then first else c.rentalIncome - first

def rentalUnknown (c : HouseholdLine) : List String :=
  if c.rentalIncome == 0 then [] else
  if !familyCurrent c then ["rentalIncome: this rule year is not modelled"] else
  (if !rentalAllocationOk c then ["IRPF arts9/21: net rental basis or ownership allocation unresolved; rental income not computed"] else []) ++
  (if (TaxKernel.K.«adults».arr c.raw).any (fun j => !TaxKernel.K.«taxResident».bool j true) then
    ["IRPF art7: resident general-income treatment not applied to a declared nonresident's rental share; IRNR rental liability not computed"] else []) ++
  (if c.rentalIncome < 0 then ["IRPF art31: current-period net rental loss included; unused general losses carried to other periods are not tracked"] else [])

/-- IRPF39(1), replaced by Llei42/2014 art4: "30 per 100 ... rendiments nets
del treball i ... activitats econòmiques"; "5.000 euros anuals". Regulation596/2023
art18 defines the qualifying ordinary pension-plan class. Actual personal payments
are the canonical household aggregate, attributed to adult1 unless an amount for
adult2 is stated. No deduction from CASS or the savings base. Both2025/2026;
source/conditions and uncomputed employer treatment: owners/AD/CONTRIBUTIONS_REVIEW.md. -/
def contributionAllocationOk (c : HouseholdLine) : Bool :=
  let second := TaxKernel.K.«adPensionContributionsSecond».int c.raw
  decide (0 <= c.pensionContributions ∧ 0 <= second ∧ second <= c.pensionContributions) &&
    (second == 0 || c.adults.length == 2)

def personalContribution (c : HouseholdLine) (i : Nat) : Int :=
  if !familyCurrent c || !contributionAllocationOk c then 0 else
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if TaxKernel.K.«adPensionInstrumentIneligible».bool j || !TaxKernel.K.«taxResident».bool j true then 0 else
  let second := TaxKernel.K.«adPensionContributionsSecond».int c.raw
  if i == 0 then c.pensionContributions - second else second

def contributionReduction (c : HouseholdLine) (i : Nat) : Int :=
  let a := c.adults.getD i {}
  let earned := pos (workNetFor c i a.wages + a.selfEmployment + pensionNet c i a.pension + receiptWorkNet c i)
  -- Integer-euro interface: truncate fractional cap, never exceed statutory thirty percent.
  -- IRPF39(1): "tant ... el mateix obligat tributari com ... les empreses".
  min (personalContribution c i + employerPensionEligible c i) (min 5000 (earned * 30 / 100))

def contributionUnknown (c : HouseholdLine) : List String :=
  (if c.pensionContributions == 0 then [] else
    if !familyCurrent c then ["pensionContributions: this rule year is not modelled"] else
    (if !contributionAllocationOk c then ["IRPF art39: personal contribution allocation invalid; reduction not computed"] else []) ++
    (if (TaxKernel.K.«adults».arr c.raw).any (fun j => TaxKernel.K.«adPensionInstrumentIneligible».bool j) then
      ["IRPF Regulation art18: declared nonqualifying pension instrument excluded from reduction"] else []) ++
    (if (TaxKernel.K.«adults».arr c.raw).any (fun j => !TaxKernel.K.«taxResident».bool j true) then
      ["IRPF arts7/39: resident pension contribution reduction not applied to declared nonresident"] else [])) ++
  employerPensionUnknown c

/-- IRPF47, replaced by Llei5/2023art42: "quotes de tributació satisfetes ...
impost comunal sobre els rendiments arrendataris ... radicació d'activitats ...
corresponents a rendes ... que s'hagin integrat en la base". Inputs are this person's
eligible paid Andorran communal taxes tied to income included in this year's IRPF.
National credit,2025/2026; no municipal rate inferred. IRPF45: after bonus, nonrefundable.
No incoming carry-forward history; unused current credit is reported in cents.
Sources/conditions: owners/AD/MUNICIPAL_CREDIT_REVIEW.md. -/
def rentalCreditAllocationOk (c : HouseholdLine) (i : Nat) : Bool :=
  let owner := TaxKernel.K.«adRentalOwnerAdult».int c.raw
  let share := TaxKernel.K.«adRentalFirstShareBp».int c.raw 5000
  rentalAllocationOk c &&
    (if owner > 0 then owner == Int.ofNat (i + 1)
     else if c.adults.length == 2 then if i == 0 then decide (share > 0) else decide (share < 10000)
     else true)

def internalCreditClaim (c : HouseholdLine) (i : Nat) : Int :=
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if !familyCurrent c || !TaxKernel.K.«taxResident».bool j true || TaxKernel.K.«adMunicipalCreditUnlinked».bool j then 0 else
    (if rentalCreditAllocationOk c i then pos (TaxKernel.K.«adMunicipalRentalTaxPaid».int j) else 0) +
      pos (TaxKernel.K.«adMunicipalBusinessTaxPaid».int j)

def internalCreditUnknown (c : HouseholdLine) : List String :=
  c.adults.zipIdx.flatMap fun (_, i) =>
    let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
    let anyClaim := TaxKernel.K.«adMunicipalRentalTaxPaid».int j != 0 || TaxKernel.K.«adMunicipalBusinessTaxPaid».int j != 0
    if !anyClaim then [] else
      (if !familyCurrent c then ["IRPF art47: municipal-tax credit for this rule year is not modelled"] else []) ++
      (if TaxKernel.K.«adMunicipalCreditUnlinked».bool j then
        ["IRPF art47: declared municipal payment is not eligible tax linked to income included in this base; credit not computed"] else []) ++
      (if TaxKernel.K.«adMunicipalRentalTaxPaid».int j > 0 && !rentalCreditAllocationOk c i then
        ["IRPF arts9/47: rental credit excluded because rental basis or recipient allocation is unresolved or belongs to another adult"] else []) ++
      (if !TaxKernel.K.«taxResident».bool j true then ["IRPF art47: resident internal credit not applied to declared nonresident"] else []) ++
      (if TaxKernel.K.«adMunicipalRentalTaxPaid».int j < 0 || TaxKernel.K.«adMunicipalBusinessTaxPaid».int j < 0 then
        ["IRPF art47: negative municipal payment excluded from credit"] else [])

/-- IRPF48bis, Llei5/2023art45 and Llei4/2025DF10/15, national2025/2026:
"fins a l'import de100euros en el seu conjunt ...90 per cent"; otherwise "20 per cent";
"no podrà excedir del10 per cent de la base de tributació". Source text spaces and
full eligibility conditions in owners/AD/CHARITY_REVIEW.md. Canonical charitable is
ordinary qualifying monetary gifts, attributed to adult1 except actual adult2 amount.
Declared ineligible gifts, missing certificates and nonmonetary values are excluded.
Primary law and official2025 guide control the rate; regulation11's conflicting10%
is recorded in the review. This computes current credit only, not incoming balances. -/
def donationAllocationOk (c : HouseholdLine) : Bool :=
  let second := TaxKernel.K.«adDonationsSecond».int c.raw
  decide (0 <= c.charitable ∧ 0 <= second ∧ second <= c.charitable) &&
    (second == 0 || c.adults.length == 2)

def donationFor (c : HouseholdLine) (i : Nat) : Int :=
  if !familyCurrent c || !donationAllocationOk c then 0 else
  let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
  if !TaxKernel.K.«taxResident».bool j true || TaxKernel.K.«adDonationIneligible».bool j ||
      TaxKernel.K.«adDonationCertificateMissing».bool j || TaxKernel.K.«adDonationNonmonetary».bool j then 0 else
  let second := TaxKernel.K.«adDonationsSecond».int c.raw
  if i == 0 then c.charitable - second else second

def donationBaseKnown (c : HouseholdLine) (general : Int) : Bool :=
  decide (0 <= general ∧ 0 <= c.interest ∧ 0 <= c.dividends ∧ 0 <= c.capitalGains)

def donationCreditC (c : HouseholdLine) (i : Nat) (general savings : Int) (savingsExtraC : Int := 0) : Int :=
  if !donationBaseKnown c general || savings * 100 + savingsExtraC < 0 then 0 else
  let gift := donationFor c i
  -- Monetary euro inputs give exact cents; base is before personal/family/pension/savings reductions.
  min (min gift 100 * 90 + pos (gift - 100) * 20) (divR .halfUp ((general + savings) * 100 + savingsExtraC) 10)

def donationUnknown (c : HouseholdLine) (gens : List Int) : List String :=
  if c.charitable == 0 && TaxKernel.K.«adDonationsSecond».int c.raw == 0 then [] else
  (if !familyCurrent c then ["IRPF art48bis: donation credit for this rule year is not modelled"] else []) ++
  (if !donationAllocationOk c then ["IRPF art48bis: invalid per-donor allocation; donation credit not computed"] else []) ++
  (c.adults.zipIdx.flatMap fun (_, i) =>
    let j := (TaxKernel.K.«adults».arr c.raw).getD i Lean.Json.null
    (if TaxKernel.K.«adDonationIneligible».bool j then ["IRPF art48bis(1): declared recipient or gift conditions fail; this donor's credit excluded"] else []) ++
    (if TaxKernel.K.«adDonationCertificateMissing».bool j then ["IRPF art48bis(5): required donation certificate missing; this donor's credit excluded"] else []) ++
    (if TaxKernel.K.«adDonationNonmonetary».bool j then ["IRPF art48bis(1)/(6)/(8): property, rights or use loans need valuation and disposal treatment; this donor's credit not computed"] else []) ++
    (if !TaxKernel.K.«taxResident».bool j true then ["IRPF arts7/48bis: resident donation credit not applied to declared nonresident"] else []) ++
    (if donationFor c i > 0 && !donationBaseKnown c (gens.getD i 0) then
      ["IRPF arts30/48bis: donation cap with negative income bases or unresolved savings losses not computed"] else []))

/-- IRPF9(2)(b),37,43: records belong to the actual holder; each taxpayer has
one3000 savings minimum. The global route supplies the original record totals and
per-adult taxable amounts after IRPF5(j). Keep cash amounts in HouseholdLine unchanged.
Unassigned household aggregates retain the existing equal-share convention.
National2025/2026; sources/conditions: owners/AD/SAVINGS_REVIEW.md. -/
def savingsRecordTotals (c : HouseholdLine) : Lean.Json :=
  if familyCurrent c then c.raw.getObjValD TaxKernel.K.«_adSavingsTotals».name else Lean.Json.null

def savingsFor (c : HouseholdLine) (i : Nat) : Int :=
  let t := savingsRecordTotals c
  let aggregate := pos (c.interest - TaxKernel.K.«interest».int t) + pos (c.dividends - TaxKernel.K.«dividends».int t) + pos c.capitalGains
  let own := if familyCurrent c then intField ((TaxKernel.K.«_adSavingsByAdult».arr c.raw).getD i Lean.Json.null) "amount" else 0
  (if c.adults.length == 2 then (if i == 0 then half1 aggregate else half2 aggregate) else aggregate) + own

/-- Property27bis coefficients produce exact cents from whole-euro statutory gains.
Additional9 surcharge is IRPF quota; existing current credits then apply to the quota.
Internal projection only, both2025/2026; PROPERTY_GAINS_REVIEW.md. -/
def propertyAmountC (c : HouseholdLine) (i : Nat) (key : String) : Int :=
  if familyCurrent c then intField ((TaxKernel.K.«_adPropertyGainsC».arr c.raw).getD i Lean.Json.null) key else 0

/-- Article22(3) insurance returns preserve percentage cents until final tax rounding.
The original received cash remains in global resources; INSURANCE_REVIEW.md. -/
def insuranceAmountC (c : HouseholdLine) (i : Nat) : Int :=
  if familyCurrent c then intField ((TaxKernel.K.«_adInsuranceSavingsC».arr c.raw).getD i Lean.Json.null) "amountC" else 0

def additionalSavingsC (c : HouseholdLine) (i : Nat) : Int := propertyAmountC c i "gainC" + insuranceAmountC c i

def allSavingsC (c : HouseholdLine) (i : Nat) : Int := savingsFor c i * 100 + additionalSavingsC c i

def out (c : HouseholdLine) : Out :=
  let as := c.adults
  -- IRPF31(1): "integrar i compensar entre si ... rendes ... activitats econòmiques".
  -- Canonical selfEmployment is legally determined net profit/loss; national2025/2026.
  -- Current losses stay with their taxpayer. Source/conditions: owners/AD/BUSINESS_LOSS_REVIEW.md.
  let gens := as.zipIdx.map fun (a, i) => workNetFor c i a.wages + (if familyCurrent c then a.selfEmployment else pos a.selfEmployment) + pensionNet c i a.pension + receiptWorkNet c i + rentalFor c i
  let n := as.length
  let kids : Int := c.childrenUnder childAge
  let earners := (gens.filter (· > 0)).length
  let red := fun (i : Nat) =>
    let own := gens.getD i 0
    let other := gens.getD (1 - i) 0
    let minimum := personalMinimum c i
    let transfer := if c.married && n == 2 && own > 0 then spouseTransfer other minimum else 0
    let kidRed := if familyCurrent c then familyReduction c i else if own ≤ 0 then 0 else if earners == 2 then (if i == 0 then half1 (kids * childReduction) else half2 (kids * childReduction)) else kids * childReduction
    let personal := minimum + transfer + kidRed + tuitionReduction c i + relativeReduction c i
    personal + min (pos (own - personal)) (homeReduction c i + contributionReduction c i + maintenanceReduction c i)
  let initialPs := (gens.zipIdx).map fun (g, i) =>
    let p := person g (red i) (savingsFor c i) (personalMinimum c i) (additionalSavingsC c i)
    { p with tax := p.tax + propertyAmountC c i "surchargeC" }
  let creditUsedC := sumInts (initialPs.zipIdx.map fun (p, i) => min p.tax (internalCreditClaim c i * 100))
  let creditUnusedC := sumInts (initialPs.zipIdx.map fun (p, i) => pos (internalCreditClaim c i * 100 - p.tax))
  let municipalPs := initialPs.zipIdx.map fun (p, i) => { p with tax := pos (p.tax - internalCreditClaim c i * 100) }
  let giftsC := municipalPs.zipIdx.map fun (p, i) =>
    donationCreditC c i p.general (savingsFor c i) (additionalSavingsC c i)
  let giftUsedC := sumInts (municipalPs.zipIdx.map fun (p, i) => min p.tax (giftsC.getD i 0))
  let giftUnusedC := sumInts (municipalPs.zipIdx.map fun (p, i) => pos (giftsC.getD i 0 - p.tax))
  let ps := municipalPs.zipIdx.map fun (p, i) => { p with tax := pos (p.tax - giftsC.getD i 0) }
  let tax := divR .halfUp (sumInts (ps.map (·.tax))) 100
  let unsup := (if familyCurrent c && (as.zipIdx).any (fun (_,i) => allSavingsC c i < 0) then
    ["IRPF art32: current negative savings bases remain with their taxpayer; inter-year loss balances are not tracked"] ++
    (if c.charitable != 0 then ["IRPF art48bis: donation cap with a negative recipient savings base is not computed"] else [])
    else []) ++ familyUnknown c ++ tuitionUnknown c ++ relativesUnknown c ++ homeUnknown c ++ maintenanceUnknown c ++ pensionUnknown c ++ internalCreditUnknown c ++
    (if creditUnusedC > 0 then ["IRPF art47(2): unused current municipal credit reported; carry-forward into the next three tax years is not automatically tracked"] else []) ++
    rentalUnknown c ++
    (if c.dividends - TaxKernel.K.«dividends».int (savingsRecordTotals c) != 0 then ["dividends: put in the savings base; the exemptions of art. 5 for some dividends were not checked"] else []) ++
    (if c.year != 2026 && c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as net income of an activity (arts. 14-17); CASS for the self-employed not modelled"] else []) ++
    (if c.year == 2026 && c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as net income of an activity (arts. 14-17); 2026 CASS self-employed contributions use the statutory 100 % default base of 2,672.52 EUR/mo (Decret 28/2026; Llei 17/2008 art. 101(6)); prior-year income/turnover bands (25 %-137.5 %, art. 101(2)) are not modelled without a declaration"] else []) ++
    (if familyCurrent c && c.adults.any (fun a => a.selfEmployment < 0) then
      ["IRPF art31: current net activity loss included; unused general losses carried to other periods are not tracked"] else []) ++
    contributionUnknown c ++ donationUnknown c gens ++
    (if giftUnusedC > 0 then ["IRPF art48bis(4): unused current donation credit reported; carry-forward into the next three tax years is not automatically tracked"] else [])
  Out.make c "AD" "EUR" tax (employeeSocial := sumInts (as.zipIdx.map fun (a, i) => cassFor c i a.wages))
    (detail := (let contributed := sumInts (as.zipIdx.map fun (_,i) => employerPensionIncome c i)
      if contributed == 0 then [] else
        [Out.d "employerPensionWorkIncome" contributed,
         Out.d "employerPensionReductionEligible" (sumInts (as.zipIdx.map fun (_,i) => employerPensionEligible c i))]) ++
      (if (TaxKernel.K.«_adPropertyGainsC».arr c.raw).isEmpty then [] else
      [Out.d "propertyGainsCents" (sumInts (as.zipIdx.map fun (_,i) => propertyAmountC c i "gainC")),
       Out.d "propertySurchargeCents" (sumInts (as.zipIdx.map fun (_,i) => propertyAmountC c i "surchargeC"))]) ++
      (if (TaxKernel.K.«_adInsuranceSavingsC».arr c.raw).isEmpty then [] else
      [Out.d "insuranceSavingsCents" (sumInts (as.zipIdx.map fun (_,i) => insuranceAmountC c i))]) ++
      (if (TaxKernel.K.«_adSavingsByAdult».arr c.raw).isEmpty && (TaxKernel.K.«_adPropertyGainsC».arr c.raw).isEmpty && (TaxKernel.K.«_adInsuranceSavingsC».arr c.raw).isEmpty then [] else
      [Out.d "savingsIncomeBeforeMinimum" (divR .halfUp (sumInts (as.zipIdx.map fun (_,i) => allSavingsC c i)) 100)]) ++
      (if giftUsedC + giftUnusedC == 0 then [] else
      [Out.d "donationCreditUsedCents" giftUsedC, Out.d "donationCreditUnusedCents" giftUnusedC]) ++
      (if creditUsedC + creditUnusedC == 0 then [] else
      [Out.d "internalMunicipalCreditUsedCents" creditUsedC, Out.d "internalMunicipalCreditUnusedCents" creditUnusedC]) ++ (let due := sumInts (as.zipIdx.map fun (a, i) => pensionSocial c i a.pension); if due == 0 then [] else [Out.d "pensionSocial" due]) ++ [Out.d "taxableIncome" (sumInts (ps.map fun p => pos (p.general - p.reductions))),
                Out.d "quotaGeneral" (sumInts (ps.map (·.quota))), Out.d "bonusArt46" (sumInts (ps.map (·.bonus))),
                Out.d "savingsTax" (sumInts (ps.map (·.savingsTax))),
                Out.dStr "note" ("IRPF Llei 5/2014: 10 % above 24 000 € (40 000 € with a spouse without income), 50 % bonus up to 800 €; CASS 3 % + 3,5 % (Llei 17/2008 arts. 100, 103 as replaced by Llei 2/2016 DF 6a and Llei 18/2014 art. 29)" ++ (if (as.zipIdx).any (fun (_, i) => personalMinimum c i == 30000) then "; recognised CONAVA adult: personal minimum and art46 bonus base use30000; spouse-transfer cap remains40000" else ""))])
    (unsupported := unsup)

def country : Country :=
  { code := "AD", name := "Andorra (IRPF, CASS)", currency := "EUR", year := "2025", compute := out }

/-! O6C probe pins (13 Dec 2026), 2026 key. Texts: Llei 5/2014 IRPF as amended (Llei 42/2014, Llei 5/2023, Llei 5/2025),
portaljuridicandorra.ad/L2014005 (owners/AD/*_REVIEW.md list URL, date, sha256); CASS Llei 17/2008 arts. 106, 205.
Expected values are hand arithmetic from the quoted figures; households are parsed from literal JSON. -/
def o6cH (s : String) : HouseholdLine :=
  match (Lean.Json.parse s).toOption.bind (fun j => (parseCanon j).toOption) with
  | some h => h | none => default
def o6cDetail (c : HouseholdLine) (k : String) : Option String := ((out c).detail.lookup k).map (·.compress)

-- provenance: statute (IRPF 35.1 «s’incrementa a 30.000 euros quan l’obligat tributari es troba en situació d’incapacitat»)
#guard personalMinimum (o6cH r#"{"id":"a","year":2026,"adults":[{"adConavaDisability":true}]}"#) 0 == 30000
-- provenance: statute (IRPF 35.2(a) «1.000 euros per cada descendent que sigui menor de 25 anys»; coeficient 1,5 amb discapacitat: 1500; art. 36.2 prorrata per dies: 1000*100/365 = 273.97 -> 274; 1500*100/365 = 410.96 -> 411; days capped at 365: 1000)
#guard familyReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":10}]}"#) 0 == 1000
#guard familyReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":30,"adConavaDisability":true}]}"#) 0 == 1500
#guard familyReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":10,"adChildDiedDuringYear":true,"adDaysBeforeDeath":100}]}"#) 0 == 274
#guard familyReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":10,"adChildDiedDuringYear":true,"adDaysBeforeDeath":400}]}"#) 0 == 1000
#guard familyReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":10,"adConavaDisability":true,"adChildDiedDuringYear":true,"adDaysBeforeDeath":100}]}"#) 0 == 411
-- provenance: statute (IRPF 35.2 «no percebi rendes anuals superiors al salari mínim interprofessional»: 2026 SMI 18 564,00 EUR; 18564 qualifies, 18565 does not)
#guard familyReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":10,"adAnnualIncome":18564}]}"#) 0 == 1000
#guard familyReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":10,"adAnnualIncome":18565}]}"#) 0 == 0
-- provenance: statute (IRPF 35.2(d) «un màxim de 300 euros per les matrícules ... per cada descendent que sigui menor de 25 anys»: fees 450 -> 300; age 25 -> 0; 450.0 is the whole number 450)
#guard tuitionReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":20,"adHigherEducationFees":450}]}"#) 0 == 300
#guard tuitionReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":25,"adHigherEducationFees":450}]}"#) 0 == 0
#guard tuitionReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"children":[{"age":20,"adHigherEducationFees":450.0}]}"#) 0 == 300
-- provenance: statute (IRPF 35.2(b) «1.000 euros per cada ascendent que sigui major de 65 anys»; coeficient 1,5 «amb discapacitat o en situació de dependència» = 1500, ascendant disability valued before 65; shared equally by two entitled claimants: 1500/2 = 750; income ceiling SMI 2026 18 564 EUR)
#guard relativeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"adDependentRelatives":[{"kind":"ascendant","age":66,"adAnnualIncome":5000}]}"#) 0 == 1000
#guard relativeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"adDependentRelatives":[{"kind":"ascendant","age":65,"adAnnualIncome":5000}]}"#) 0 == 0
#guard relativeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"adDependentRelatives":[{"kind":"ascendant","age":66.0,"adAnnualIncome":5000}]}"#) 0 == 1000
#guard relativeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"adDependentRelatives":[{"kind":"ascendant","age":66,"adAnnualIncome":18564}]}"#) 0 == 1000
#guard relativeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"adDependentRelatives":[{"kind":"ascendant","age":70,"adAnnualIncome":5000,"adCovassDependency":true}]}"#) 0 == 1500
#guard relativeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"adDependentRelatives":[{"kind":"ascendant","age":64,"adAnnualIncome":5000,"adConavaDisability":true}]}"#) 0 == 1500
#guard relativeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{}],"adDependentRelatives":[{"kind":"ascendant","age":65,"adAnnualIncome":5000,"adConavaDisability":true}]}"#) 0 == 0
#guard relativeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{},{}],"adDependentRelatives":[{"kind":"ascendant","age":70,"adAnnualIncome":5000,"adCovassDependency":true,"adRelativeClaimantAdult":0}]}"#) 0 == 750
-- provenance: statute (IRPF 38 «un import equivalent al 50% de les quantitats satisfetes»; «5.000 euros anuals»: 7777/2 = 3888.5 -> 3889; 12345/2 = 6172.5 -> 5000)
#guard homeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{"adHomeAcquisitionPaid":7777}]}"#) 0 == 3889
#guard homeReduction (o6cH r#"{"id":"a","year":2026,"adults":[{"adHomeAcquisitionPaid":12345}]}"#) 0 == 5000
-- provenance: statute (CASS 205(3) retirement beneficiary «retenir-li el 3%»: 37777*3/100 = 1133.31 -> 1133)
#guard cassFor (o6cH r#"{"id":"a","year":2026,"adults":[{"wages":37777,"adCassRetirementBeneficiary":true}]}"#) 0 37777 == 1133
-- provenance: statute (CASS 106 «un 3% que assumeix la persona beneficiària»: 23457*3/100 = 703.71 -> 704)
#guard pensionSocial (o6cH r#"{"id":"a","year":2026,"adults":[{"pension":23457,"adPensionClass":"cassLifetimeWidow"}]}"#) 0 23457 == 704
-- provenance: statute (IRPF DA5 «l’1 per cent per cada any cotitzat abans» 2015, «les fraccions d’any s’elevaran a un any», max 30 %, «un període mínim de quinze anys» = 180 months; less CASS 106 3 % = 704.
-- 120 months: 10 % = 2345.7 -> 2346, 23457-2346-704 = 20407; 121 months: 11 % = 2580.27 -> 2580, net 20173; 400 months: 30 % = 7037.1 -> 7037, net 15716; 179 months at retirement: no relief, 23457-704 = 22753)
#guard pensionNet (o6cH r#"{"id":"a","year":2026,"adults":[{"pension":23457,"adPensionClass":"cassRetirement","adCassMonthsBefore2015":120,"adCassMonthsAtRetirement":180}]}"#) 0 23457 == 20407
#guard pensionNet (o6cH r#"{"id":"a","year":2026,"adults":[{"pension":23457,"adPensionClass":"cassRetirement","adCassMonthsBefore2015":121,"adCassMonthsAtRetirement":180}]}"#) 0 23457 == 20173
#guard pensionNet (o6cH r#"{"id":"a","year":2026,"adults":[{"pension":23457,"adPensionClass":"cassRetirement","adCassMonthsBefore2015":400,"adCassMonthsAtRetirement":400}]}"#) 0 23457 == 15716
#guard pensionNet (o6cH r#"{"id":"a","year":2026,"adults":[{"pension":23457,"adPensionClass":"cassRetirement","adCassMonthsBefore2015":121,"adCassMonthsAtRetirement":179}]}"#) 0 23457 == 22753
-- provenance: statute (IRPF 39.1 «El 30 per 100 de la suma dels rendiments nets del treball i de les activitats econòmiques», «5.000 euros anuals»: 30000*30 % = 9000 -> 5000; 12345*30/100 = 3703.5 -> 3703)
#guard contributionReduction (o6cH r#"{"id":"a","year":2026,"adults":[{"selfEmployment":30000}],"pensionContributions":9000}"#) 0 == 5000
#guard contributionReduction (o6cH r#"{"id":"a","year":2026,"adults":[{"selfEmployment":12345}],"pensionContributions":9000}"#) 0 == 3703
-- provenance: statute (IRPF arts. 9/21 rental income of co-owners in equal shares by default: 10001*5000/10000 = 5000.5 -> 5001 and 5000; sole adult 10001; a share above 10000 bp is invalid -> 0)
#guard rentalFor (o6cH r#"{"id":"a","year":2026,"adults":[{},{}],"rentalIncome":10001}"#) 0 == 5001
#guard rentalFor (o6cH r#"{"id":"a","year":2026,"adults":[{},{}],"rentalIncome":10001}"#) 1 == 5000
#guard rentalFor (o6cH r#"{"id":"a","year":2026,"adults":[{}],"rentalIncome":10001}"#) 0 == 10001
#guard rentalFor (o6cH r#"{"id":"a","year":2026,"adults":[{}],"rentalIncome":10001,"adRentalFirstShareBp":10001}"#) 0 == 0
-- provenance: statute (IRPF 47 credit for the communal rental tax of the adult with the rental share: first adult holds 10000 bp, second none -> 0; at 9999 bp the second holds a share -> 50)
#guard internalCreditClaim (o6cH r#"{"id":"a","year":2026,"adults":[{},{"adMunicipalRentalTaxPaid":50}],"rentalIncome":1000,"adRentalFirstShareBp":10000}"#) 1 == 0
#guard internalCreditClaim (o6cH r#"{"id":"a","year":2026,"adults":[{},{"adMunicipalRentalTaxPaid":50}],"rentalIncome":1000,"adRentalFirstShareBp":9999}"#) 1 == 50
-- provenance: statute (IRPF 48bis «fins a l'import de 100 euros en el seu conjunt ... el 90 per cent», otherwise «20 per cent», «no podrà excedir del 10 per cent de la base»; cents:
-- gift 250: 100*90 + 150*20 = 12000; base 1005 EUR: 100500/10 = 10050; base 999 EUR + 100 cents: 100000/10 = 10000)
#guard donationCreditC (o6cH r#"{"id":"a","year":2026,"adults":[{}],"charitable":250}"#) 0 100000 0 == 12000
#guard donationCreditC (o6cH r#"{"id":"a","year":2026,"adults":[{}],"charitable":250}"#) 0 1000 5 == 10050
#guard donationCreditC (o6cH r#"{"id":"a","year":2026,"adults":[{}],"charitable":250}"#) 0 1000 (-1) 100 == 10000
-- provenance: statute (IRPF 41-46: 10 % quota, bonus 50 % of the quota on the base above 24 000, max 800; savings 10 % above 3 000.
-- general 30001: quota 600.10 -> 600, bonus 300.05 -> 300; general 50001: quota 2600.10 -> 2600, bonus 800; savings 13456: 10456*10 % = 1045.60 -> 1046, 104560 cents)
#guard (person 30001 24000 0).quota == 600 && (person 30001 24000 0).bonus == 300
#guard (person 50001 24000 0).quota == 2600 && (person 50001 24000 0).bonus == 800
#guard (person 0 0 13456).savingsTax == 1046 && (person 0 0 13456).tax == 104560
-- provenance: statute (IRPF 37/42 savings 13457: (13457-3000)*10 % = 1045.70 -> 1046; art. 47 communal credit 100 EUR: 1045.70-100 = 945.70 -> 946, used 10000 cents; credit 2000 EUR: tax 0, unused 200000-104570 = 95430 cents)
#guard (out (o6cH r#"{"id":"a","year":2026,"adults":[{}],"_adSavingsByAdult":[{"amount":13457}]}"#)).incomeTax == 1046
#guard o6cDetail (o6cH r#"{"id":"a","year":2026,"adults":[{}],"_adSavingsByAdult":[{"amount":13457}]}"#) "savingsIncomeBeforeMinimum" == some "13457"
#guard (out (o6cH r#"{"id":"a","year":2026,"adults":[{"adMunicipalBusinessTaxPaid":100}],"_adSavingsByAdult":[{"amount":13457}]}"#)).incomeTax == 946
#guard o6cDetail (o6cH r#"{"id":"a","year":2026,"adults":[{"adMunicipalBusinessTaxPaid":100}],"_adSavingsByAdult":[{"amount":13457}]}"#) "internalMunicipalCreditUsedCents" == some "10000"
#guard (out (o6cH r#"{"id":"a","year":2026,"adults":[{"adMunicipalBusinessTaxPaid":2000}],"_adSavingsByAdult":[{"amount":13457}]}"#)).incomeTax == 0
#guard o6cDetail (o6cH r#"{"id":"a","year":2026,"adults":[{"adMunicipalBusinessTaxPaid":2000}],"_adSavingsByAdult":[{"amount":13457}]}"#) "internalMunicipalCreditUnusedCents" == some "95430"

end AdTax

