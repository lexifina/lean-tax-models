import AdTax.Params

/-!
# Andorra 2025: IRPF (10 % with a 24 000 € personal minimum and a 50 % bonus up to 40 000 €), CASS contributions

Unit: the individual (each obligat tributari); a spouse with no income lets the other use up to 40 000 € (art. 35.1;
when the spouse has some general income, any transfer is limited so the two applied personal reductions do not
exceed 40 000 €: art. 35.1 third paragraph, redacció Llei 42/2014 art. 3; both 2025 and 2026). For2025/2026 child reductions are shared equally among entitled parents, including those unable to use a share (art35.3).
Work income: gross pay less the employee's CASS contributions and 3 % other expenses (max 2 500 €) (art. 13).
Savings income (interest, dividends, capital gains) forms the savings base, less 3 000 € (art. 39), at 10 %; the
household's savings income is split equally between two adults (reading).
Tax: 10 % of each base (art. 41-42), less the bonus of art. 46 on the general base, not below 0 (art. 47).
-/

namespace AdTax
open TaxKernel

/-- Employee CASS: general branch (art. 100.1 as replaced by Llei 2/2016 DF 6a: 3 %; `old`: Llei 18/2014's 2 %) +
retirement branch 3,5 %. -/
def cass (old : Bool) (w : Int) : Int :=
  if w ≤ 0 then 0 else divR .halfUp (w * ((if old then cassGeneral2014 else cassGeneral) + cassRetirement)) BP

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

def person (general reductions savings : Int) : Person :=
  let quotaC := tenPctC (general - reductions)
  let bonusC := min (bonusCap * 100) (divR .halfUp (pos (general - personalMin) * 100 * rate * bonusShare) (BP * BP))
  let stC := tenPctC (savings - savingsMin)
  { general, reductions, quota := divR .halfUp quotaC 100, bonus := divR .halfUp bonusC 100,
    savingsTax := divR .halfUp stC 100, tax := pos (quotaC - bonusC) + stC }

/-- Llei 5/2014 art. 35.1 (Llei 42/2014 art. 3): "sense que l'import conjunt de la reducció
 aplicable per tots dos cònjuges ... pugui excedir ... 40.000 euros". The recipient already has
 24 000 euros; the other spouse uses its own general income against its personal minimum first.
 National rule, 2025/2026; official enactment and source hash in owners/AD/FIXES.md. -/
def spouseTransfer (otherGeneral : Int) : Int :=
  pos (couplePersonalMin - personalMin - pos otherGeneral)

#guard spouseTransfer 0 == 16000
#guard spouseTransfer 10000 == 6000
#guard spouseTransfer 16000 == 0
#guard spouseTransfer 24000 == 0

/-- National IRPF35(2)-(3), Llei5/2025 art79(3),2025/2026:
"1.000 euros per cada descendent"; equal shares among legally entitled claimants, even if a share cannot be used.
Household children are ordinary cohabiting direct descendants with no undeclared income; the extra facts below
state exceptions, disability, other claimants and actual annual income. Official guide Renda2025 pp26-27
publishes17367.96 euros as the2025 annual income ceiling. The2026 ceiling for positive income remains unread.
Source URL/hash and all conditions: owners/AD/FAMILY_REVIEW.md. -/
def familyCurrent (c : Canon) : Bool := c.year == 2025 || c.year == 2026

def childAnnualCents (j : Lean.Json) : Int :=
  intField j "adAnnualIncomeCents"
    (100 * intField j "adAnnualIncome" (intField j "childEarnings" + intField j "childInvestmentIncome"))

def familyReduction (c : Canon) (i : Nat) : Int :=
  sumInts (c.children.zipIdx.map fun (child, index) =>
    let j := (arrField c.raw "children").getD index Lean.Json.null
    let disability := boolField j "adConavaDisability"
    let relationship := !(boolField j "adLivesSeparately" && boolField j "adNotDependent") && !boolField j "adAffinityOnly"
    let incomeCents := childAnnualCents j
    let incomeOk := if c.year == 2025 then decide (incomeCents ≤ 1736796) else decide (incomeCents ≤ 0)
    let selected := natField j "adClaimantAdult"
    let inside := if selected == 0 then c.adults.length else if selected ≤ c.adults.length then 1 else 0
    let claimants := inside + natField j "adOtherEntitledClaimants"
    let thisClaimant := selected == 0 || selected == i + 1
    let annualAmount : Int := if disability then 1500 else 1000
    let days : Int := if boolField j "adChildDiedDuringYear" then min 365 (pos (intField j "adDaysBeforeDeath")) else 365
    let amount := divR .halfUp (annualAmount * days) 365
    if (decide (child.age < childAge) || disability) && relationship && incomeOk && thisClaimant && decide (0 < claimants)
    then divR .halfUp amount (Int.ofNat claimants) else 0)

def familyUnknown (c : Canon) : List String :=
  if !familyCurrent c then [] else
  let js := arrField c.raw "children"
  (if c.year == 2026 && js.any (fun j => decide (0 < childAnnualCents j)) then
    ["IRPF art35:2026 annual dependent-income ceiling not read; reductions for children with positive declared annual income are not computed"] else []) ++
  (if js.any (fun j => boolField j "adChildDiedDuringYear" && decide (intField j "adDaysBeforeDeath" ≤ 0)) then
    ["IRPF art36(2): eligible days before child death not supplied; that child reduction is not computed"] else []) ++
  (if js.any (fun j => decide (c.adults.length < natField j "adClaimantAdult")) then
    ["IRPF art35: child claimant adult index is outside this household"] else [])

/-- National IRPF12(2)(c)-(e),13(2), DA4/DA5: ordinary pensions enter general income;
no 3% employment-expense allowance applies. Llei42/2014 arts1,7,8, effective2015;
unchanged for2025/2026. Original-language provisions, source dates/hashes and scope:
A declared capital deduction is the legally allocable
amount for this payment, not the entire contribution pool on each annuity payment. -/
def pensionClass (j : Lean.Json) : String :=
  match j.getObjVal? "adPensionClass" with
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
def retiredWages (c : Canon) (i : Nat) (wages : Int) : Int :=
  let j := (arrField c.raw "adults").getD i Lean.Json.null
  if !(c.year == 2025 || c.year == 2026) || boolField j "adCassRetirementSuspended" then 0 else
  let entitled := pensionClass j == "cassRetirement" || boolField j "adCassRetirementBeneficiary"
  min (pos wages) (pos (intField j "adCassRetiredWages" (if entitled then pos wages else 0)))

def cassFor (c : Canon) (i : Nat) (wages : Int) : Int :=
  let retired := retiredWages c i wages
  cass ((c.bool? "adCassGeneral2014").getD false) (wages - retired) + divR .halfUp (retired * 3) 100

def workNetFor (c : Canon) (i : Nat) (wages : Int) : Int :=
  if wages <= 0 then 0 else pos (wages - cassFor c i wages - min otherExpCap (divR .halfUp (wages * otherExpRate) BP))

/-- CASS106: retirement or lifetime widow pension, beneficiary3% of gross;
the agency's7% is not a charge borne by this beneficiary. National2025/2026. -/
def pensionSocial (c : Canon) (i : Nat) (pension : Int) : Int :=
  let j := (arrField c.raw "adults").getD i Lean.Json.null
  if (c.year == 2025 || c.year == 2026) && ["cassRetirement", "cassLifetimeWidow"].contains (pensionClass j)
  then divR .halfUp (pos pension * 3) 100 else 0

def pensionNet (c : Canon) (i : Nat) (pension : Int) : Int :=
  if !(c.year == 2025 || c.year == 2026) then 0 else
  let j := (arrField c.raw "adults").getD i Lean.Json.null
  if !pensionKnown j || pensionExempt j || boolField j "adPensionBasisUnresolved" then 0 else
  let gross := pos pension
  if pensionClass j == "cassRetirement" then
    -- DA5: at least fifteen completed contribution years at retirement; pre2015 fractions round up;
    -- one percent per pre2015 year, at most thirty percent. History is supplied in months.
    let months := pos (intField j "adCassMonthsBefore2015")
    let years := min 30 ((months + 11) / 12)
    let relief := if intField j "adCassMonthsAtRetirement" >= 180 then divR .halfUp (gross * years) 100 else 0
    -- CASS106: "un 3% que assumeix la persona beneficiària"; deductible under IRPF13(2)(a).
    pos (gross - relief - pensionSocial c i gross)
  else
    pos (gross - pos (intField j "adPensionCapitalDeduction") - pos (intField j "adPensionPublicSocialPaid"))

def pensionUnknown (c : Canon) : List String :=
  if !(c.year == 2025 || c.year == 2026) then
    if c.adults.any (fun a => a.pension != 0) then ["pension: this rule year is not modelled"] else []
  else c.adults.zipIdx.flatMap fun (a, i) =>
    if a.pension == 0 then [] else
    let j := (arrField c.raw "adults").getD i Lean.Json.null
    (if !pensionKnown j then ["IRPF art12: declared pension class is not modelled; pension income not computed"] else []) ++
    (if boolField j "adPensionBasisUnresolved" then ["IRPF art12(3)/DA4: pension basis unresolved; pension income not computed"] else []) ++
    (if pensionClass j == "cassRetirement" && intField j "adCassMonthsBefore2015" > 0 && intField j "adCassMonthsAtRetirement" <= 0 then
      ["IRPF DA5: total contribution history at retirement missing; pre2015 reduction not computed"] else [])

/-- IRPF4(3)(a),9(2)(b),21(1),31: net property income belongs in general income.
The canonical rentalIncome is already net; no second expense percentage is applied.
National2025/2026. Shared household rent defaults to equal beneficial shares; declared
owner or unequal shares take precedence. Quotes/year evidence-/
def rentalAllocationOk (c : Canon) : Bool :=
  let owner := intField c.raw "adRentalOwnerAdult"
  let share := intField c.raw "adRentalFirstShareBp" (if c.adults.length == 2 then 5000 else 10000)
  decide (0 <= owner ∧ owner <= Int.ofNat c.adults.length ∧ 0 <= share ∧ share <= 10000) &&
    !boolField c.raw "adRentalBasisUnresolved"

def rentalFor (c : Canon) (i : Nat) : Int :=
  if !familyCurrent c || !rentalAllocationOk c then 0 else
  let j := (arrField c.raw "adults").getD i Lean.Json.null
  if !boolField j "taxResident" true then 0 else
  let owner := intField c.raw "adRentalOwnerAdult"
  if owner > 0 then if owner == Int.ofNat (i + 1) then c.rentalIncome else 0
  else if c.adults.length != 2 then c.rentalIncome
  else
    let share := intField c.raw "adRentalFirstShareBp" 5000
    let first := divR .halfUp (c.rentalIncome * share) 10000
    if i == 0 then first else c.rentalIncome - first

def rentalUnknown (c : Canon) : List String :=
  if c.rentalIncome == 0 then [] else
  if !familyCurrent c then ["rentalIncome: this rule year is not modelled"] else
  (if !rentalAllocationOk c then ["IRPF arts9/21: net rental basis or ownership allocation unresolved; rental income not computed"] else []) ++
  (if (arrField c.raw "adults").any (fun j => !boolField j "taxResident" true) then
    ["IRPF art7: resident general-income treatment not applied to a declared nonresident's rental share; IRNR rental liability not computed"] else []) ++
  (if c.rentalIncome < 0 then ["IRPF art31: current-period net rental loss included; unused general losses carried to other periods are not tracked"] else [])

/-- IRPF39(1), replaced by Llei42/2014 art4: "30 per 100 ... rendiments nets
del treball i ... activitats econòmiques"; "5.000 euros anuals". Regulation596/2023
art18 defines the qualifying ordinary pension-plan class. Actual personal payments
are the canonical household aggregate, attributed to adult1 unless an amount for
adult2 is stated. No deduction from CASS or the savings base. Both2025/2026;
source/conditions and uncomputed employer treatment: owners/AD/CONTRIBUTIONS_REVIEW.md. -/
def contributionAllocationOk (c : Canon) : Bool :=
  let second := intField c.raw "adPensionContributionsSecond"
  decide (0 <= c.pensionContributions ∧ 0 <= second ∧ second <= c.pensionContributions) &&
    (second == 0 || c.adults.length == 2)

def personalContribution (c : Canon) (i : Nat) : Int :=
  if !familyCurrent c || !contributionAllocationOk c then 0 else
  let j := (arrField c.raw "adults").getD i Lean.Json.null
  if boolField j "adPensionInstrumentIneligible" || !boolField j "taxResident" true then 0 else
  let second := intField c.raw "adPensionContributionsSecond"
  if i == 0 then c.pensionContributions - second else second

def contributionReduction (c : Canon) (i : Nat) : Int :=
  let a := c.adults.getD i {}
  let earned := pos (workNetFor c i a.wages + a.selfEmployment + pensionNet c i a.pension)
  -- Integer-euro interface: truncate fractional cap, never exceed statutory thirty percent.
  min (personalContribution c i) (min 5000 (earned * 30 / 100))

def contributionUnknown (c : Canon) : List String :=
  (if c.pensionContributions == 0 then [] else
    if !familyCurrent c then ["pensionContributions: this rule year is not modelled"] else
    (if !contributionAllocationOk c then ["IRPF art39: personal contribution allocation invalid; reduction not computed"] else []) ++
    (if (arrField c.raw "adults").any (fun j => boolField j "adPensionInstrumentIneligible") then
      ["IRPF Regulation art18: declared nonqualifying pension instrument excluded from reduction"] else []) ++
    (if (arrField c.raw "adults").any (fun j => !boolField j "taxResident" true) then
      ["IRPF arts7/39: resident pension contribution reduction not applied to declared nonresident"] else [])) ++
  (if (arrField c.raw "adults").any (fun j => intField j "employerPensionContribution" != 0) then
    ["IRPF arts12(1)(h)/39: additional employer pension contributions require income/social treatment; not included in this personal-contribution reduction"] else [])

/-- IRPF47, replaced by Llei5/2023art42: "quotes de tributació satisfetes ...
impost comunal sobre els rendiments arrendataris ... radicació d'activitats ...
corresponents a rendes ... que s'hagin integrat en la base". Inputs are this person's
eligible paid Andorran communal taxes tied to income included in this year's IRPF.
National credit,2025/2026; no municipal rate inferred. IRPF45: after bonus, nonrefundable.
No incoming carry-forward history; unused current credit is reported in cents.
Sources/conditions: owners/AD/MUNICIPAL_CREDIT_REVIEW.md. -/
def rentalCreditAllocationOk (c : Canon) (i : Nat) : Bool :=
  let owner := intField c.raw "adRentalOwnerAdult"
  let share := intField c.raw "adRentalFirstShareBp" 5000
  rentalAllocationOk c &&
    (if owner > 0 then owner == Int.ofNat (i + 1)
     else if c.adults.length == 2 then if i == 0 then decide (share > 0) else decide (share < 10000)
     else true)

def internalCreditClaim (c : Canon) (i : Nat) : Int :=
  let j := (arrField c.raw "adults").getD i Lean.Json.null
  if !familyCurrent c || !boolField j "taxResident" true || boolField j "adMunicipalCreditUnlinked" then 0 else
    (if rentalCreditAllocationOk c i then pos (intField j "adMunicipalRentalTaxPaid") else 0) +
      pos (intField j "adMunicipalBusinessTaxPaid")

def internalCreditUnknown (c : Canon) : List String :=
  c.adults.zipIdx.flatMap fun (_, i) =>
    let j := (arrField c.raw "adults").getD i Lean.Json.null
    let anyClaim := intField j "adMunicipalRentalTaxPaid" != 0 || intField j "adMunicipalBusinessTaxPaid" != 0
    if !anyClaim then [] else
      (if !familyCurrent c then ["IRPF art47: municipal-tax credit for this rule year is not modelled"] else []) ++
      (if boolField j "adMunicipalCreditUnlinked" then
        ["IRPF art47: declared municipal payment is not eligible tax linked to income included in this base; credit not computed"] else []) ++
      (if intField j "adMunicipalRentalTaxPaid" > 0 && !rentalCreditAllocationOk c i then
        ["IRPF arts9/47: rental credit excluded because rental basis or recipient allocation is unresolved or belongs to another adult"] else []) ++
      (if !boolField j "taxResident" true then ["IRPF art47: resident internal credit not applied to declared nonresident"] else []) ++
      (if intField j "adMunicipalRentalTaxPaid" < 0 || intField j "adMunicipalBusinessTaxPaid" < 0 then
        ["IRPF art47: negative municipal payment excluded from credit"] else [])

/-- IRPF48bis, Llei5/2023art45 and Llei4/2025DF10/15, national2025/2026:
"fins a l'import de100euros en el seu conjunt ...90 per cent"; otherwise "20 per cent";
"no podrà excedir del10 per cent de la base de tributació". Source text spaces and
full eligibility conditions in owners/AD/CHARITY_REVIEW.md. Canonical charitable is
ordinary qualifying monetary gifts, attributed to adult1 except actual adult2 amount.
Declared ineligible gifts, missing certificates and nonmonetary values are excluded.
Primary law and official2025 guide control the rate; regulation11's conflicting10%
is recorded in the review. This computes current credit only, not incoming balances. -/
def donationAllocationOk (c : Canon) : Bool :=
  let second := intField c.raw "adDonationsSecond"
  decide (0 <= c.charitable ∧ 0 <= second ∧ second <= c.charitable) &&
    (second == 0 || c.adults.length == 2)

def donationFor (c : Canon) (i : Nat) : Int :=
  if !familyCurrent c || !donationAllocationOk c then 0 else
  let j := (arrField c.raw "adults").getD i Lean.Json.null
  if !boolField j "taxResident" true || boolField j "adDonationIneligible" ||
      boolField j "adDonationCertificateMissing" || boolField j "adDonationNonmonetary" then 0 else
  let second := intField c.raw "adDonationsSecond"
  if i == 0 then c.charitable - second else second

def donationBaseKnown (c : Canon) (general : Int) : Bool :=
  decide (0 <= general ∧ 0 <= c.interest ∧ 0 <= c.dividends ∧ 0 <= c.capitalGains)

def donationCreditC (c : Canon) (i : Nat) (general savings : Int) : Int :=
  if !donationBaseKnown c general then 0 else
  let gift := donationFor c i
  -- Monetary euro inputs give exact cents; base is before personal/family/pension/savings reductions.
  min (min gift 100 * 90 + pos (gift - 100) * 20) ((general + savings) * 10)

def donationUnknown (c : Canon) (gens : List Int) : List String :=
  if c.charitable == 0 && intField c.raw "adDonationsSecond" == 0 then [] else
  (if !familyCurrent c then ["IRPF art48bis: donation credit for this rule year is not modelled"] else []) ++
  (if !donationAllocationOk c then ["IRPF art48bis: invalid per-donor allocation; donation credit not computed"] else []) ++
  (c.adults.zipIdx.flatMap fun (_, i) =>
    let j := (arrField c.raw "adults").getD i Lean.Json.null
    (if boolField j "adDonationIneligible" then ["IRPF art48bis(1): declared recipient or gift conditions fail; this donor's credit excluded"] else []) ++
    (if boolField j "adDonationCertificateMissing" then ["IRPF art48bis(5): required donation certificate missing; this donor's credit excluded"] else []) ++
    (if boolField j "adDonationNonmonetary" then ["IRPF art48bis(1)/(6)/(8): property, rights or use loans need valuation and disposal treatment; this donor's credit not computed"] else []) ++
    (if !boolField j "taxResident" true then ["IRPF arts7/48bis: resident donation credit not applied to declared nonresident"] else []) ++
    (if donationFor c i > 0 && !donationBaseKnown c (gens.getD i 0) then
      ["IRPF arts30/48bis: donation cap with negative income bases or unresolved savings losses not computed"] else []))

def out (c : Canon) : Out :=
  let as := c.adults
  -- IRPF31(1): "integrar i compensar entre si ... rendes ... activitats econòmiques".
  -- Canonical selfEmployment is legally determined net profit/loss; national2025/2026.
  -- Current losses stay with their taxpayer. Source/conditions: owners/AD/BUSINESS_LOSS_REVIEW.md.
  let gens := as.zipIdx.map fun (a, i) => workNetFor c i a.wages + (if familyCurrent c then a.selfEmployment else pos a.selfEmployment) + pensionNet c i a.pension + rentalFor c i
  let n := as.length
  let kids : Int := c.childrenUnder childAge
  let earners := (gens.filter (· > 0)).length
  let savings := pos c.interest + pos c.dividends + pos c.capitalGains
  let red := fun (i : Nat) =>
    let own := gens.getD i 0
    let other := gens.getD (1 - i) 0
    let transfer := if c.married && n == 2 && own > 0 then spouseTransfer other else 0
    let kidRed := if familyCurrent c then familyReduction c i else if own ≤ 0 then 0 else if earners == 2 then (if i == 0 then half1 (kids * childReduction) else half2 (kids * childReduction)) else kids * childReduction
    let personal := personalMin + transfer + kidRed
    personal + min (pos (own - personal)) (contributionReduction c i)
  let initialPs := (gens.zipIdx).map fun (g, i) =>
    person g (red i) (if n == 2 then (if i == 0 then half1 savings else half2 savings) else savings)
  let creditUsedC := sumInts (initialPs.zipIdx.map fun (p, i) => min p.tax (internalCreditClaim c i * 100))
  let creditUnusedC := sumInts (initialPs.zipIdx.map fun (p, i) => pos (internalCreditClaim c i * 100 - p.tax))
  let municipalPs := initialPs.zipIdx.map fun (p, i) => { p with tax := pos (p.tax - internalCreditClaim c i * 100) }
  let giftsC := municipalPs.zipIdx.map fun (p, i) =>
    donationCreditC c i p.general (if n == 2 then (if i == 0 then half1 savings else half2 savings) else savings)
  let giftUsedC := sumInts (municipalPs.zipIdx.map fun (p, i) => min p.tax (giftsC.getD i 0))
  let giftUnusedC := sumInts (municipalPs.zipIdx.map fun (p, i) => pos (giftsC.getD i 0 - p.tax))
  let ps := municipalPs.zipIdx.map fun (p, i) => { p with tax := pos (p.tax - giftsC.getD i 0) }
  let tax := divR .halfUp (sumInts (ps.map (·.tax))) 100
  let unsup := familyUnknown c ++ pensionUnknown c ++ internalCreditUnknown c ++
    (if creditUnusedC > 0 then ["IRPF art47(2): unused current municipal credit reported; carry-forward into the next three tax years is not automatically tracked"] else []) ++
    rentalUnknown c ++
    (if c.dividends != 0 then ["dividends: put in the savings base; the exemptions of art. 5 for some dividends were not checked"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as net income of an activity (arts. 14-17); CASS for the self-employed not modelled"] else []) ++
    (if familyCurrent c && c.adults.any (fun a => a.selfEmployment < 0) then
      ["IRPF art31: current net activity loss included; unused general losses carried to other periods are not tracked"] else []) ++
    contributionUnknown c ++ donationUnknown c gens ++
    (if giftUnusedC > 0 then ["IRPF art48bis(4): unused current donation credit reported; carry-forward into the next three tax years is not automatically tracked"] else [])
  Out.make c "AD" "EUR" tax (employeeSocial := sumInts (as.zipIdx.map fun (a, i) => cassFor c i a.wages))
    (detail := (if giftUsedC + giftUnusedC == 0 then [] else
      [Out.d "donationCreditUsedCents" giftUsedC, Out.d "donationCreditUnusedCents" giftUnusedC]) ++
      (if creditUsedC + creditUnusedC == 0 then [] else
      [Out.d "internalMunicipalCreditUsedCents" creditUsedC, Out.d "internalMunicipalCreditUnusedCents" creditUnusedC]) ++ (let due := sumInts (as.zipIdx.map fun (a, i) => pensionSocial c i a.pension); if due == 0 then [] else [Out.d "pensionSocial" due]) ++ [Out.d "taxableIncome" (sumInts (ps.map fun p => pos (p.general - p.reductions))),
                Out.d "quotaGeneral" (sumInts (ps.map (·.quota))), Out.d "bonusArt46" (sumInts (ps.map (·.bonus))),
                Out.d "savingsTax" (sumInts (ps.map (·.savingsTax))),
                Out.dStr "note" "IRPF Llei 5/2014: 10 % above 24 000 € (40 000 € with a spouse without income), 50 % bonus up to 800 €; CASS 3 % + 3,5 % (Llei 17/2008 arts. 100, 103 as replaced by Llei 2/2016 DF 6a and Llei 18/2014 art. 29)"])
    (unsupported := unsup)

def country : Country :=
  { code := "AD", name := "Andorra (IRPF, CASS)", currency := "EUR", year := "2025", compute := out }

end AdTax
