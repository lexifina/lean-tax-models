import UgTax.Legacy
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import UgGlobal.FamilyIds

/-!
# Uganda: employee standard-contribution eligibility, keys 2025 and 2026

NSSF Act Cap. 230, revised official scan (created 14 August 2024), ss. 6(1), 10(1), 11(1), 15.
Official copy: https://nssfug.org/site/assets/files/1501/nssf_act_cap_230.pdf
Held capture 19 April 2026, SHA256 61adbe80fd7e79883eec43a966fd1c88dfd837a62d05842661a38652b0abefb4.
The official legal menu of 15 October 2026 still identifies this Act and the 2022 Amendment Act.
Both 2025 and 2026: "of or above the age of sixteen and below the age of fifty-five years";
standard total "fifteen percent"; employee standard share "five percent". The rate is not changed here.

The ordinary salaried employee is the default. `ugNssfEligibleCooperativeMember` identifies a farmer or
artisan who is legally eligible as a cooperative member under s. 6(1). `ugNssfStandardContributionExempt`
identifies an operative exception or valid standard-contribution exemption for the supplied period.
Non-resident/outside-Uganda classification and statutory orders require that legal determination.
For year-end ages 16 and 55, or when an adult age is unavailable, eligibility cannot be inferred from the annual input.
The employee standard share for an ordinary salaried employee is left uncomputed with an unsupported note;
a legally eligible cooperative member or an operative full-period exemption remains handled by its flag.
Death-month exceptions and voluntary contributions are not computed by this layer.
Employer standard/special contribution classification remains separate; s. 12 special contributions
do not create a standard employee share. Source conditions and years: owners/UG/NSSF_SOURCE.md.
-/

namespace UgGlobal.NssfEligibility
open TaxKernel TaxKernel.Global Lean

/-- A nonzero or invalid supplied period base cannot be annualized from this input alone. -/
def suppliedBase (raw : Json) : Bool :=
  match raw.getObjVal? TaxKernel.K.«socialContributionAssessmentBase».name with
  | .error _ => false
  | .ok Json.null => false
  | .ok (.num n) => n.mantissa != 0
  | .ok _ => true

def employeeBaseRelevant (a : Adult) (raw : Json) : Bool :=
  suppliedBase raw && !(TaxKernel.K.«ugNssfStandardContributionExempt».bool raw) &&
    (TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw ||
      decide (TaxKernel.K.«age».int raw (-1) < 0) ||
      (decide (16 ≤ a.age) && decide (a.age ≤ 55)))

def employerBaseRelevant (a : Adult) (raw : Json) : Bool :=
  suppliedBase raw && !(TaxKernel.K.«ugNssfStandardContributionExempt».bool raw) &&
    (TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw ||
      decide (TaxKernel.K.«age».int raw (-1) < 0) || decide (16 ≤ a.age))

def contributionBaseNotes (c : HouseholdLine) : List String :=
  if c.adults.zipIdx.any (fun (a, i) =>
      employeeBaseRelevant a ((TaxKernel.K.«adults».arr c.raw).getD i Json.null)) then
    ["2100 NSSF employee contribution: supplied statutory-period base cannot be annualized; amount not computed"]
  else []

def employerBaseUnknown (g : CanonGlobal) : Bool :=
  g.entity != .company && g.household.adults.zipIdx.any (fun (a, i) =>
    employerBaseRelevant a ((TaxKernel.K.«adults».arr g.household.raw).getD i Json.null))

/-- Employee share excluded by eligibility conditions or not computed for a transition year. -/
def excludedShare (c : HouseholdLine) : Int :=
  sumInts (c.adults.zipIdx.map fun (a, i) =>
    let raw := (TaxKernel.K.«adults».arr c.raw).getD i Json.null
    let ageKnown := decide (TaxKernel.K.«age».int raw (-1) ≥ 0)
    let computableShare := (ageKnown && decide (16 < a.age) && decide (a.age < 55))
      || TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw
    if computableShare && !(TaxKernel.K.«ugNssfStandardContributionExempt».bool raw) &&
        !(employeeBaseRelevant a raw) then 0
    else (UgTax.person a).2.2)

/-- An end-of-year age is insufficient to calculate standard shares for transition years. -/
def transitionNotes (c : HouseholdLine) : List String :=
  let boundary := if c.adults.zipIdx.any (fun (a, i) =>
      let raw := (TaxKernel.K.«adults».arr c.raw).getD i Json.null
      (a.age == 16 || a.age == 55) && decide (a.wages > 0) &&
        !(TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw) &&
        !(TaxKernel.K.«ugNssfStandardContributionExempt».bool raw)) then
    ["2100 NSSF employee standard contribution: year-end age 16 or 55 does not establish monthly eligibility; amount not computed"]
  else []
  let unknown := if c.adults.zipIdx.any (fun (a, i) =>
      let raw := (TaxKernel.K.«adults».arr c.raw).getD i Json.null
      decide (TaxKernel.K.«age».int raw (-1) < 0) && decide (a.wages > 0) &&
        !(TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw) &&
        !(TaxKernel.K.«ugNssfStandardContributionExempt».bool raw)) then
    ["2100 NSSF employee standard contribution: adult age unavailable; amount not computed"]
  else []
  boundary ++ unknown

/-- The child's separate return needs the missing-month disclosure on the parent global output. -/
def childTransitionNotes (c : HouseholdLine) : List String :=
  if (TaxKernel.K.«children».arr c.raw).any (fun child =>
      let age := TaxKernel.K.«age».int child (-1)
      (decide (age < 0) || age == 15 || age == 16 || age == 55) &&
        decide (TaxKernel.K.«childEarnings».int child > 0)) then
    ["2100 NSSF employee standard contribution for child earnings: age and annual wages do not establish monthly eligibility; amount not computed"]
  else []

def patchOut (c : HouseholdLine) (o : Out) : Out :=
  { o with
    employeeSocial := pos (o.employeeSocial - excludedShare c),
    unsupported := o.unsupported ++ transitionNotes c ++ contributionBaseNotes c }

def patchJson (c : HouseholdLine) (j : Json) : Json :=
  let x := excludedShare c
  let j' := if x == 0 then j else
    j.setObjVal! TaxKernel.K.«employeeSocial».name (toJson (pos (TaxKernel.K.«employeeSocial».int j - x)))
  let notes := transitionNotes c ++ contributionBaseNotes c
  if notes.isEmpty then j' else
    j'.setObjVal! TaxKernel.K.«unsupported».name (toJson (strList j' "unsupported" ++ notes))

/-- Remove standard contributions for an ordinary minor, a transition or unknown age,
or an established standard exemption. Special employer liability is assessed separately. -/
def excludedStandardCharge (g : CanonGlobal) (c : Charge) : Bool :=
  if g.entity == .company then false else
  g.household.adults.zipIdx.any fun (a, i) =>
    let raw := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
    let exempt := TaxKernel.K.«ugNssfStandardContributionExempt».bool raw
    let ordinaryUncomputed := (decide (a.age ≤ 16) || decide (TaxKernel.K.«age».int raw (-1) < 0)) &&
      !(TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw)
    (exempt || ordinaryUncomputed || employerBaseRelevant a raw) && c.event == s!"adult {i + 1}"

/-- A standard-contribution exception does not determine the special employer contribution. -/
def specialContributionUnknown (g : CanonGlobal) : Bool :=
  g.entity != .company && g.household.adults.zipIdx.any fun (a, i) =>
    let raw := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
    decide (a.wages > 0) && TaxKernel.K.«ugNssfStandardContributionExempt».bool raw

/-- A missing employee age cannot establish a standard or special employer contribution. -/
def employerAgeUnknown (g : CanonGlobal) : Bool :=
  g.entity != .company && g.household.adults.zipIdx.any fun (a, i) =>
    let raw := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
    decide (a.wages > 0) && decide (TaxKernel.K.«age».int raw (-1) < 0) &&
      !(TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw) &&
      !(TaxKernel.K.«ugNssfStandardContributionExempt».bool raw)

/-- The year-end age alone cannot establish employer eligibility at age sixteen. -/
def employerTransitionUnknown (g : CanonGlobal) : Bool :=
  g.entity != .company && g.household.adults.zipIdx.any fun (a, i) =>
    let raw := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
    a.age == 16 && decide (a.wages > 0) &&
      !(TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw) &&
      !(TaxKernel.K.«ugNssfStandardContributionExempt».bool raw)

/-- For older employees, monthly eligibility and the special order are not determined. -/
def employerOlderUnknown (g : CanonGlobal) : Bool :=
  g.entity != .company && g.household.adults.zipIdx.any fun (a, i) =>
    let raw := (TaxKernel.K.«adults».arr g.household.raw).getD i Json.null
    decide (a.age ≥ 55) && decide (a.wages > 0) &&
      !(TaxKernel.K.«ugNssfEligibleCooperativeMember».bool raw) &&
      !(TaxKernel.K.«ugNssfStandardContributionExempt».bool raw)

/-- Carry the uncomputed child employer contribution to the household output. -/
def childEmployerTransitionNotes (c : HouseholdLine) : List String :=
  if (TaxKernel.K.«children».arr c.raw).any (fun child =>
      let age := TaxKernel.K.«age».int child (-1)
      (decide (age < 0) || age == 15 || age == 16) && decide (TaxKernel.K.«childEarnings».int child > 0)) then
    ["2200 NSSF employer contribution for child earnings: age or monthly eligibility unavailable; amount not computed"]
  else []

def withEmployeeAge (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c => patchJson c (m.pit args c),
    unsupported := fun args g => m.unsupported args g ++
      (if g.companyOnly then [] else transitionNotes g.household ++ contributionBaseNotes g.household) ++
      (if employerBaseUnknown g then ["2200 NSSF employer contribution: supplied statutory-period base cannot be annualized; amount not computed"] else []) ++
      (if g.entity == .company then [] else childTransitionNotes g.household) ++
      (if g.entity == .company then [] else childEmployerTransitionNotes g.household) ++
      (if employerTransitionUnknown g then ["2200 NSSF employer contribution: year-end age 16 does not establish monthly eligibility; amount not computed"] else []) ++
      (if employerOlderUnknown g then ["2200 NSSF employer contribution: age 55 or above needs monthly eligibility and special-order classification; liability requires review"] else []) ++
      (if employerAgeUnknown g then ["2200 NSSF employer contribution: adult age unavailable and special status not determined; amount not computed"] else []) ++
      (if specialContributionUnknown g then ["2200 NSSF employer special contribution for excepted employee: classification not modelled"] else []),
    families := m.families.map fun f =>
      if (f.id == some UgGlobal.FamilyIds.fam2200NssfStandardContributionEmployerS) then
        { f with run := fun args g prior => (f.run args g prior).filter fun c => !(excludedStandardCharge g c) }
      else f }

/-- Apply to the owned year keys; the separate 2027 model retains its existing output. -/
def dated (d : DatedModel) : DatedModel :=
  { d with
    base := withEmployeeAge d.base,
    years := d.years.map fun m => if (toString m.year) == "2026" then withEmployeeAge m else m }

/-- The legacy household interface remains the 2025 country, with the same employee eligibility. -/
def country : Country :=
  { UgTax.country with
    compute := fun c => patchOut c (UgTax.out c),
    computeWith := fun args c => patchOut c (UgTax.country.computeWith args c) }

def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain country args

end UgGlobal.NssfEligibility
