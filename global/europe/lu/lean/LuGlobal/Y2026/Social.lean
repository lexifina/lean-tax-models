import LuGlobal.Social
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Luxembourg 2026: employer contributions (2200/3000), builder 5, errata reviewer L2 lu 13, builder B2 (reviewer R1 lu 10, 14)

* Assurance accident: Mémorial B 5080 of 23.12.2025 approves the single rate 0,65 % for 2026 (2025: 0,70 %), borne by
  the employer (CSS art. 150) (A).
* Assurance pension: CCSS taux de cotisation 2026 (official table, ccss.public.lu/fr/parametres-sociaux, read by reviewer
  R1): 17 % for 2026 against 16 % for 2014-2025, so the employer's equal share (CSS art. 240, 1)) is 8,5 % from 1.1.2026
  (2025: 8 %); the amending law was not read (B).
* Health care 5,60 % and cash benefits 0,50 %: the same CCSS table and TEDB SSC employers 2026 identical to 2025 (B).
* Mutualité des employeurs, classe 2: 0,95 % in 2026 (2025: 0,99 %), CCSS table (reviewer R1 lu 14; 2025 grade B).
* Maximum cotisable (art. 241 (3), five times the SSM), CCSS: 13 518,68 € a month Jan-May 2026, 13 856,63 € Jun-Dec
  (index tranche 1.6.2026): annual 5 × 13 518,68 + 7 × 13 856,63 = 164 589,81, kept as 164 589 € (2025: 160 905).
-/

namespace LuGlobal.Y2026.Social
open TaxKernel TaxKernel.Global LuGlobal.Social

/-- Maximum cotisable 2026, annual (CCSS: 5 × 13 518,68 + 7 × 13 856,63 = 164 589,81, whole euros down). -/
def ceil26 : Int := 164589

/-- Assurance pension 2026: employer 8,5 % (CCSS taux 2026: 17 %). -/
def c0_26 : Contribution := Contribution.withContribId ( { c0 with sched := Schedule.flat 850, ceiling := ceil26 }) ⟨"LuGlobal.Social.c0"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c0_26_valid : TaxKernel.Contribution.wf c0_26 = true := by decide
def c1_26 : Contribution := Contribution.withContribId ( { c1 with ceiling := ceil26 }) ⟨"LuGlobal.Social.c1"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c1_26_valid : TaxKernel.Contribution.wf c1_26 = true := by decide
def c2_26 : Contribution := Contribution.withContribId ( { c2 with ceiling := ceil26 }) ⟨"LuGlobal.Social.c2"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c2_26_valid : TaxKernel.Contribution.wf c2_26 = true := by decide
/-- Assurance accident 2026: 0,65 % (Mémorial B 5080, 23.12.2025); same name as 2025. -/
def c3_26 : Contribution := Contribution.withContribId ( { c3 with sched := Schedule.flat 65, ceiling := ceil26 }) ⟨"LuGlobal.Social.c3"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c3_26_valid : TaxKernel.Contribution.wf c3_26 = true := by decide
/-- Mutualité des employeurs, classe 2, 2026: 0,95 % (CCSS). -/
def c4_26 : Contribution := Contribution.withContribId ( { c4 with sched := Schedule.flat 95, ceiling := ceil26 }) ⟨"LuGlobal.Social.c4"⟩

-- provenance: property (well-formedness of the parameter record)
theorem c4_26_valid : TaxKernel.Contribution.wf c4_26 = true := by decide

def ceilNote : String := "; maximum cotisable 2026 (CCSS): 13 518,68 € a month Jan-May, 13 856,63 € Jun-Dec, annual 164 589 €"

def contribs26 : List (Contribution × Oecd × String) :=
  contribs.map fun (c, o, st) =>
    if c.isContrib c0 then
      (c0_26, o, st ++ "; 2026: CCSS taux de cotisation 2026 pension 17 % (2014-2025: 16 %): employer 8,5 % from 1.1.2026 (official table; amending law not read, B; reviewer R1 erratum lu 10)" ++ ceilNote)
    else if c.isContrib c1 then
      (c1_26, o, st ++ "; 2026: CCSS taux de cotisation 2026 5,60 % unchanged, TEDB SSC employers 2026 identical (B)" ++ ceilNote)
    else if c.isContrib c2 then
      (c2_26, o, st ++ "; 2026: CCSS taux de cotisation 2026 0,50 % unchanged, TEDB SSC employers 2026 identical (B)" ++ ceilNote)
    else if c.isContrib c3 then
      (c3_26, o, "CSS art. 141, art. 150 (charge de l'employeur); 2026: taux de cotisation unique 0,65 % (Mémorial B 5080 of 23.12.2025; errata reviewer L2 lu 13, A)" ++ ceilNote)
    else
      (c4_26, o, st ++ "; 2026: CCSS taux de cotisation 2026 Mutualité classe 2 0,95 % (reviewer R1 lu 14)" ++ ceilNote)

def contribsFor26 (j : Lean.Json) : List (Contribution × Oecd × String) :=
  employerContribs j contribs26 2026 [(1, 23), (2, 95), (3, 156), (4, 266)]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    (contribsFor26 (employerRaw g i)).map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  (contribsFor26 (g.raw.getObjValD TaxKernel.K.«company».name)).map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges26 g ++ companyCharges26 g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) || (g.entity == .company && g.company.payroll > 0) then
     (if anyEmployerClass g then employerClassNotes else
       ["Mutualité des employeurs at class 2 (Statuts art. 6; the employer's absenteeism class, 2026: 0,23 / 1,56 / 2,66 %, not known), santé au travail (a fee, not a tax) and the ceiling's application to the accident contribution (taken at the same maximum) not modelled"])
     ++ ["2200 2026: the maximum cotisable is applied as one annual amount (5 months at 13 518,68 €, 7 at 13 856,63 €)"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- changed values: 2026 vs the 2025 definitions
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0_26.amount 100000 == 8500
#guard c0.amount 100000 == 8000
#guard c3_26.amount 100000 == 650
#guard c3.amount 100000 == 700
#guard c4_26.amount 100000 == 950
#guard c4.amount 100000 == 990
-- the ceiling moved: 164 589 in 2026, 160 905 in 2025, checked on both sides in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0_26.amount 1000000 == c0_26.amount 164589
#guard c0_26.amount 164589 > c0_26.amount 164000
#guard c0.amount 164589 == c0.amount 160905
#guard c0.amount 160905 > c0.amount 160000
-- unchanged rates: health care and cash benefits equal in both years below the 2025 ceiling
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c1_26.amount 100000 == c1.amount 100000
#guard c2_26.amount 100000 == c2.amount 100000
#guard (contribs26.map (·.1.name)) == [c0.name, c1.name, c2.name, c3.name, c4.name]

end LuGlobal.Y2026.Social
