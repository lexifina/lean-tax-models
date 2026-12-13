import UaGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# UA 2025: employer social contributions (2200) and payroll taxes (3000)

Official held statutes, exact quotations and hashes: global/owners/UA/LAW_SSC.md.
Law 2464-VI art. 7(3): "Нарахування єдиного внеску здійснюється в межах максимальної
величини бази нарахування"; art. 8(5): "22 відсотки".
Budget 4059-IX (2025), art. 8: "у місячному розмірі - 8000 гривень"; art. 39:
"дорівнює двадцяти розмірам мінімальної заробітної плати".
Budget 4695-IX (2026, edition 24.06.2026), art. 8: "у місячному розмірі - 8647 гривень";
art. 32: ordinary income "починаючи з 1 січня 2026 року - двадцяти розмірам".
The 2026 fifteen-minimum service-compensation class is outside ordinary wages.
-/

namespace UaGlobal.Social
open TaxKernel TaxKernel.Global

/-- Ordinary wages, twelve equal monthly payments; no monthly wage rounding.
2025: 20 x 8000; 2026: 20 x 8647. Each worker has a separate monthly ceiling. -/
def monthlyCeiling (year : Nat) : Int := 20 * (if year == 2026 then 8647 else 8000)

/-- Law 2464-VI art. 8(5): ordinary primary-employment minimum; the same paragraph
excludes income outside the primary job and contracts with non-fixed working hours.
Budget 4059-IX art. 8 / 4695-IX art. 8 supply the year-specific minimum wage. -/
def ordinaryBase (year : Nat) (w : Int) (j : Lean.Json) : Int :=
  if w <= 0 || TaxKernel.K.«uaNonPrimaryEmployment».bool j || TaxKernel.K.«uaNonFixedWorkingHours».bool j
  then pos w else max w (12 * (monthlyCeiling year / 20))

def c0 (year : Nat := 2025) : Contribution :=
  { name := "Єдиний соціальний внесок", sched := Schedule.flat 2200,
    ceiling := 12 * monthlyCeiling year }

def contribs (year : Nat) : List (Contribution × Oecd × String) :=
  [(c0 year, .sscEmployer, s!"Закон 2464-VI ст. 7 ч. 3, ст. 8 ч. 5: 22 відсотки; ordinary monthly base minimum {monthlyCeiling year / 20}, maximum {monthlyCeiling year}; Budget2025 art8/39 / Budget2026 art8/32; twelve equal months; art8(5) minimum exceptions declared by employment flags")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    let j := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i Lean.Json.null
    (contribs g.year).map fun (c, o, st) =>
      charge o c.name a.wages (fun x => ordinaryBase g.year x j) (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let base := ordinaryBase g.year avg j
  (contribs g.year).map fun (c, o, st) =>
    charge o c.name g.company.payroll (fun _ => n * base) (fun _ => n * c.amount base) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["UA employer SSC: Law 2464-VI art7(3)/8(5), Budget2025 art8/39, Budget2026 art8/32; ordinary primary employment with monthly minimum and ceiling per worker; art8(5) exceptions by employment flags"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.household.adults.any (fun a => 0 < a.wages) then ["employer SSC assumes ordinary primary employment paid equally over twelve full months; adult uaNonPrimaryEmployment and uaNonFixedWorkingHours declare art8(5) minimum exceptions; partial months, special rates and military/police service compensation not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread equally over employees and twelve full months of ordinary primary employment; minimum and ceiling apply per average wage; company uaNonPrimaryEmployment and uaNonFixedWorkingHours declare a homogeneous art8(5) exception; mixed employment classes, partial months, special rates and service compensation not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (c0 2025).amount 50000 == 11000
#guard (c0 2025).amount 200000 == 44000


-- provenance: statute (Law 2464-VI art. 8(5) 22 %, art. 1 maximum 20 minimum wages; Budget 4695-IX art. 8 "8647 гривень": 20 x 8,647 = 172,940; 12 x 172,940 = 2,075,280; minimum 12 x 8,647 = 103,764)
#guard monthlyCeiling 2026 == 172940 && monthlyCeiling 2025 == 160000 && ordinaryBase 2026 50000 Lean.Json.null == 103764 && (c0 2026).ceiling == 2075280 && (c0 2026).sched == Schedule.flat 2200

end UaGlobal.Social
