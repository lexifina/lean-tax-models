import RoGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# RO 2025: employer social contributions (2200) and payroll taxes (3000)

Source: Legea 227/2015 privind Codul fiscal, legislatie.just.ro (official) as captured by the Internet Archive on 2025-05-02 (`ro/law/cf_wb20250502.html`).
* art. 220^3 (1): "Cota contribuției asiguratorii pentru muncă este de 2,25%."; art. 220^2 (1): due on "veniturile din salarii și asimilate salariilor" paid by the employers of art. 220^1 lit. a)
* Employee CAS/CASS on actual pay remain in 2100. Under arts. 146(5^9) and 168(6^1) the employer bears the shortfall on a qualifying below-floor contract separately from CAM.
-/

namespace RoGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Contribuția asiguratorie pentru muncă", sched := Schedule.flat 225, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Codul fiscal art. 220^3 (1): 2,25 %")]

/-- Arts. 146(5^6)–(5^9), 168(6^1): one declared contract active every working day,
no statutory exception, and the same complete CAS/CASS assessment base in each of the twelve months. -/
private def declaredFloorBase? (adult : Lean.Json) : Option Int := do
  let facts ← (adult.getObjVal? TaxKernel.K.«roPayrollFloor».name).toOption
  guard (TaxKernel.K.«individualEmploymentContract».bool facts && TaxKernel.K.«singlePartTimeContract».bool facts &&
    TaxKernel.K.«activeAllWorkingDays».bool facts)
  guard ((← (facts.getObjVal? TaxKernel.K.«statutoryException».name).toOption) == Lean.Json.bool false)
  let amount ← ((← (facts.getObjVal? TaxKernel.K.«monthlyContributionBase».name).toOption).getNat?).toOption
  return (amount : Int)

private def floorCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household || (g.year != 2025 && g.year != 2026) then [] else
  (TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.flatMap fun (adult, index) => Id.run do
    let some base := declaredFloorBase? adult | return []
    let rates : List (Int × String) := [(RoTax.casRate, "Diferență CAS"), (RoTax.cassRate, "Diferență CASS")]
    return rates.filterMap fun (rate, name) => Id.run do
      let monthly := (List.range 12).map fun indexMonth =>
        let law := RoTax.lawFor g.year (indexMonth + 1)
        -- OUG 156/2024 LXVI(5), OUG 89/2025 III(5): reduce the minimum by 300 lei, then 200 from July 2026.
        let floorBase := law.mw - law.untaxed
        (max 0 (floorBase - base), max 0 (RoTax.pctOf rate floorBase - RoTax.pctOf rate base))
      let due := (monthly.map Prod.snd).sum
      if due == 0 then return none
      return some (charge .sscEmployer name (monthly.map Prod.fst).sum id (fun _ => due)
        (event := s!"adult {index + 1}") (level := .social) (bearer := .employer)
        (statute := "Codul fiscal art. 146 alin. (5^6)–(5^9), art. 168 alin. (6^1); OUG 156/2024 art. LXVI(5); OUG 89/2025 art. III(5)"))

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    contribs.map fun (c, o, st) =>
      charge o c.name a.wages id (fun x => c.amount x) (event := s!"adult {i + 1}") (level := .social)
        (bearer := .employer) (statute := st)

/-- On a company's payroll, spread evenly over its employees (ceilings per employee). -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  let avg := g.company.payroll / n
  contribs.map fun (c, o, st) =>
    charge o c.name g.company.payroll id (fun _ => n * c.amount avg) (event := "payroll") (level := .social)
      (statute := st)

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ floorCharges g ++ companyCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["RO 2200/3000: legislatie.just.ro via Internet Archive 2025-05-02"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 1125
#guard c0.amount 200000 == 4500

end RoGlobal.Social

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/cf_20261211.txt: "L OFICIAL nr. 885 din 10 noiembrie 2017 ) + Articolul 220^3 Cota contribuției asiguratorii pentru muncă (1) Cota contribuției asiguratorii pentru muncă este de 2,25%. Notă ... Reproducem mai jos preve", quoted; CAM 2,25 %): earnings 10,000 and 50,000, below any ceiling, bear 225 and 1,125
#guard RoGlobal.Social.c0.amount 10000 == 225
#guard RoGlobal.Social.c0.amount 50000 == 1125
-- B3 social statute tests: end
