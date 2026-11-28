import RoGlobal.Pit

/-!
# RO 2025: employer social contributions (2200) and payroll taxes (3000)

Source: Legea 227/2015 privind Codul fiscal, legislatie.just.ro (official) as captured by copy of 2025-05-02.
* art. 220^3 (1): "Cota contribuției asiguratorii pentru muncă este de 2,25%."; art. 220^2 (1): due on "veniturile din salarii și asimilate salariilor" paid by the employers of art. 220^1 lit. a)
* Employee CAS/CASS on actual pay remain in 2100. Under arts. 146(5^9) and 168(6^1) the employer bears the shortfall on a qualifying below-floor contract separately from CAM.
-/

namespace RoGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Contribuția asiguratorie pentru muncă", sched := Schedule.flat 225, ceiling := -1 }

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Codul fiscal art. 220^3 (1): 2,25 %")]

/-- Arts. 146(5^6)–(5^9), 168(6^1): one declared contract active every working day,
no statutory exception, and the same complete CAS/CASS assessment base in each of the twelve months. -/
private def declaredFloorBase? (adult : Lean.Json) : Option Int := do
  let facts ← (adult.getObjVal? "roPayrollFloor").toOption
  guard (boolField facts "individualEmploymentContract" && boolField facts "singlePartTimeContract" &&
    boolField facts "activeAllWorkingDays")
  guard ((← (facts.getObjVal? "statutoryException").toOption) == Lean.Json.bool false)
  let amount ← ((← (facts.getObjVal? "monthlyContributionBase").toOption).getNat?).toOption
  return (amount : Int)

private def floorCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household || (g.year != 2025 && g.year != 2026) then [] else
  (arrField g.household.raw "adults").toList.zipIdx.flatMap fun (adult, index) => Id.run do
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

def notes : List String := ["RO 2200/3000: legislatie.just.ro via copy of 2025-05-02"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

#guard c0.amount 50000 == 1125
#guard c0.amount 200000 == 4500

end RoGlobal.Social
