import PtGlobal.Pit
import PtGlobal.ActivePension
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# PT 2025: employer social contributions (2200) and payroll taxes (3000)

Source: the dated statute quotes carried by the 1.x model's parameters (`lean/PTTax/Params.lean`, vendored, sha256 in VENDORED.sha256) (`continental/pt/lean/PTTax/Params.lean`, Segurança Social section).
* PTTax.Params `tsuEmployee`: Código dos Regimes Contributivos art. 53.º: "cabendo 23,75 % à entidade empregadora e 11 % ao trabalhador"
-/

namespace PtGlobal.Social
open TaxKernel TaxKernel.Global

def c0 : Contribution := { name := "Taxa social única (entidade empregadora)", sched := Schedule.flat 2375, ceiling := -1 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_valid : TaxKernel.Contribution.wf c0 = true := by decide

def contribs : List (Contribution × Oecd × String) :=
  [(c0, .sscEmployer, "Código dos Regimes Contributivos do Sistema Previdencial de Segurança Social (Lei 110/2009) art. 53.º: 23,75 % entidade empregadora")]

/-- On the household's wages: each adult, each contribution (borne by the employer). -/
def householdCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (a, i) =>
    let adult := (TaxKernel.K.«adults».arr g.household.raw)[i]?.getD Lean.Json.null
    let assessed := if g.year == 2025 || g.year == 2026 then ActivePension.assess adult (ActivePension.cash g.household i a.wages) else none
    match assessed with
    | some value => if value.base == 0 then [] else
      [flatCharge .sscEmployer c0.name ((value.employer + 50) / 100) (event := s!"adult {i + 1}")
        (base := (value.base + 50) / 100) (level := .social) (bearer := .employer) (statute := "CRC arts. 46.º-A, 89.º e 91.º: pensionistas em actividade")]
    | none => if (g.year == 2025 || g.year == 2026) && (VehicleUse.incomeCents? adult).isSome then
        let base := max 0 (ActivePension.cash g.household i a.wages + ActivePension.carCents adult)
        if base == 0 then [] else contribs.map fun (contribution, heading, statute) =>
          flatCharge heading contribution.name ((contribution.amount base + 50) / 100) (event := s!"adult {i + 1}")
            (base := (base + 50) / 100) (level := .social) (bearer := .employer) (statute := statute ++ "; CRC art. 46.º-A")
      else if a.wages ≤ 0 then [] else contribs.map fun (c, o, st) =>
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

/-- IAS of the service year (assessment year minus one; CRC 150.º(3), 155.º(3)) used for the CRC 140.º(2) test. -/
def assessmentIas (year : Nat) : Option Int :=
  match year with
    | 2025 => some 50926 -- Portaria 421/2023 art. 2.º: «para o ano de 2024 é de € 509,26».
    | 2026 => some 52250 -- Portaria 6-B/2025/1 art. 2.º: «para o ano de 2025 é de € 522,50».
    | _ => none

private def assessmentRate (year : Nat) (services activity group : Int) : Option Int := do
  let ias ← assessmentIas year
  if services < 6 * ias || 2 * group ≤ activity then return 0 -- CRC 140.º: «igual ou superior a seis vezes ... IAS», «mais de 50 %».
  return if 5 * group > 4 * activity then 10 else 7 -- CRC 168.º(7): «10 % ... superior a 80 %»; «7 % nas restantes situações».

private def clientAssessment (year : Nat) (row : Lean.Json) (index : Nat) : Option (List Charge) := do
  let assessed := (row.getObjValAs? Bool "assessedBySocialSecurity").toOption
  let liable := (row.getObjValAs? Bool "workerLiable").toOption
  if assessed == some false || liable == some false then return []
  guard (assessed == some true && liable == some true)
  let serviceYear ← (row.getObjValAs? Nat "serviceYear").toOption
  guard (serviceYear + 1 == year) -- CRC 150.º(3), 155.º(3): «apura oficiosamente», «reportam-se ao ano civil anterior».
  let services ← (row.getObjValAs? Int "annualServiceIncomeCents").toOption
  let activity ← (row.getObjValAs? Int "annualActivityCents").toOption
  let group ← (row.getObjValAs? Int "groupServiceCents").toOption
  let client ← (row.getObjValAs? Int "clientServiceCents").toOption
  guard (0 ≤ client && client ≤ group && group ≤ services && services ≤ activity)
  let rate ← assessmentRate year services activity group
  if rate == 0 || client == 0 then return []
  let event := s!"assessment {index + 1}: {serviceYear} services, {client} cents at {rate}%"
  return [flatCharge .sscEmployer "Contribuição da entidade contratante" ((client * rate + 5000) / 10000)
    (base := (client + 50) / 100) (event := event) (level := .social) (bearer := .entity)
    (statute := "CRC arts. 140.º, 150.º(3), 151.º(3), 155.º(3), 167.º e 168.º(7): valor total dos serviços que lhe foram prestados")]

private def clientAssessments (g : CanonGlobal) : List Charge × List String := Id.run do
  if g.entity != .company then return ([], [])
  let .ok raw := (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«ptContractingEntityAssessments».name | return ([], [])
  let .ok rows := raw.getArr? | return ([], ["CRC art. 150.º: ptContractingEntityAssessments must be a list of worker assessments."])
  let cases := rows.toList.zipIdx.map fun (row, index) => (index, clientAssessment g.year row index)
  return (cases.flatMap fun (_, value) => value.getD [], cases.filterMap fun (index, value) =>
    if value.isNone then some s!"CRC arts. 140.º, 150.º, 155.º, 167.º: client assessment {index + 1} not priced; check assessment status, worker liability, preceding service year and annual amounts in cents." else none)

/-- CRC art. 140.º (entidades contratantes: the persons who in one civil year benefit from "mais de 50 %" of the
value of the independent worker's activity, where the worker's annual services income is "igual ou superior a seis
vezes" the IAS) and art. 168.º n.º 7 ("10 % ... superior a 80 %"; "7 % nas restantes situações"), on the value of
the services supplied to that entity (art. 167.º), as the company-side assessment above prices them. Household
side: `adults[].mainClientShare` (per cent of the year's services supplied to one contracting entity); the services
are the adult's gross receipts (selfEmployment, businessRevenue). The contribution is borne by the contracting
entity; it is assessed in the following year (art. 150.º n.º 3) and shown in the year of the services. -/
def contractingEntityCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.year < 2025 then [] else
  let ias : Int := if g.year == 2025 then 52250 else 53713
  (TaxKernel.K.«adults».arr g.household.raw).toList.zipIdx.flatMap fun (adult, i) =>
    let share := TaxKernel.K.«mainClientShare».int adult
    -- the gross receipts: businessRevenue when given (selfEmployment then holds the taxable part derived from it)
    let services := if TaxKernel.K.«businessRevenue».int adult > 0 then TaxKernel.K.«businessRevenue».int adult else max 0 (TaxKernel.K.«selfEmployment».int adult)
    if share ≤ 50 || share > 100 || services * 100 < 6 * ias then [] else
    let client := services * share / 100
    let rate : Int := if share > 80 then 10 else 7
    [flatCharge .sscEmployer "Contribuição da entidade contratante" ((client * rate + 50) / 100)
      (base := client) (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
      (statute := "CRC arts. 140.º, 167.º e 168.º n.º 7: 7 % of the services supplied to the contracting entity, 10 % above 80 % dependence (adults[].mainClientShare)")]

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev =>
       householdCharges g ++ companyCharges g ++ (clientAssessments g).1 ++ contractingEntityCharges g }]

def absent : List Absent :=
  []

def notes : List String := ["PT 2200/3000: Código dos Regimes Contributivos as in force in 2025 (via the 1.x model)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (clientAssessments g).2 ++
  (if (TaxKernel.K.«adults».arr g.household.raw).any (fun adult => TaxKernel.K.«pension».int adult > 0 && (ActivePension.kind adult).isEmpty &&
      ["wages", "selfEmployment", "businessRevenue", "companyCarListPrice", "companyCarAcquisitionCost"].any (fun key => intField adult key > 0)) then
    ["CRC arts. 89, 91 and 157: pension type not specified; ordinary contributions shown. Supply pt_pensionKind and, for the independent exemption, pt_independentWorkCompatibleWithPension."] else []) ++
  (if g.household.adults.any (fun a => 0 < a.wages) then ["reduced employer rates (art. 55 ff.: non-profit entities, first-job and long-term-unemployed exemptions) and the Fundo de Compensação do Trabalho not modelled"] else [])
  ++ (if g.entity == .company && g.company.payroll > 0 then ["company payroll spread evenly over its employees (per-employee ceilings applied to the average wage)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c0.amount 50000 == 11875
#guard c0.amount 200000 == 47500

end PtGlobal.Social
