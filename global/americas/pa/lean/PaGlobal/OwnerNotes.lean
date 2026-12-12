import PaGlobal.HouseholdConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Country owner: identify inputs whose Panama treatment is not computed.
The ordinary company education levy uses basic salaries; company payroll does not distinguish them.
Interest treatment depends on its source and exemption category. -/
namespace PaGlobal.OwnerNotes
open TaxKernel TaxKernel.Global

/-- Alcohol excise needs strength and volume; a stated zero differs from a missing fact. -/
def hasNumeric (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok (.num _) => true | _ => false

def missingAlcoholFact (g : CanonGlobal) (k : String) : Bool :=
  let raw := (TaxKernel.K.«consumption».arr g.raw).toList
  g.consumption.zipIdx.any fun (s, i) =>
    (s.good == .beer || s.good == .wine || s.good == .spirits) &&
      !(hasNumeric (raw.getD i Lean.Json.null) k)

def notes (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.payroll > 0 then
    ["Seguro Educativo employer contribution on company payroll not computed; basic salaries are not distinguished"]
   else []) ++
  (if g.entity != .company && (g.household.interest != 0 ||
      g.incomes.any (fun i => i.kind == .interest && i.amount != 0)) then
    ["interest: source, exemptions and income-tax treatment not computed"]
   else []) ++
  (if missingAlcoholFact g "abvBp" then
    ["alcohol excise: alcohol strength (abvBp) not given; excise not computed"]
   else []) ++
  (if missingAlcoholFact g "quantity" then
    ["alcohol excise: beverage quantity not given; excise not computed"]
   else []) ++
  (if g.consumption.any (fun s => s.good == .transport) ||
      g.company.sales.any (fun s => s.good == .transport) ||
      g.company.inputs.any (fun s => s.good == .transport) then
    ["ITBMS transport: freight and passenger transport modes are not distinguished; exemption cannot be determined"]
   else []) ++
  (if g.entity != .company &&
      (g.household.adults.any (fun a => a.selfEmployment != 0) ||
       g.incomes.any (fun i => (i.kind == .selfEmployment || i.kind == .services) && i.amount != 0)) then
    ["independent work: CSS IVM requires genuine independent status and an explicit declared CSS base; 2025 also requires the period under the reform. Seguro Educativo uses separate declared annual independent income subject to PIT; voluntary health contributions remain uncomputed"] -- Ley51 art.76,96(3); Ley13/1987 art.1 (DG168 Primero3): separate declared bases in Social.lean
   else []) ++
  (if g.year == 2026 &&
      ((g.entity == .company && g.company.payroll > 0) ||
       (g.entity != .company && g.household.adults.any (fun a => a.wages > 0))) then
    ["CSS: thirteenth-month employee and employer contributions and occupational risks not separately computed; annual wages do not distinguish components"]
   else []) ++
  (if g.year == 2026 && g.entity == .company then
    ["CAIR: alternative taxable-income calculation not computed; taxable gross income and waiver status are not established"]
   else [])

def withNotes (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := withNotes d.base, years := d.years.map withNotes }

end PaGlobal.OwnerNotes
