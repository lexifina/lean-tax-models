import LiGlobal.Y2026.Model
import LiGlobal.Employer
import LiGlobal.Pension
import LiGlobal.BusinessIncome
import LiGlobal.Motorcycle
import LiGlobal.PassengerCar
import LiGlobal.PropertyGain
import LiGlobal.Beer
import LiGlobal.FuelScope
import LiGlobal.DepositIncome
import TaxKernel.Keys
import TaxKernel.KeyRead
import LiGlobal.FamilyIds

/-!
# Liechtenstein: optional input on top of the released model (2025 and 2026 keys)

SteG (Gesetz über die Landes- und Gemeindesteuern) art. 54: the Eigenkapitalzinsabzug, a deduction of the modified
equity (Eigenkapital less own shares, holdings and non-operating assets) times the rate fixed in the Finanzgesetz
(4 %), from the steuerpflichtiger Reinertrag, not below nil. Without the key the family is the released one.
-/

namespace LiGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def coJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok Json.null => false | .ok _ => true | .error _ => false

def nidOverride (g : CanonGlobal) : Bool := g.entity == .company && TaxKernel.K.«modifiedEquity».has (coJ g)
def nid (g : CanonGlobal) : Int := min (pos g.company.profit) (pos (TaxKernel.K.«modifiedEquity».int (coJ g)) * 400 / 10000)
def nidG (g : CanonGlobal) : CanonGlobal := { g with company := { g.company with profit := g.company.profit - nid g } }

def unlessF (f : Family) (p : CanonGlobal → Bool) (alt : List String → CanonGlobal → List Charge → List Charge) : Family :=
  { f with run := fun args g prev => if p g then alt args g prev else f.run args g prev }
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem unlessF_off (f : Family) (p : CanonGlobal → Bool)
    (alt : List String → CanonGlobal → List Charge → List Charge) (args : List String) (g : CanonGlobal)
    (prev : List Charge) (h : p g = false) : (unlessF f p alt).run args g prev = f.run args g prev := by
  simp [unlessF, h]

def overrideF (f : Family) : Family :=
  if f.id == some LiGlobal.FamilyIds.fam1200Ertragssteuer then
    unlessF f nidOverride (fun args g prev => (f.run args (nidG g) prev).map (fun c =>
      { c with statute := c.statute ++ "; SteG art. 54 (Eigenkapitalzinsabzug 4 % of the modified equity)" }))
  else f

def wrap (m : GlobalModel) : GlobalModel := Consumption.withInvoiceNotes <| Consumption.withLiabilityNotes <| Beer.wrap <| FuelScope.wrap <| DepositIncome.wrap <| PassengerCar.wrap <| Motorcycle.wrap <| BusinessIncome.wrap (PropertyGain.wrap (Employer.wrap (Municipal.wrap (Pension.wrap (Payroll.wrap { m with families := m.families.map overrideF })))))
def model25 : GlobalModel := wrap LiGlobal.model
def model26 : GlobalModel := wrap LiGlobal.Y2026.model
def dated : DatedModel := { base := model25, years := [model26] }

end LiGlobal.Cover
