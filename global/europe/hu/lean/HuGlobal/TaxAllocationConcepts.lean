import HuGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import HuGlobal.ChargeIds

/-! # Statutory allocation of corporate tax

The company amount is an allocation accepted under the applicable tax statute after recipient, certificate and
other eligibility tests.  The country rule computes the resulting credit.  An absent or zero allocation is neutral.
-/
namespace HuGlobal.TaxAllocationConcepts
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def allocation (g : CanonGlobal) : Int := TaxKernel.K.«qualifyingTaxAllocation».int (companyJ g)
def fromAdvance (g : CanonGlobal) : Bool := TaxKernel.K.«taxAllocationFromAdvance».bool (companyJ g)
def active (g : CanonGlobal) : Bool := g.entity == .company && allocation g > 0

def adjust (g : CanonGlobal) (c : Charge) : Charge :=
  if c.oecd == .cit && c.isId HuGlobal.ChargeIds.TarsasagiAdo then
    let cap := divR .down (pos c.gross * 8000) 10000
    let eligible := min (pos (allocation g)) cap
    let rate := if fromAdvance g then 750 else 250
    let benefit := min (pos c.due) (divR .down (eligible * rate) 10000)
    let c1 := { c with credit := c.credit + benefit }
    let c2 := { c1 with due := c.due - benefit }
    { c2 with statute := c.statute ++ "; Tao. tv. 24/A. § (1)-(3), 24/B. § (1)-(3)" }
  else c

def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      let cs := f.run args g previous
      if active g then cs.map (adjust g) else cs }

def wrap (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapFamily }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }

end HuGlobal.TaxAllocationConcepts
