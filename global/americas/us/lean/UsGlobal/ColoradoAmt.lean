import UsGlobal.Pit
import UsGlobal.StateParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Colorado alternative minimum tax, tax year 2026 (C.R.S. § 39-22-105) 

Official text read (Colorado Department of Revenue, Taxation, read 4 Dec 2026 in the laptop browser):
- "DR 0104AMT - Alternative Minimum Tax Computation Schedule" (tax.colorado.gov/DR0104AMT): "Individual taxpayers are
  subject to a Colorado alternative minimum tax equal to the amount by which 3.47% of their Colorado alternative minimum
  taxable income exceeds their Colorado normal tax." The schedule starts from the federal alternative minimum taxable
  income and adds the Colorado additions and takes off the Colorado subtractions (DR 0104 lines 3-7 and 9; DR 0104AD
  subtractions other than the state income tax refund); Colorado normal tax is DR 0104 line 12.

Inputs (household, usState "CO", resident, 2026): `federalAmtIncome` (federal AMTI, Form 6251), optional
`coAmtAdjustments` (the Colorado additions less subtractions, signed). Colorado normal tax = the parameter engine's
tax before credits (`StateParams26.pCO`). The excess is one line added to the Colorado income tax.
-/
namespace UsGlobal.ColoradoAmt
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- 3.47 % of Colorado AMTI less the normal tax, not below zero (whole dollars). -/
def amt (amti normal : Int) : Int := pos (divR .halfUp (pos amti * 347) 10000 - pos normal)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard amt 250000 0 == 8675
#guard amt 300000 10292 == 118
#guard amt 250000 10292 == 0

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "CO" || !TaxKernel.K.«federalAmtIncome».has h then [] else
  if !TaxKernel.K.«resident».bool h true || TaxKernel.K.«nonresident».bool h false || TaxKernel.K.«partYear».bool h false then [] else
  match StateEngine26.engineCompute StateParams26.pCO g with
  | none => []
  | some r =>
    let amti := TaxKernel.K.«federalAmtIncome».int h + TaxKernel.K.«coAmtAdjustments».int h
    let a := amt amti r.gross
    if a == 0 then [] else
    [flatCharge .pit "Colorado income tax: alternative minimum tax" a (level := .state) (base := pos amti)
      (statute := s!"C.R.S. § 39-22-105; CDOR DR 0104AMT (tax year 2026): 3.47 % of Colorado alternative minimum taxable income {amti} less Colorado normal tax {r.gross} = {a}")]

def family : Family :=
  { name := "1328 Colorado alternative minimum tax",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.ColoradoAmt
