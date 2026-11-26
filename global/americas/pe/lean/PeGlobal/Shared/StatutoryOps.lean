-- installed from cover/shared/lean/StatutoryOps.lean by install_shared.py; edit the source, not this copy
import TaxKernel.Global

/-! Pure component arithmetic. Parameters are statutory configuration, never
request-line overrides. Country readers establish eligibility and dated scope. -/
namespace StatutoryOps
open TaxKernel

structure Ratio where
  numerator : Nat
  denominator : Nat
  positive : 0 < denominator := by decide

def fraction (x : Int) (r : Ratio) : Int :=
  pos x * r.numerator / r.denominator

/-- Floor and cap refer to the same independently determined income base.
The cap applies before the floor (e.g. IRC 170(b)(2)(A), from 2026).
This does not compute a carryforward or the statutory income base itself. -/
def capThenFloor (claimed income : Int) (floor cap : Ratio) : Int :=
  pos (min (pos claimed) (fraction income cap) - fraction income floor)

/-- Some provisions instead cap the excess above the floor. -/
def floorThenCap (claimed income : Int) (floor cap : Ratio) : Int :=
  min (pos (claimed - fraction income floor)) (fraction income cap)

/-- Current expenditure above a fraction of the prior-period mean, times a
credit rate. Round once at the end; an empty history is explicitly unknown. -/
def incrementalCredit (current : Int) (history : List Int) (baseShare creditRate : Ratio) : Option Int :=
  if history.isEmpty || current < 0 || history.any (· < 0) then none else
  let n : Int := history.length
  let den : Int := n * baseShare.denominator
  let excess := pos (current * den - history.foldl (· + ·) 0 * baseShare.numerator)
  some (excess * creditRate.numerator / (den * creditRate.denominator))

/-- Cap a relief on an explicitly selected profit or tax measure. -/
def proportionalLimit (claimed measure : Int) (share : Ratio) : Int :=
  min (pos claimed) (fraction measure share)

/-- When a received asset has separate gain and loss bases, an intermediate
sale price produces neither gain nor loss (IRC 1015(a), ordinary gift scope). -/
def dualBasisResult (proceeds gainBasis lossBasis : Int) : Option Int :=
  if proceeds < 0 || lossBasis < 0 || gainBasis < lossBasis then none else
  if proceeds > gainBasis then some (proceeds - gainBasis)
  else if proceeds < lossBasis then some (proceeds - lossBasis) else some 0

/-- Component versus aggregate semantics are declared by a country descriptor. -/
inductive Inclusion where
  | included | additional
  deriving BEq

def combinedAmount (aggregate component : Int) (mode : Inclusion) : Option Int :=
  if aggregate < 0 || component < 0 then none else
  match mode with
  | .included => if component > aggregate then none else some aggregate
  | .additional => some (aggregate + component)

end StatutoryOps
