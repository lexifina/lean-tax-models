import MtGlobal.Pit
import MtGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Malta: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (company) | Provision |
|---|---|
| `distributedProfits` {amount, kind ("trading", "passive"), doubleTaxRelief, refundClaimed} | Income Tax Management Act art. 48 (4), (4A), (5) (refund to the shareholder of 6/7 of the Malta tax on trading profits distributed, 5/7 on passive interest and royalties, 2/3 where double taxation relief is claimed) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/MT.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace MtGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD TaxKernel.K.«adults».name)
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the HouseholdLine, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD TaxKernel.K.«adults».name with
    | .arr xs => j.setObjVal! TaxKernel.K.«adults».name (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok h => g.raw.setObjVal! TaxKernel.K.«household».name (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

/-- The released model's total on `g'` less its total on `g`. -/
def asIf (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  (m.computeGlobal args g').total - (m.computeGlobal args g).total

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => g.raw.setObjVal! TaxKernel.K.«company».name (c.setObjVal! TaxKernel.K.«profit».name (toJson p)) | .error _ => g.raw }


def keyed (g : CanonGlobal) : Bool := g.entity == .company && TaxKernel.K.«distributedProfits».has (co g)

def refundF : Family :=
  { name := "1200 shareholder refunds on distribution (optional input)", covers := [],
    run := fun _ g prior =>
      if !keyed g then [] else
      let d := (co g).getObjValD TaxKernel.K.«distributedProfits».name
      if !TaxKernel.K.«refundClaimed».bool d true then [] else
      -- the refund is of the tax the company paid on the profits distributed (art. 48 (4)): at most the Malta income
      -- tax the line charges
      let paid := pos ((prior.filter (·.oecd == .cit)).foldl (fun a c => a + c.due) 0)
      let taxOn := min (bp (pos (TaxKernel.K.«amount».int d)) 3500) paid
      let (num, den) : Int × Int := if TaxKernel.K.«doubleTaxRelief».bool d then (2, 3) else if TaxKernel.K.«kind».str d "trading" == "passive" then (5, 7) else (6, 7)
      [flatCharge .cit "Tax refund to the shareholders on distribution" (-(divR .down (taxOn * num) den)) (base := taxOn)
        (statute := "Income Tax Management Act art. 48 (4), (4A), (5): 6/7 of the tax on distributed trading profits (5/7 passive interest and royalties, 2/3 with double taxation relief) refunded to the shareholder; booked on the company's line")] }

def wrapModel (_y : Nat) (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [refundF] }

end MtGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : MtGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : MtGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : MtGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
