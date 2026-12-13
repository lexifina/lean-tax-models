import PtGlobal.Pit
import PtGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Portugal: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (adult) | Provision |
|---|---|
| `foreignPension`, `nhrRegime`, `nhrSinceYear`, `nhrBefore2020` | CIRS art. 16 n.º 8-10 (residente não habitual, ten years; closed to new registrations after 2023 by Lei 82/2023 art. 236), art. 72 n.º 10 (10 % on foreign pensions, Lei 2/2020), art. 81 n.º 5 (exemption for those registered before 2020) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/PT.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace PtGlobal.Cover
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


def keyed (g : CanonGlobal) : Bool := (adultsOf g).any (has · "foreignPension")

def coverF (m : GlobalModel) (y : Nat) : Family :=
  { name := "1100 foreign pensions (optional input)", covers := [],
    run := fun args g _ =>
      if g.entity == .company || !keyed g then [] else
      (adultsOf g).zipIdx.filterMap fun (a, i) =>
        let fp := pos (TaxKernel.K.«foreignPension».int a)
        if fp == 0 then none else
        let nhr := TaxKernel.K.«nhrRegime».bool a && TaxKernel.K.«nhrSinceYear».int a 0 ≤ 2023 && (y : Int) ≤ TaxKernel.K.«nhrSinceYear».int a 0 + 9
        if nhr then
          some (flatCharge .pit "IRS: pensões de fonte estrangeira (residente não habitual)" (if TaxKernel.K.«nhrBefore2020».bool a then 0 else bp fp 1000) (event := s!"adult {i + 1}")
            (statute := "CIRS art. 16 n.º 8-10 (RNH, ten years from registration, none after 2023), art. 72 n.º 10 (10 %, Lei 2/2020), art. 81 n.º 5 (exempt for registrations before 2020)"))
        else
          some (flatCharge .pit "IRS: pensões de fonte estrangeira (englobamento)" (asIf m args g (setAdult g i "pension" (· + fp))) (event := s!"adult {i + 1}")
            (statute := "CIRS arts. 11, 15, 68 (pensions of residents taxed at the general rates); as if added to the adult's pension")) }

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [coverF m y] }

end PtGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : PtGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : PtGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : PtGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
