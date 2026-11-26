import FiGlobal.Pit
import FiGlobal.Corporate

/-!
# Finland: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (household) | Provision |
|---|---|
| `housingCosts` {monthly, maximum} | laki yleisestä asumistuesta (938/2014) §§ 9-10, 16-17 (80 % of the acceptable housing costs above the basic own share, 42 % of monthly gross income above EUR 555 for one person, 2025 values) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/FI.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace FiGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD "adults")
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the Canon, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD "adults" with
    | .arr xs => j.setObjVal! "adults" (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? "household" with
    | .ok h => g.raw.setObjVal! "household" (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

/-- The released model's total on `g'` less its total on `g`. -/
def asIf (m : GlobalModel) (args : List String) (g g' : CanonGlobal) : Int :=
  (m.computeGlobal args g').total - (m.computeGlobal args g).total

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? "company" with
    | .ok c => g.raw.setObjVal! "company" (c.setObjVal! "profit" (toJson p)) | .error _ => g.raw }


/-- Laki 938/2014 section 10; Kela maximum recognized costs for the largest municipality group.
The input may supply a lower applicable local limit, but cannot enlarge the statutory ceiling. -/
def largestHousingLimit (persons : Nat) : Int :=
  if persons <= 1 then 563 else if persons == 2 then 808 else if persons == 3 then 1019
  else 1188 + 148 * (persons - 4 : Int)

def allowance (c : Canon) : Int :=
  let h := c.raw.getObjValD "housingCosts"
  if !has c.raw "housingCosts" then 0 else
  let cap := largestHousingLimit (c.adults.length + c.children.length)
  let cost := min (pos (intField h "monthly")) (min cap (pos (intField h "maximum" 563)))
  let own := bp (pos (divR .down c.gross 12 - 555 - 99 * (c.adults.length - 1 : Int) - 222 * (c.children.length : Int))) 4200
  12 * bp (pos (cost - own)) 8000

def wrapModel (_y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with pit := fun args c =>
      let j := m.pit args c
      if !has c.raw "housingCosts" then j else
      match j with
      | .obj _ => j.setObjVal! "benefits" (toJson (intField j "benefits" + allowance c))
      | _ => j }

end FiGlobal.Cover
