import AtGlobal.Pit
import AtGlobal.Corporate

/-!
# Austria: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (company) | Provision |
|---|---|
| `foreignGroupLosses` | KStG § 9 Abs. 6 Z 6 (losses of foreign group members, in proportion, deducted up to 75 % of the group's domestic income since 2015; recaptured when used abroad) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/AT.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace AtGlobal.Cover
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


def keyed (g : CanonGlobal) : Bool := g.entity == .company && has (co g) "foreignGroupLosses"
def deduction (g : CanonGlobal) : Int := min (pos (intField (co g) "foreignGroupLosses")) (bp (pos g.company.profit) 7500)
def wrapFam (f : Family) : Family :=
  if f.covers.contains .cit then
    { f with run := fun a g p => if keyed g then f.run a (withProfit g (g.company.profit - deduction g)) p else f.run a g p }
  else f
def wrapModel (_y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFam,
           unsupported := fun a g => m.unsupported a g ++ (if keyed g then ["group taxation: foreign members' losses deducted within 75 % of the group's income (KStG § 9 Abs. 6 Z 6); recapture in later years not modelled"] else []) }

end AtGlobal.Cover
