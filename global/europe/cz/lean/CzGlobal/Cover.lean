import CzGlobal.Pit
import CzGlobal.Corporate

/-!
# Czechia: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (adult) | Provision |
|---|---|
| `selfEmploymentRevenue`, `flatExpenseBp` (8000, 6000, 4000, 3000) | zákon o daních z příjmů § 7 odst. 7 (flat-rate expenses of 80, 60, 40 or 30 % of revenue, on revenue up to CZK 2,000,000) |

A line without these keys gives the same output as before (compat evidence: cover/WA/compat/CZ.txt). "As if" amounts
are the released model's own total on the line with the stated change, less its total on the line as given.
-/

namespace CzGlobal.Cover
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


def keyed (g : CanonGlobal) : Bool := (adultsOf g).any (has · "selfEmploymentRevenue")
def flatExp (a : Json) : Int :=
  let r := pos (intField a "selfEmploymentRevenue")
  let k := intField a "flatExpenseBp" 6000
  let k := if k == 8000 || k == 6000 || k == 4000 || k == 3000 then k else 6000
  bp (min r 2000000) k

def coverF (m : GlobalModel) : Family :=
  { name := "1100/2300 flat-rate expenses (optional input)", covers := [],
    run := fun args g _ =>
      if g.entity == .company || !keyed g then [] else
      (adultsOf g).zipIdx.filterMap fun (a, i) =>
        if !has a "selfEmploymentRevenue" then none else
        let profit := pos (intField a "selfEmploymentRevenue") - flatExp a
        some (flatCharge .pit "Daň z příjmů a pojistné: výdaje procentem z příjmů" (asIf m args g (setAdult g i "selfEmployment" (fun _ => profit))) (event := s!"adult {i + 1}")
          (statute := "ZDP § 7 odst. 7: expenses as a percentage of revenue (80/60/40/30 %, revenue to CZK 2,000,000) in place of the actual expenses; as if the self-employment income were revenue less the flat expenses (income tax and contributions)")) }

def wrapModel (_y : Nat) (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [coverF m] }

end CzGlobal.Cover
