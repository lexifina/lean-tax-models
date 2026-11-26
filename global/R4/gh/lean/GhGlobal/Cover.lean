import GhGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# Ghana: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Minerals and Mining Act 2006 (Act 703) ss. 48-49**: a stability agreement (flag `stabilityAgreement`) keeps the
  holder's fiscal terms for up to 15 years: its income tax is charged at the rate the agreement fixes
  (`stabilisedRateBp`) instead of the rate of the year.
* **Income Tax Act 2015 (Act 896) s. 62**: each mineral operation is a separate operation: a loss of another mining area
  (`otherAreaLoss`) is not deducted from this one's profit (no adjustment is made); line key `lawDate` before 1 January
  2016 (the Act's commencement) deducts it, as under the Internal Revenue Act 2000.
-/

namespace GhGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
def flag (g : CanonGlobal) (k : String) : Bool := g.company.flags.contains k
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
def setProfit (g : CanonGlobal) (p : Int) : CanonGlobal := { g with company := { g.company with profit := p } }
def withWages (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "wages" (toJson (intField a "wages" + d)))) else c.raw }
def wageCharge (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) (adds : List (Nat × Int)) (name statute : String) : List Charge :=
  if g.companyOnly || adds.all (·.2 == 0) then [] else
  let c' := adds.foldl (fun c (i, d) => withWages c i d) g.household
  [flatCharge .pit name (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household)) (statute := statute)]
def adultsJ (g : CanonGlobal) : List Json := (arrField g.household.raw "adults").toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" (strField g.raw "lawDate" "9999-12-31")))
def preRing (g : CanonGlobal) : Bool := lawDate g < "2016-01-01" && has (coRaw g) "otherAreaLoss"
def keyed (g : CanonGlobal) : Bool := flag g "stabilityAgreement" || preRing g
def adjust (g : CanonGlobal) : CanonGlobal :=
  if flag g "stabilityAgreement" then setProfit g 0 else setProfit g (g.company.profit - pos (ci g "otherAreaLoss"))
def extra (_ : List String → Canon → Json) (_ : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !(flag g "stabilityAgreement") then [] else
  [flatCharge .cit "Income tax under a stability agreement" (mulBp (pos g.company.profit) (ci g "stabilisedRateBp" 3500))
    (statute := "Minerals and Mining Act 2006 (Act 703) ss. 48-49 (fiscal terms fixed by the agreement)")]

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (GH)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { GhGlobal.dated with base := withCover GhGlobal.dated.base, years := GhGlobal.dated.years.map withCover }



end GhGlobal.Cover
