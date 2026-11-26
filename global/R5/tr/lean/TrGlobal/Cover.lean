import TrGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# Turkey: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Kurumlar Vergisi Kanunu art. 5 (1) (e), Presidential Decision 9160 arts. 1-2**: 50 % of the gain on participation shares held at least two years
  (`participationGain`) is exempt from 27 November 2024 (kept in a special reserve for five years); the exemption for immovable property was
  repealed by Law 7456 (15 July 2023), which keeps 25 % for property acquired before that date
  (`propertyGainPre2023`); later property gains are fully taxable.
-/

namespace TrGlobal.Cover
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

def keyed (g : CanonGlobal) : Bool := has (coRaw g) "participationGain" || has (coRaw g) "propertyGainPre2023"
/-- KVK art. 32/C(1),(2),(6): these art. 5(1)(e) exemptions reduce the regular
base, but are not deductions from the domestic minimum-tax base. Retain accounting profit. -/
def adjust (g : CanonGlobal) : CanonGlobal :=
  let relief := mulBp (pos (ci g "participationGain")) 5000 + mulBp (pos (ci g "propertyGainPre2023")) 2500
  { g with company := { g.company with exemptIncome := g.company.exemptIncome + relief } }
def extra (_ : List String → Canon → Json) (_ : List String) (_ : CanonGlobal) : List Charge := []

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (TR)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { TrGlobal.dated with base := withCover TrGlobal.dated.base, years := TrGlobal.dated.years.map withCover }



end TrGlobal.Cover
