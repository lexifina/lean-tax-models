import ThGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# Thailand: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Revenue Code s. 65 bis / Royal Decree No. 674 (B.E. 2561), International Business Center** (flag `ibc`): income from
  managerial, technical, support, financial-management and treasury services to associated enterprises
  (`ibcQualifyingIncome`) is taxed at 8 %, 5 % or 3 % when the centre's expenses paid in Thailand (`ibcThaiExpenses`)
  are at least 60, 300 or 600 million baht a year; the rest of its profit at the 20 % rate.
-/

namespace ThGlobal.Cover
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

def ibcRate (g : CanonGlobal) : Int :=
  let e := ci g "ibcThaiExpenses"
  if e ≥ 600000000 then 300 else if e ≥ 300000000 then 500 else if e ≥ 60000000 then 800 else 2000
def keyed (g : CanonGlobal) : Bool := flag g "ibc"
def adjust (g : CanonGlobal) : CanonGlobal := setProfit g (g.company.profit - pos (ci g "ibcQualifyingIncome"))
def extra (_ : List String → Canon → Json) (_ : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !(keyed g) then [] else
  [flatCharge .cit "Corporate income tax: International Business Center income" (mulBp (pos (ci g "ibcQualifyingIncome")) (ibcRate g))
    (statute := "Revenue Code s. 65 bis; Royal Decree No. 674 (B.E. 2561) (8 / 5 / 3 % by Thai expenses of 60 / 300 / 600 million baht)")]

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (TH)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { ThGlobal.dated with base := withCover ThGlobal.dated.base, years := ThGlobal.dated.years.map withCover }



end ThGlobal.Cover
