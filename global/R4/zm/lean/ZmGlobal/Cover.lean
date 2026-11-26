import ZmGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# Zambia: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Income Tax Act (Cap. 323) s. 97A**: where the buyer is associated (`relatedBuyer`), mineral sales are taken at
  arm's length: the profit is raised by the market value of the minerals (`mineralMarketValue`) less the declared
  price (`mineralSales`).
* **Mines and Minerals Development Act 2015 s. 89**: mineral royalty is charged on the norm value (the market value,
  `mineralMarketValue`) at the rate for the mineral and price (`royaltyRateBp`), whatever the declared price; line key
  `lawDate` before 1 April 2008 applies the earlier rule (royalty on the declared gross value).
-/

namespace ZmGlobal.Cover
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

def gap (g : CanonGlobal) : Int := pos (ci g "mineralMarketValue" - ci g "mineralSales")
def keyed (g : CanonGlobal) : Bool := cb g "relatedBuyer" && has (coRaw g) "mineralMarketValue"
def adjust (g : CanonGlobal) : CanonGlobal := setProfit g (g.company.profit + gap g)
def extra (_ : List String → Canon → Json) (_ : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !(has (coRaw g) "royaltyRateBp") then [] else
  let base := if (strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" (strField g.raw "lawDate" "9999-12-31")))) < "2008-04-01" then ci g "mineralSales" else max (ci g "mineralMarketValue") (ci g "mineralSales")
  [flatCharge .goodsOther "Mineral royalty (norm value)" (mulBp (pos base) (ci g "royaltyRateBp"))
    (statute := "Mines and Minerals Development Act 2015 s. 89 (royalty on the norm value)")]

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (ZM)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { ZmGlobal.dated with base := withCover ZmGlobal.dated.base, years := ZmGlobal.dated.years.map withCover }



end ZmGlobal.Cover
