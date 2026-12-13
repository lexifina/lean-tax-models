import ZmGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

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
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
def flag (g : CanonGlobal) (k : TaxKernel.InputKey) (_h : k.kind ∈ TaxKernel.boolKinds := by decide) : Bool :=
  g.company.flags.contains k.name
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
def setProfit (g : CanonGlobal) (p : Int) : CanonGlobal := { g with company := { g.company with profit := p } }
def withWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }
def wageCharge (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) (adds : List (Nat × Int)) (name statute : String) : List Charge :=
  if g.companyOnly || adds.all (·.2 == 0) then [] else
  let c' := adds.foldl (fun c (i, d) => withWages c i d) g.household
  [flatCharge .pit name (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household)) (statute := statute)]
def adultsJ (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr g.household.raw).toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

def gap (g : CanonGlobal) : Int := pos (ci g "mineralMarketValue" - ci g "mineralSales")
def keyed (g : CanonGlobal) : Bool := cb g "relatedBuyer" && TaxKernel.K.«mineralMarketValue».hasEntry (coRaw g)
def adjust (g : CanonGlobal) : CanonGlobal := setProfit g (g.company.profit + gap g)
def extra (_ : List String → HouseholdLine → Json) (_ : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !(TaxKernel.K.«royaltyRateBp».hasEntry (coRaw g)) then [] else
  let base := if (TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))) < "2008-04-01" then ci g "mineralSales" else max (ci g "mineralMarketValue") (ci g "mineralSales")
  [flatCharge .goodsOther "Mineral royalty (norm value)" (mulBp (pos base) (ci g "royaltyRateBp"))
    (statute := "Mines and Minerals Development Act 2015 s. 89 (royalty on the norm value)")]

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (ZM)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { ZmGlobal.dated with base := withCover ZmGlobal.dated.base, years := ZmGlobal.dated.years.map withCover }



end ZmGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : ZmGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : ZmGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : ZmGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : ZmGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : ZmGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
