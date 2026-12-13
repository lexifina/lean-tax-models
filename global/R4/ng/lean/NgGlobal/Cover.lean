import NgGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Nigeria: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Industrial Development (Income Tax Relief) Act 1971 ss. 10-11** (pioneer status, flag `pioneer`): the profits of a
  pioneer company are exempt for an initial period of three years, extendable by two (`pioneerYear` 1-5); the Nigeria
  Tax Act 2025 (from 1 January 2026) keeps certificates granted before it to their expiry (transitional provisions).
-/

namespace NgGlobal.Cover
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

-- IDITRA Cap. I7 LFN 2004 ss. 10(1)-(2), 16(1) (pioneer profits excluded from assessable and total profits and exempt from income tax for 3+2 years); saved for unexpired pre-2026 periods by Nigeria Tax Act 2025 (Act No. 7) NASS s. 182(2) / LIRS s. 183(2); NTA 2025 s. 59(1) development levy and TETFund Act 2011 s. 1(2) use assessable profits.
def pioneerBool (g : CanonGlobal) : Bool := flag g TaxKernel.K.«pioneer» || cb g "pioneer" || TaxKernel.K.«pioneer».bool g.raw
def pioneerYr (g : CanonGlobal) : Int :=
  let y := ci g "pioneerYear" (TaxKernel.K.«pioneerYear».int g.raw 0)
  if y == 0 then ci g "incentiveYear" (TaxKernel.K.«incentiveYear».int g.raw 1) else y
def keyed (g : CanonGlobal) : Bool := pioneerBool g && 1 ≤ pioneerYr g && pioneerYr g ≤ 5
def adjust (g : CanonGlobal) : CanonGlobal :=
  let co := g.company
  let ex := pos (co.profit + co.addBacks - co.exemptIncome)
  { g with company := { co with exemptIncome := co.exemptIncome + ex } }
def extra (_ : List String → HouseholdLine → Json) (_ : List String) (_ : CanonGlobal) : List Charge := []

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (NG)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { NgGlobal.dated with base := withCover NgGlobal.dated.base, years := NgGlobal.dated.years.map withCover }



end NgGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : NgGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : NgGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : NgGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : NgGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : NgGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
