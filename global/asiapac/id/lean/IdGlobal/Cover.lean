import IdGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Indonesia: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Income Tax Law art. 4 (1) (a) as amended by Law 7/2021, PP 55/2022 art. 22-24, PMK 66/2023**: benefits in kind
  (`benefitsInKind` on an adult) are employment income from 2023, except the exempt kinds (`benefitsInKindExempt`: food
  for all employees, items within the PMK 66/2023 limits); line key `lawDate` before 1 January 2023 applies the
  earlier rule (benefits in kind not income of the employee).
-/

namespace IdGlobal.Cover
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
/-- Keep noncash employment benefits out of BPJS Upah (PP 44/2015 Pasal 1(9):
"dinyatakan dalam bentuk uang") while adding them to taxable gross (PMK 168/2023 Pasal 5(1)). -/
def withTaxableBenefit (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«idCoverBenefitsInKind».name (toJson (TaxKernel.K.«idCoverBenefitsInKind».int a + d)))) else c.raw }
def wageCharge (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) (adds : List (Nat × Int)) (name statute : String) : List Charge :=
  if g.companyOnly || adds.all (·.2 == 0) then [] else
  let c' := adds.foldl (fun c (i, d) => withTaxableBenefit c i d) g.household
  [flatCharge .pit name (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household)) (statute := statute)]
def adultsJ (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr g.household.raw).toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

def keyed (_ : CanonGlobal) : Bool := false
def adjust (g : CanonGlobal) : CanonGlobal := g
def extra (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  if (TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))) < "2023-01-01" then [] else
  wageCharge pit args g ((adultsJ g).zipIdx.map fun (a, i) => (i, pos (TaxKernel.K.«benefitsInKind».int a - TaxKernel.K.«benefitsInKindExempt».int a)))
    "PPh 21: benefits in kind" "UU PPh art. 4 (1) (a) (UU 7/2021); PP 55/2022 art. 22-24; PMK 66/2023; rates: 1.x model" 

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (ID)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { IdGlobal.dated with base := withCover IdGlobal.dated.base, years := IdGlobal.dated.years.map withCover }



end IdGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : IdGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : IdGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : IdGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : IdGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : IdGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
