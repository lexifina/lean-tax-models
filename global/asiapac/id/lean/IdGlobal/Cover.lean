import IdGlobal.Y2026.Model
import TaxKernel.Global2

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
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? "company" with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
def flag (g : CanonGlobal) (k : String) : Bool := g.company.flags.contains k
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
def setProfit (g : CanonGlobal) (p : Int) : CanonGlobal := { g with company := { g.company with profit := p } }
/-- Keep noncash employment benefits out of BPJS Upah (PP 44/2015 Pasal 1(9):
"dinyatakan dalam bentuk uang") while adding them to taxable gross (PMK 168/2023 Pasal 5(1)). -/
def withTaxableBenefit (c : Canon) (i : Nat) (d : Int) : Canon :=
  { c with raw := let as := arrField c.raw "adults"
                  if i < as.size then c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a => a.setObjVal! "idCoverBenefitsInKind" (toJson (intField a "idCoverBenefitsInKind" + d)))) else c.raw }
def wageCharge (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) (adds : List (Nat × Int)) (name statute : String) : List Charge :=
  if g.companyOnly || adds.all (·.2 == 0) then [] else
  let c' := adds.foldl (fun c (i, d) => withTaxableBenefit c i d) g.household
  [flatCharge .pit name (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household)) (statute := statute)]
def adultsJ (g : CanonGlobal) : List Json := (arrField g.household.raw "adults").toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

def keyed (_ : CanonGlobal) : Bool := false
def adjust (g : CanonGlobal) : CanonGlobal := g
def extra (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  if (strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" (strField g.raw "lawDate" "9999-12-31")))) < "2023-01-01" then [] else
  wageCharge pit args g ((adultsJ g).zipIdx.map fun (a, i) => (i, pos (intField a "benefitsInKind" - intField a "benefitsInKindExempt")))
    "PPh 21: benefits in kind" "UU PPh art. 4 (1) (a) (UU 7/2021); PP 55/2022 art. 22-24; PMK 66/2023; rates: 1.x model" 

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (ID)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { IdGlobal.dated with base := withCover IdGlobal.dated.base, years := IdGlobal.dated.years.map withCover }



end IdGlobal.Cover
