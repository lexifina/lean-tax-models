import AeGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# United Arab Emirates: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

Federal Decree-Law 47/2022 on the Taxation of Corporations and Businesses:
* **art. 18, art. 3 (2) (b)**: a Qualifying Free Zone Person (flag `freeZone`) pays 0 % on qualifying income and 9 % on the
  rest of its taxable income, with no 375,000 band; Cabinet Decision 100/2023 art. 3-4 and Ministerial Decision
  265/2023: it stays qualifying only while its non-qualifying revenue (`nonQualifyingRevenue`) is at most 5 % of its
  revenue or AED 5,000,000, whichever is less; otherwise its whole income is taxed under art. 3 (2) (a).
  `qualifyingIncome`: the taxable income from qualifying activities and transactions.
* **art. 61 and Ministerial Decision 120/2023**: gains on immovable property, intangible assets and financial assets
  held before the first tax period that accrued before it (by market value at its start) are excluded on election
  (`preRegimeGain`); the first tax period is the financial year starting on or after 1 June 2023 (art. 69).
-/

namespace AeGlobal.Cover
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

def deMinimis (g : CanonGlobal) : Bool := ci g "nonQualifyingRevenue" * 100 ≤ g.company.turnover * 5 && ci g "nonQualifyingRevenue" ≤ 5000000
def qfzp (g : CanonGlobal) : Bool := flag g TaxKernel.K.«freeZone» && deMinimis g
def keyed (g : CanonGlobal) : Bool := flag g TaxKernel.K.«freeZone» || TaxKernel.K.«preRegimeGain».hasEntry (coRaw g)
def adjust (g : CanonGlobal) : CanonGlobal :=
  let p := g.company.profit - pos (ci g "preRegimeGain")
  if qfzp g then setProfit g 0 else setProfit g p
def extra (_ : List String → HouseholdLine → Json) (_ : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !(qfzp g) then [] else
  -- 2 Dec 2026: Cabinet Decision 100/2023 art. 3 (1) (d) (Ministry of Finance text read): Qualifying Income includes
  -- «Any other income provided that the Qualifying Free Zone Person satisfies the de minimis requirements under
  -- Article (4)»; so within the de minimis limit the income from non-qualifying revenue is itself taxed at 0 %.
  -- Only income the chapeau of art. 3 (1) takes out (attributable to a domestic or foreign permanent establishment,
  -- art. 5; from immovable property, art. 6; art. 7 (2)) is Taxable Income at 9 %: stated by
  -- `company.freeZoneExcludedIncome` (absent: none).
  let excluded := pos (ci g "freeZoneExcludedIncome")
  if excluded == 0 then [] else
  [flatCharge .cit "Corporate Tax: Qualifying Free Zone Person (9 % on income outside Qualifying Income)" (mulBp excluded 900)
    (statute := "Federal Decree-Law 47/2022 art. 3 (2) (b), art. 18; Cabinet Decision 100/2023 art. 3 (1) chapeau and (d), arts. 4 to 7 (de minimis 5 % / AED 5 m as set by the Minister)")]

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (AE)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { AeGlobal.dated with base := withCover AeGlobal.dated.base, years := AeGlobal.dated.years.map withCover }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mulBp 1000000 900 == 90000

end AeGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : AeGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : AeGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : AeGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : AeGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : AeGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
