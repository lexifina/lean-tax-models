import CnhkGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Hong Kong: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

Inland Revenue Ordinance (Cap. 112):
* **s. 14**: profits tax is charged only on profits arising in or derived from Hong Kong (`foreignSourceProfit` is
  left out); **ss. 15H-15T** (foreign-sourced income exemption, 2023): foreign-sourced dividends, interest, disposal
  gains and IP income received in Hong Kong by an entity of a multinational group (`foreignPassiveReceived`) are
  chargeable unless the economic substance requirement (`economicSubstance`) or, for dividends and gains, the
  participation requirement (stake of 5 %, `participationBp` 500) is met.
* **Part 8AA (ss. 14F-14N)**: a qualifying aircraft lessor (flag `aircraftLessor`) is charged at half the rate on 20 %
  of its gross rentals (`leaseRentals`) less deductions, instead of on its leasing profit (`leasingProfit`);
  **Part 8AB**: a qualifying ship lessor (flag `shipLessor`) is charged at 0 % on its leasing profit.
* **ss. 20AN-20AY, Part 8AC (2023)**: a fund (flag `fund`) or an eligible family-owned investment holding vehicle
  (flag `fihv`) is exempt on profits from qualifying transactions (`qualifyingTransactionsProfit`).
-/

namespace CnhkGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
/-- A company flag named at run time (not kind-checked; `flag` takes a declared key). -/
def flagByName (g : CanonGlobal) (k : String) : Bool := g.company.flags.contains k

def flag (g : CanonGlobal) (k : TaxKernel.InputKey) (_h : k.kind ∈ TaxKernel.boolKinds := by decide) : Bool :=
  flagByName g k.name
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

def fsie (g : CanonGlobal) : Int :=
  if cb g "economicSubstance" || g.company.participationBp ≥ 500 then 0 else pos (ci g "foreignPassiveReceived")
def keyed (g : CanonGlobal) : Bool :=
  ["aircraftLessor", "shipLessor", "fund", "fihv"].any (flagByName g ·) || TaxKernel.K.«foreignSourceProfit».hasEntry (coRaw g) || TaxKernel.K.«foreignPassiveReceived».hasEntry (coRaw g)
def adjust (g : CanonGlobal) : CanonGlobal :=
  let lease := if flag g TaxKernel.K.«aircraftLessor» || flag g TaxKernel.K.«shipLessor» then pos (ci g "leasingProfit") else 0
  let fund := if flagByName g TaxKernel.K.«fund».name || flag g TaxKernel.K.«fihv» then pos (ci g "qualifyingTransactionsProfit") else 0
  setProfit g (g.company.profit - lease - fund - pos (ci g "foreignSourceProfit") + fsie g)
def extra (_ : List String → HouseholdLine → Json) (_ : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !(flag g TaxKernel.K.«aircraftLessor») then [] else
  [flatCharge .cit "Profits tax: qualifying aircraft lessor (half rate on 20 % of rentals)" (mulBp (mulBp (pos (ci g "leaseRentals")) 2000) 825)
    (statute := "Inland Revenue Ordinance Part 8AA, ss. 14G-14H (8.25 % on 20 % of gross rentals)")]

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (HK)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { CnhkGlobal.dated with base := withCover CnhkGlobal.dated.base, years := CnhkGlobal.dated.years.map withCover }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mulBp (mulBp 100000000 2000) 825 == 1650000

-- O3C literal pins: begin
-- provenance: statute (IRO Part 8AA ss. 14G-14H: 8.25 % (half of 16.5 %) on 20 % of gross lease rentals)
-- 100,000,003 * 20 % = 20,000,000.6 -> 20,000,001 (half up); * 8.25 % = 1,650,000.08 -> 1,650,000
def o3cAir : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { flags := ["aircraftLessor"] }, raw := Json.mkObj [("company", Json.mkObj [("leaseRentals", toJson (100000003 : Int)), ("foreignPassiveReceived", toJson (700001 : Int))])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (extra (fun _ _ => Json.null) [] o3cAir).map (·.due) == [1650000]
-- provenance: statute (IRO s. 15H/15M: participation exemption needs at least 5 % equity interest; below it the received foreign passive income is charged)
#guard fsie { o3cAir with company := { o3cAir.company with participationBp := 499 } } == 700001
#guard fsie { o3cAir with company := { o3cAir.company with participationBp := 500 } } == 0
-- O3C literal pins: end

end CnhkGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : CnhkGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : CnhkGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : CnhkGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : CnhkGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : CnhkGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
