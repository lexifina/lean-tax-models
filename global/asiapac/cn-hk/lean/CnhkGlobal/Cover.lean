import CnhkGlobal.Y2026.Model
import TaxKernel.Global2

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

def fsie (g : CanonGlobal) : Int :=
  if cb g "economicSubstance" || g.company.participationBp ≥ 500 then 0 else pos (ci g "foreignPassiveReceived")
def keyed (g : CanonGlobal) : Bool :=
  ["aircraftLessor", "shipLessor", "fund", "fihv"].any (flag g ·) || has (coRaw g) "foreignSourceProfit" || has (coRaw g) "foreignPassiveReceived"
def adjust (g : CanonGlobal) : CanonGlobal :=
  let lease := if flag g "aircraftLessor" || flag g "shipLessor" then pos (ci g "leasingProfit") else 0
  let fund := if flag g "fund" || flag g "fihv" then pos (ci g "qualifyingTransactionsProfit") else 0
  setProfit g (g.company.profit - lease - fund - pos (ci g "foreignSourceProfit") + fsie g)
def extra (_ : List String → Canon → Json) (_ : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .company || !(flag g "aircraftLessor") then [] else
  [flatCharge .cit "Profits tax: qualifying aircraft lessor (half rate on 20 % of rentals)" (mulBp (mulBp (pos (ci g "leaseRentals")) 2000) 825)
    (statute := "Inland Revenue Ordinance Part 8AA, ss. 14G-14H (8.25 % on 20 % of gross rentals)")]

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p } else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (HK)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { CnhkGlobal.dated with base := withCover CnhkGlobal.dated.base, years := CnhkGlobal.dated.years.map withCover }

#guard mulBp (mulBp 100000000 2000) 825 == 1650000

end CnhkGlobal.Cover
