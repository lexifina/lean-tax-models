import SgGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# Singapore: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Supplementary Retirement Scheme** (Income Tax Act 1947 s. 39 (2) (o): contributions deductible up to 15,300 for
  citizens and permanent residents, 35,700 for foreigners (adult `srsContribution`, `foreigner`); s. 10L: 50 % of
  withdrawals after the statutory retirement age taxable (`srsWithdrawal`)), stacked on the 1.x income tax.
* **Additional buyer's stamp duty** (Stamp Duties Act 1929 First Schedule Art. 3 (bi), rates from 27 April 2023):
  residential purchases with `buyerProfile`: citizen first 0, second 20 %, third 30 %; permanent resident 5 / 30 / 35 %;
  foreigner 60 %; entity 65 %; trustee 65 % (from 9 May 2022; `lawDate` before: the beneficial owner's profile,
  `beneficiaryProfile`).
* **Productivity and Innovation Credit** (s. 37I, YA 2011-2018, `lawDate` in that period): cash payout of 40 % of up
  to 100,000 of qualifying expenditure (`picQualifyingSpend`).
-/

namespace SgGlobal.Cover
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

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  strField g.raw "lawAsOf" (strField g.household.raw "lawAsOf" (strField (g.raw.getObjValD "company") "lawAsOf" (strField g.raw "lawDate" "9999-12-31")))
def keyed (_ : CanonGlobal) : Bool := false
def adjust (g : CanonGlobal) : CanonGlobal := g
def absdRate (p : String) : Int :=
  match p with
  | "citizen2" => 2000 | "citizen3" => 3000 | "pr1" => 500 | "pr2" => 3000 | "pr3" => 3500
  | "foreigner" => 6000 | "entity" => 6500 | "trust" => 6500 | _ => 0
def absdCharges (g : CanonGlobal) : List Charge :=
  let rs := jArr g.raw "purchases"
  g.purchases.zipIdx.filterMap fun (p, i) =>
    let j := rs.getD i Json.null
    if p.kind != .home || !(has j "buyerProfile") then none else
    let prof0 := strField j "buyerProfile"
    let prof := if prof0 == "trust" && lawDate g < "2022-05-09" then strField j "beneficiaryProfile" "citizen1" else prof0
    some (flatCharge .transactions s!"Additional buyer's stamp duty (purchase {i + 1}, {prof})" (mulBp (max p.price p.assessed) (absdRate prof))
      (base := max p.price p.assessed) (statute := "Stamp Duties Act 1929 First Schedule Art. 3 (bi) (rates from 27 April 2023; trustees 65 % from 9 May 2022)"))
def srsAdds (g : CanonGlobal) : List (Nat × Int) :=
  (adultsJ g).zipIdx.map fun (a, i) =>
    let cap := if boolField a "foreigner" then 35700 else 15300
    (i, pos (intField a "srsWithdrawal") / 2 - min (pos (intField a "srsContribution")) cap)
def extra (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  absdCharges g
  ++ wageCharge pit args g (srsAdds g) "Income tax: SRS contributions and withdrawals" "Income Tax Act 1947 s. 39 (2) (o), s. 10L; rates: 1.x model"
  ++ (if g.entity == .company && has (coRaw g) "picQualifyingSpend" && lawDate g < "2018-12-31" then
        [flatCharge .cit "Productivity and Innovation Credit cash payout" (-(mulBp (min (pos (ci g "picQualifyingSpend")) 100000) 4000))
          (statute := "Income Tax Act s. 37I (YA 2013-2018: 40 % of up to 100,000)")] else [])

/-- A stated legal buyer profile takes precedence over the two coarse purchase flags.
The ordinary buyer duty remains in the base family; the profile duty is added once below. -/
def knownBuyerProfile (s : String) : Bool :=
  ["citizen1", "citizen2", "citizen3", "pr1", "pr2", "pr3", "foreigner", "entity", "trust"].contains s

def buyerDutyInput (g : CanonGlobal) : CanonGlobal :=
  let raws := jArr g.raw "purchases"
  { g with purchases := g.purchases.zipIdx.map fun (p, i) =>
      let profile := strField (raws.getD i Json.null) "buyerProfile"
      if p.kind == .home && knownBuyerProfile profile then
        { p with additionalHome := false, nonResident := false }
      else p }

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p }
  else if f.name == "4400 buyer's stamp duty" then
    { f with run := fun a g p => f.run a (buyerDutyInput g) p }
  else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (SG)", covers := [], run := fun args g _ => extra m.pit args g }

def withCover (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { SgGlobal.dated with base := withCover SgGlobal.dated.base, years := SgGlobal.dated.years.map withCover }

#guard absdRate "trust" == 6500

end SgGlobal.Cover
