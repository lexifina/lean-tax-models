import SgGlobal.Y2026.Model
import TaxKernel.Global2

/-!
# Singapore: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

* **Supplementary Retirement Scheme** (Income Tax Act 1947 s. 39 (2) (o): contributions deductible up to 15,300 for
  citizens and permanent residents, 35,700 for foreigners (adult `srsContribution`, `foreigner`); s. 10G: 50 % of
  qualifying withdrawals taxable (`srsWithdrawal`, `srsConcessionEligible`)), stacked on the 1.x income tax.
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
def withSrsFacts (c : Canon) (i : Nat) (relief taxableWithdrawal : Int) : Canon :=
  { c with raw := let as := arrField c.raw "adults"
                  if i < as.size then
                    c.raw.setObjVal! "adults" (Json.arr (as.modify i fun a =>
                      (a.setObjVal! "srsRelief" (toJson relief)).setObjVal! "srsTaxableWithdrawal" (toJson taxableWithdrawal)))
                  else c.raw }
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
-- ITA 1947 s. 39(2)(o): "there is to be allowed a deduction of the amount of such contribution up to"
-- the applicable cap; no relief for a suspended account or contributions withdrawn in the same year.
-- IRAS SRS contributions and tax relief, current page retrieved 27 Nov 2026: "Yearly maximum SRS
-- contributions ... $15,300 $35,700"; relief applies in the following YA, subject to the $80,000
-- overall relief cap. SHA-256 8488406f281ae8739fc642704fbf13ec3b3cdf2327a0f8f5b00faf7f6f5f8da6.
-- ITA 1947 s. 10G and IRAS Tax on SRS withdrawals: "50% of withdrawal sum" only for
-- qualifying withdrawal types; all other early withdrawals are fully taxable. The optional
-- srsConcessionEligible input must establish a qualifying type. Current IRAS page SHA-256
-- befc8ec9d5752a7f18a87d648f96dd3d0f20d53d5dcc04f06a8cb1d21d603690.
def srsFacts (g : CanonGlobal) : List (Nat × Int × Int) :=
  (adultsJ g).zipIdx.map fun (a, i) =>
    let ordinaryCap := if boolField a "foreigner" then 35700 else 15300
    let cap := pos (intField a "srsContributionCap" ordinaryCap)
    let returnedSameYear := pos (intField a "srsContributionWithdrawnSameYear")
    let contribution := pos (intField a "srsContribution")
    let relief0 := if boolField a "srsAccountSuspended" then 0 else min cap (pos (contribution - returnedSameYear))
    let relief := if boolField a "srsNorElection" then min relief0 (pos (intField a "srsNorApportionedContribution")) else relief0
    let withdrawal := pos (intField a "srsWithdrawal" - returnedSameYear)
    let taxable := if boolField a "srsConcessionEligible" then withdrawal / 2 else withdrawal
    (i, relief, taxable)
def srsCharge (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let facts := srsFacts g
  if g.companyOnly || facts.all (fun (_, relief, taxable) => relief == 0 && taxable == 0) then [] else
  let c' := facts.foldl (fun c (i, relief, taxable) => withSrsFacts c i relief taxable) g.household
  [flatCharge .pit "Income tax: SRS contributions and withdrawals"
    (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household))
    (statute := "Income Tax Act 1947 s. 39(2)(o) (eligible contribution deduction subject to cap and account conditions), s. 10G (withdrawal taxable amount); IRAS SRS contribution and withdrawal guidance retrieved 27 Nov 2026; concession only with input qualification")]
def extra (pit : List String → Canon → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  absdCharges g
  ++ srsCharge pit args g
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
