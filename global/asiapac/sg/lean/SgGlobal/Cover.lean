import SgGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import SgGlobal.FamilyIds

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
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
def flag (g : CanonGlobal) (k : TaxKernel.InputKey) (_h : k.kind ∈ TaxKernel.boolKinds := by decide) : Bool :=
  g.company.flags.contains k.name
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
def setProfit (g : CanonGlobal) (p : Int) : CanonGlobal := { g with company := { g.company with profit := p } }
def withSrsFacts (c : HouseholdLine) (i : Nat) (relief taxableWithdrawal : Int) : HouseholdLine :=
  { c with raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then
                    c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a =>
                      (a.setObjVal! TaxKernel.K.«srsRelief».name (toJson relief)).setObjVal! TaxKernel.K.«srsTaxableWithdrawal».name (toJson taxableWithdrawal)))
                  else c.raw }
def adultsJ (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr g.household.raw).toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))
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
    if p.kind != .home || !(TaxKernel.K.«buyerProfile».hasEntry j) then none else
    let prof0 := TaxKernel.K.«buyerProfile».str j
    let prof := if prof0 == "trust" && lawDate g < "2022-05-09" then TaxKernel.K.«beneficiaryProfile».str j "citizen1" else prof0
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
    let ordinaryCap := if TaxKernel.K.«foreigner».bool a then 35700 else 15300
    let cap := pos (TaxKernel.K.«srsContributionCap».int a ordinaryCap)
    let returnedSameYear := pos (TaxKernel.K.«srsContributionWithdrawnSameYear».int a)
    let contribution := pos (TaxKernel.K.«srsContribution».int a)
    let relief0 := if TaxKernel.K.«srsAccountSuspended».bool a then 0 else min cap (pos (contribution - returnedSameYear))
    let relief := if TaxKernel.K.«srsNorElection».bool a then min relief0 (pos (TaxKernel.K.«srsNorApportionedContribution».int a)) else relief0
    let withdrawal := pos (TaxKernel.K.«srsWithdrawal».int a - returnedSameYear)
    let taxable := if TaxKernel.K.«srsConcessionEligible».bool a then withdrawal / 2 else withdrawal
    (i, relief, taxable)
def srsCharge (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  let facts := srsFacts g
  if g.companyOnly || facts.all (fun (_, relief, taxable) => relief == 0 && taxable == 0) then [] else
  let c' := facts.foldl (fun c (i, relief, taxable) => withSrsFacts c i relief taxable) g.household
  [flatCharge .pit "Income tax: SRS contributions and withdrawals"
    (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args g.household))
    (statute := "Income Tax Act 1947 s. 39(2)(o) (eligible contribution deduction subject to cap and account conditions), s. 10G (withdrawal taxable amount); IRAS SRS contribution and withdrawal guidance retrieved 27 Nov 2026; concession only with input qualification")]
def extra (pit : List String → HouseholdLine → Json) (args : List String) (g : CanonGlobal) : List Charge :=
  absdCharges g
  ++ srsCharge pit args g
  ++ (if g.entity == .company && TaxKernel.K.«picQualifyingSpend».hasEntry (coRaw g) && lawDate g < "2018-12-31" then
        [flatCharge .cit "Productivity and Innovation Credit cash payout" (-(mulBp (min (pos (ci g "picQualifyingSpend")) 100000) 4000))
          (statute := "Income Tax Act s. 37I (YA 2013-2018: 40 % of up to 100,000)")] else [])

/-- A stated legal buyer profile takes precedence over the two coarse purchase flags.
The ordinary buyer duty remains in the base family; the profile duty is added once below. -/
def knownBuyerProfile (s : String) : Bool :=
  ["citizen1", "citizen2", "citizen3", "pr1", "pr2", "pr3", "foreigner", "entity", "trust"].contains s

def buyerDutyInput (g : CanonGlobal) : CanonGlobal :=
  let raws := jArr g.raw "purchases"
  { g with purchases := g.purchases.zipIdx.map fun (p, i) =>
      let profile := TaxKernel.K.«buyerProfile».str (raws.getD i Json.null)
      if p.kind == .home && knownBuyerProfile profile then
        { p with additionalHome := false, nonResident := false }
      else p }

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p }
  else if f.id == some SgGlobal.FamilyIds.fam4400BuyerSStampDuty then
    { f with run := fun a g p => f.run a (buyerDutyInput g) p }
  else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (SG)", covers := [], run := fun args g _ => extra m.pit args g }

-- ITA10G(1): withdrawals exceeding contributions in the same year are taxable;
-- 10G(2): "a penalty of 5%" is separate from income tax; qualifying10G(3) types excepted.
-- 40C/40D require mixed-source allocation. These limitations must reach the final output,
-- since warnings in a temporary PIT line used for a delta charge are otherwise discarded.
-- Both2025/2026; heldSSO1-14Nov2024, https://sso.agc.gov.sg/Act/ITA1947,
-- SHA2566551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
def srsWarnings (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  -- s.40C(2): the other income is the SRS recipient's income, not the entire household's.
  -- Use the existing PIT allocation (half1 to the first adult, half2 to the second).
  let share (x : Int) (i : Nat) : Int :=
    if g.household.adults.length == 1 then x else if i == 0 then half1 x else half2 x
  let facts := (adultsJ g).zipIdx.map fun (a, i) =>
    let withdrawn := pos (TaxKernel.K.«srsWithdrawal».int a (TaxKernel.K.«retirementLumpSum».int a))
    let contributed := pos (TaxKernel.K.«srsContribution».int a (TaxKernel.K.«retirementSavingsContribution».int a))
    let excess := pos (withdrawn - contributed)
    let nonResident := match a.getObjVal? TaxKernel.K.«taxResident».name with
      | .ok (.bool false) => true
      | _ => false
    let pension := pos (TaxKernel.K.«pension».int a)
    -- CPF and qualified pre1993 fund portions remain exemptions for nonresidents.
    let exempt := if TaxKernel.K.«pensionCpf».bool a then pension
      else if TaxKernel.K.«pensionApprovedPre1993Qualified».bool a then
        min pension (pos (TaxKernel.K.«pensionExemptPre1993Portion».int a)) else 0
    let interestClass := TaxKernel.K.«interestSource».str g.household.raw
    let loanInterest := if ["domesticLoan", "nonApprovedBankSingapore", "unlicensedFinanceCompanySingapore",
        "pawnshopSingapore"].contains interestClass then share g.household.interest i else 0
    -- A loss also needs the mixed-source calculation; a positive-income-only check misses it.
    let otherSources := [TaxKernel.K.«wages».int a, TaxKernel.K.«selfEmployment».int a, pension - exempt,
      -- s.37(3)(a): an excluded passive rental deficit is not a mixed taxable source.
      share (pos g.household.rentalIncome) i, loanInterest,
      pos (TaxKernel.K.«housingTaxableBenefit».int a (TaxKernel.K.«employerHousingValue».int a)),
      pos (TaxKernel.K.«employeeShareTaxableBenefit».int a (TaxKernel.K.«employeeShareBenefit».int a)),
      -- ITA s.10B(1)(a): current nonobligatory employer CPF is another income source.
      pos (TaxKernel.K.«employerPensionContribution».int a)]
    let hasOther := otherSources.any fun amount => decide (amount != 0)
    (nonResident && decide (excess > 0) && hasOther,
      decide (excess > 0) && !TaxKernel.K.«srsConcessionEligible».bool a)
  (if facts.any (fun f => f.1) then
    ["Nonresident SRS with other income or losses: sections 40C/40D allocation is not computed; the reported tax is incomplete"] else []) ++
  (if facts.any (fun f => f.2) then
    ["SRS early-withdrawal penalty under section 10G(2) is separate from income tax and is not computed"] else [])

def withCover (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map wrap ++ [family m]
    unsupported := fun args g => m.unsupported args g ++ srsWarnings g }

def dated : DatedModel := { SgGlobal.dated with base := withCover SgGlobal.dated.base, years := SgGlobal.dated.years.map withCover }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absdRate "trust" == 6500

end SgGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : SgGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : SgGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : SgGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : SgGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : SgGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
