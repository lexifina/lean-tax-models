import UkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# United Kingdom 2026 (= 2026-27): Scottish LBTT on non-residential leases (4400)

## New input keys
Reads purchase objects from top-level `purchases[]`, `household.purchases[]`, or `company.purchases[]`:
* `kind` (or `type`): `"nonResidentialLease"` (also `"commercialLease"`, `"lease"` when `residential != true`)
* `region`: `"SCT"` (also `"Scotland"`, `"Scotland:..."`, `"S12..."`, `"UKM..."`; falls back to household/company/top-level `region`)
* `leaseNpv` (or `npv`): Net Present Value of rent in GBP (integer)
* `annualRent` (or `rent`) and `leaseTermYears` (or `termYears`): optional fallback to compute NPV at 3.5% temporal discount rate if `leaseNpv` is omitted/0
* `leasePremium` (or `premium`, `considerationOtherThanRent`, or `price` on a lease): optional chargeable consideration other than rent in GBP

## Official sources (2026)
1. Land and Buildings Transaction Tax (Scotland) Act 2013 (2013 asp 11), Sch. 19 paras. 1-9, Sch. 1 para. 3(1)(a), ss. 24-28:
   https://www.legislation.gov.uk/asp/2013/11/schedule/19/data.xml (valid 2026-04-01, no outstanding effects, sha256: 1cb16f81daddfef72a1238b1606d9e5f54a9a5e29d63007e0747f41bd72fadfe)
   * Sch. 19 para. 2: "Where the chargeable consideration for a chargeable transaction to which this schedule applies consists of rent (or includes rent and chargeable consideration other than rent), the tax chargeable is the sum of— (a) any tax chargeable on so much of the chargeable consideration as consists of rent, and (b) any tax chargeable on so much of the chargeable consideration other than rent."
   * Sch. 19 para. 4: Step 1 calculate NPV of rent payable over the term; Step 2 multiply slice in each band by tax rate; Step 3 sum.
   * Sch. 19 para. 7(1): "For the purposes of this schedule the 'temporal discount rate' is 3.5%."
   * Sch. 19 para. 9(2): if relevant annual rent is £1,000 or more, the nil rate band in Table B does not apply to consideration other than rent.
   * Sch. 1 para. 3(1)(a): residential leases are exempt (other than qualifying long leases).
2. LBTT (Tax Rates and Tax Bands) (Scotland) Order 2015 (SSI 2015/126), art. 4 and Schedule Table C (Rent), as amended by SSI 2020/24 art. 2 (effective 7.2.2020, current in 2026):
   https://www.legislation.gov.uk/ssi/2015/126/schedule/data.xml (sha256: 439feb78305ef9f986969b142f796f79171b9605f47e2dacaa727b4bec099c95)
   https://www.legislation.gov.uk/ssi/2020/24/data.xml (sha256: ad3a302b7017b3b315b95c2eda9ab4cf83f0ce374cdb0dc404a2d10f3b0b71a0)
   * Table C (Rent):
     - Nil rate band: "Not more than £150,000" -> "0%"
     - First tax band: "More than £150,000 but not more than £2 million" -> "1%"
     - Second tax band: "More than £2 million" -> "2%"
3. SSI 2015/126 Schedule Table B (non-residential consideration other than rent), as amended by SSI 2018/372 art. 2 (effective 25.1.2019, current in 2026):
   https://www.legislation.gov.uk/ssi/2018/372/data.xml (sha256: 6a614319b1288bb024f274c266efd1b4fd0f0dcff619c8a1c4aa70a14565a92a)
   * Table B: "Not more than £150,000" -> "0%"; "More than £150,000 but not more than £250,000" -> "1%"; "More than £250,000" -> "5%" (nil rate band removed when annual rent >= £1,000 per Sch. 19 para. 9(2)).
4. Revenue Scotland guidance (updated 7 May 2026):
   https://revenue.scot/taxes/land-buildings-transaction-tax/how-lbtt-applies-leases
   Worked example: lease NPV £906,704 -> (£906,704 - £150,000) * 1% = £7,567.04 -> £7,567 (truncated to whole GBP).

## Provision conditions
* Tax year 2026 (= 2026-27): modelled (`g.year == 2026`).
* Land in Scotland (`region`): modelled (`SCT`, `Scotland`, `Scotland:...`, `S12...`, `UKM...`).
* Non-residential lease (`kind` / `type`, `residential != true`): modelled (`nonResidentialLease`, `commercialLease`, `lease`).
* Exempt lease / charity relief (`exempt`, `charityRelief`): input flag (defaults to false).
* Rent NPV (`leaseNpv`, or computed from `annualRent` + `leaseTermYears` at 3.5%): modelled.
* Consideration other than rent / premium (`leasePremium`, `premium`, `considerationOtherThanRent`, `price`): modelled (with Sch. 19 para. 9(2) rule when `annualRent >= 1000`).
* Linked transactions (Sch. 19 paras. 13-17), 3-year lease reviews (Sch. 19 para. 10), assignments/surrenders, variable/uncertain rents beyond fixed annual rent, and special reliefs (group, sub-sale, sale-and-leaseback): not modelled.
-/

namespace UkGlobal.Req07LbttLease
open TaxKernel TaxKernel.Global

/-- SSI 2015/126 Schedule Table C (as amended by SSI 2020/24 art. 2):
0% up to £150,000; 1% over £150,000 up to £2,000,000; 2% over £2,000,000. -/
def rentSched26 : Schedule :=
  Schedule.ofList [(0, 0), (150000, 100), (2000000, 200)]

-- provenance: property (well-formedness of the parameter record)
theorem rentSched26_valid : TaxKernel.Schedule.wf rentSched26 = true := by decide

/-- SSI 2015/126 Schedule Table B (as amended by SSI 2018/372 art. 2):
0% up to £150,000; 1% over £150,000 up to £250,000; 5% over £250,000. -/
def nonResPremSched26 : Schedule :=
  Schedule.ofList [(0, 0), (150000, 100), (250000, 500)]

-- provenance: property (well-formedness of the parameter record)
theorem nonResPremSched26_valid : TaxKernel.Schedule.wf nonResPremSched26 = true := by decide

/-- LBTT(S)A 2013 Sch. 19 para. 9(2): nil rate band disapplied for consideration other than rent
where relevant annual rent >= £1,000 (1% from £0 up to £250,000; 5% over £250,000). -/
def nonResPremNoNilSched26 : Schedule :=
  Schedule.ofList [(0, 100), (250000, 500)]

-- provenance: property (well-formedness of the parameter record)
theorem nonResPremNoNilSched26_valid : TaxKernel.Schedule.wf nonResPremNoNilSched26 = true := by decide

/-- Scottish region predicate accepting ISO 3166-2:GB `SCT`, `Scotland`, `Scotland:...`, `S12...`, `UKM...`. -/
def isScotlandLeaseRegion (r : String) : Bool :=
  let u := r.trimAscii.toString.toLower
  u == "sct" || u == "scotland" || u.startsWith "scotland:" || u.startsWith "s12" || u.startsWith "ukm"

/-- LBTT(S)A 2013 Sch. 19 paras. 4 & 7(1): NPV of constant annual rent over `termYears`
at the 3.5% temporal discount rate (`1 / 1.035 = 200 / 207`). -/
def computeRentNpv (annualRent : Int) (termYears : Int) : Int :=
  if annualRent <= 0 || termYears <= 0 then 0 else
  let n : Nat := min termYears.toNat 200
  let p207 : Int := (207 : Int) ^ n
  let p200 : Int := (200 : Int) ^ n
  divR .down (pos annualRent * 200 * (p207 - p200)) (7 * p207)

/-- LBTT on rent NPV under SSI 2015/126 Table C, truncated to whole GBP. -/
def rentTax26 (npv : Int) : Int :=
  rentSched26.tax {} (pos npv)

/-- LBTT on lease consideration other than rent (premium) under SSI 2015/126 Table B
and LBTT(S)A 2013 Sch. 19 para. 9(2), truncated to whole GBP. -/
def premiumTax26 (prem annualRent : Int) : Int :=
  let sched := if annualRent >= 1000 then nonResPremNoNilSched26 else nonResPremSched26
  sched.tax {} (pos prem)

def purchaseRegion (g : CanonGlobal) (p : Lean.Json) : String :=
  let r := TaxKernel.K.«region».str p
  if !r.isEmpty then r else
  let rh := TaxKernel.K.«region».str g.household.raw
  if !rh.isEmpty then rh else
  let rc := TaxKernel.K.«region».str (g.raw.getObjValD TaxKernel.K.«company».name)
  if !rc.isEmpty then rc else TaxKernel.K.«region».str g.raw

def rawPurchases (g : CanonGlobal) : List Lean.Json :=
  let top := (TaxKernel.K.«purchases».arr g.raw).toList
  let hh := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok h => (TaxKernel.K.«purchases».arr h).toList
    | .error _ => []
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => (TaxKernel.K.«purchases».arr c).toList
    | .error _ => []
  top ++ hh ++ co

def isNonResLease (p : Lean.Json) : Bool :=
  let k0 := TaxKernel.K.«kind».str p
  let k := (if k0.isEmpty then TaxKernel.K.«type».str p else k0).trimAscii.toString.toLower
  let matchKind :=
    k == "nonresidentiallease" || k == "non_residential_lease" || k == "non-residential-lease" ||
    k == "commerciallease" || k == "commercial_lease" ||
    (k == "lease" && !TaxKernel.K.«residential».bool p)
  matchKind && !TaxKernel.K.«exempt».bool p && !TaxKernel.K.«charityRelief».bool p

def intFieldAny (p : Lean.Json) : List String -> Int
  | [] => 0
  | k :: ks =>
    match p.getObjVal? k with
    | .ok _ => intField p k
    | .error _ => intFieldAny p ks

def leaseCharges26 (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  (rawPurchases g).zipIdx.filterMap fun (p, i) =>
    if !isNonResLease p || !isScotlandLeaseRegion (purchaseRegion g p) then none else
    let annualRent := pos (intFieldAny p ["annualRent", "rent"])
    let termYears := intFieldAny p ["leaseTermYears", "termYears"]
    let npvExplicit := pos (intFieldAny p ["leaseNpv", "npv"])
    let npv := if npvExplicit > 0 then npvExplicit else computeRentNpv annualRent termYears
    let prem := pos (intFieldAny p ["leasePremium", "premium", "considerationOtherThanRent", "price"])
    let due := rentTax26 npv + premiumTax26 prem annualRent
    some (charge .transactions "Scottish LBTT (non-residential lease)" (npv + prem) id (fun _ => due)
      (event := s!"lease {i + 1}") (level := .state)
      (statute := "LBTT(S)A 2013 Sch. 19 paras. 2, 4, 7(1), 8-9; SSI 2015/126 art. 4 & Sch. Tables B-C (SSI 2020/24 art. 2, SSI 2018/372 art. 2)"))

set_option linter.unusedVariables false in
def family : Family :=
  { name := "4400 Scottish LBTT (non-residential leases)"
    covers := [.transactions]
    run := fun args g prev => leaseCharges26 g }

-- Revenue Scotland worked example (updated 7 May 2026): NPV £906,704 -> £7,567
-- provenance: official-example (cited, unverified)
#guard rentTax26 906704 == 7567
-- Band boundaries: Table C (0% to £150,000; 1% to £2,000,000; 2% above)
#guard rentTax26 0 == 0
#guard rentTax26 150000 == 0
#guard rentTax26 150001 == 0 -- £0.01 truncated down to £0
#guard rentTax26 150100 == 1
#guard rentTax26 2000000 == 18500
#guard rentTax26 2500000 == 28500
-- Premium with and without annualRent >= 1000 (Sch. 19 para. 9(2))
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard premiumTax26 100000 0 == 0
#guard premiumTax26 100000 1000 == 1000
#guard premiumTax26 300000 1000 == 5000

end UkGlobal.Req07LbttLease
