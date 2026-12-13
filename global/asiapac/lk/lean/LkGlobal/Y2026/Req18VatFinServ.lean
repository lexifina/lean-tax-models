import TaxKernel.Global.Consumption
import LkGlobal.Consumption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Sri Lanka 2026 — VAT on Financial Services (Value Addition Basis, Chapter IIIA)

## Statutory sources (official held copies)
1. **Value Added Tax Act, No. 14 of 2002 (Consolidation up to 2025)**, Chapter IIIA (ss. 25A–25G):
   - URL: `https://www.ird.gov.lk/en/publications/Value%20Added%20Tax_Acts/VAT_Act_No_14[E]_2002_%28Consolidation_2025%29.pdf`
   - Compiled 2025-12-26; sha256 `320f407077a8762b894b4cfb4fc2ff061569a7b57e278ef75f2de6d75efa3ba1`.
2. **Value Added Tax (Amendment) Act, No. 14 of 2026**, s. 7 (amending s. 25C(1), (3), (5)):
   - URL: `https://www.ird.gov.lk/en/publications/Value%20Added%20Tax_Acts/VAT_Act_No_14-2026_E.PDF`
   - Certified 2026-06-30 (Gazette 2026-07-03); sha256 `6707f29c113cce8c93368ed9cd69e6fb9b53406d1d73627fbc68268e17325444`.

## Provisions modelled (tax year 2026)
* **s. 25A (1)**: Charges Value Added Tax under Chapter IIIA on the supply of financial services in Sri Lanka,
  notwithstanding Chapters I–III and the First Schedule exemption (s. 25A (1) and s. 25C (5) (a) cite First Schedule
  Part II item (b)(x), while the general VAT exemption for financial services moved to First Schedule Part III
  item (b)(viii) from 1 Jan 2024).
  Exempt entities (s. 25A (1) (iv) and proviso): Co-operative Society (`coOpSociety`), Lady Lochore Loan Fund
  (`ladyLochore`), Central Bank of Sri Lanka (`centralBank`), Sri Lanka Deposit Insurance Scheme (`depositInsurance`),
  Unit Trust (`unitTrust`), and Mutual Fund (`mutualFund`).
* **s. 25A (2) (d)** (in force from 2 May 2016, unchanged in 2026): registration required where the value of financial
  service supplies exceeds Rs 3,000,000 in three months or Rs 12,000,000 in twelve months (annual threshold `12000000`
  modelled for companies).
* **s. 25C (1) & (1) (ii)** (as amended by Act No. 14 of 2026 s. 7 (1)): tax is levied on total value addition
  (net profit/loss before income tax, adjusted for economic depreciation, plus employee emoluments under IRA No. 24
  of 2017 s. 5 (2) excluding s. 5 (3) (b)), computed for periods from 1 January 2011 based on net profit/loss
  **after deduction of the tax payable under Chapter IIIA**:
  for pre-tax value addition `V`, `T = r * (V - T) = floor(V * r / (1 + r))`.
  The tax is charged on the specified institution's value addition, not on the price of a service: household spending
  on `"financial"` services carries no separate charge (noted in `unsupported`; review, 30 Nov 2026).
* **s. 25C (3) (g)-(h)** (as amended by Act No. 14 of 2026 s. 7 (2)):
  - 2026-01-01 to 2026-06-30: **18%** (`1800` bp).
  - On or after 2026-07-01: **20.5%** (`2050` bp).
  An annual company line without a `date` takes half the year's value addition at each rate (taxable periods are
  calendar months, s. 25C (6)); with a `date`, the whole value addition takes that date's rate.
* **s. 25C (5) (a)-(c)**: value addition attributable to non-financial exempt supplies, zero-rated supplies, and
  standard-VAT taxable supplies is treated as zero (modelled via optional `company.vatFsShareBp`).
* **s. 25C (6)**: no tax if value addition does not exceed Rs 75,000 per calendar month (annualised Rs 900,000;
  Rs 75,000 when `company.vatFsPeriod = "month"`).

## Optional new input keys (all optional; standard `consumption` and `company` fields work without them)
* Top-level: `date` (`YYYY-MM-DD`; absent: the annual split above), `vatFsExempt` (Bool),
  `supplierType` (String: exempt entity tags under s. 25A (1) (iv) / proviso).
* `company`: `sector` / `flags` (`"bank"`, `"financial"`, `"financialServices"`, `"financeCompany"`,
  `"specifiedInstitution"`, or exempt tags `"coOpSociety"`, `"ladyLochore"`, `"centralBank"`, `"depositInsurance"`,
  `"unitTrust"`, `"mutualFund"`), `vatFsValueAddition` (Int, overrides `profit + payroll`), `vatFsEconDepAdj` (Int),
  `vatFsShareBp` (Int, 0..10000, default 10000), `vatFsNetOfTax` (Bool, true if base is already net of Chapter IIIA VAT),
  `vatFsPeriod` (`"month"` for monthly Rs 75,000 threshold, default annual Rs 900,000), `vatFsRegistered` (Bool),
  `vatFsExempt` (Bool).
-/

namespace LkGlobal.Y2026.Req18VatFinServ
open TaxKernel TaxKernel.Global

/-- Registration threshold for financial services supplies over 12 months (VAT Act s. 25A (2) (d)). -/
def regThresholdAnnual : Int := 12000000

/-- Monthly de minimis on value addition (VAT Act s. 25C (6)): Rs 75,000/month (Rs 900,000/year). -/
def deMinimisMonthly : Int := 75000
def deMinimisAnnual : Int := 900000

/-- Entity tags excluded from Chapter IIIA under s. 25A (1) (iv) and its proviso. -/
def exemptSupplierTags : List String :=
  ["coOpSociety", "ladyLochore", "centralBank", "depositInsurance", "unitTrust", "mutualFund"]

/-- Company sector/flag tags identifying a supplier of financial services under ss. 25A (1), 25F, 25G. -/
def finSectorTags : List String :=
  ["bank", "financial", "financialServices", "financeCompany", "specifiedInstitution"]

/-- Effective date for Chapter IIIA rate lookup (line date, else top-level date, else 2026-07-01). -/
def effectiveDate (g : CanonGlobal) (line : Lean.Json := Lean.Json.null) : String :=
  let ld := TaxKernel.K.«date».str line
  if ld != "" then ld else
  let gd := TaxKernel.K.«date».str g.raw
  if gd != "" then gd else "2026-07-01"

/-- Chapter IIIA rate in basis points for tax year 2026:
18% (`1800` bp) through 2026-06-30 (s. 25C (3) (g)); 20.5% (`2050` bp) from 2026-07-01 (s. 25C (3) (h),
as amended by VAT (Amendment) Act, No. 14 of 2026 s. 7 (2)). -/
def rateBpAt (date : String) : Int :=
  if date >= "2026-07-01" then 2050 else 1800

/-- Tax-inclusive / after-deduction VAT on financial services: `floor(base * r / (1 + r))` (s. 25C (1) (ii)). -/
def taxInclusive (base rateBp : Int) : Int :=
  if base ≤ 0 || rateBp ≤ 0 then 0 else divR .down (base * rateBp) (BP + rateBp)

/-- Tax-exclusive VAT on net-of-tax value addition: `floor(base * r)` (s. 25C (3)). -/
def taxExclusive (base rateBp : Int) : Int :=
  if base ≤ 0 || rateBp ≤ 0 then 0 else divR .down (base * rateBp) BP

/-- An annual line (no date): half the value addition in January-June at 18 %, half in July-December at 20.5 %. -/
def annualTax (va : Int) (netOfTax : Bool) : Int :=
  let h1 := va / 2
  let h2 := va - h1
  if netOfTax then taxExclusive h1 1800 + taxExclusive h2 2050 else taxInclusive h1 1800 + taxInclusive h2 2050

def annualCite : String :=
  "VAT Act No. 14 of 2002 ss. 25A (1), 25C (1) (ii), 25C (3) (g) (18 % to 2026-06-30) and (h) (20.5 % from 2026-07-01, Act No. 14 of 2026 s. 7 (2)), 25C (5) (a); annual line: half the value addition at each rate"

def rateCite (date : String) : String :=
  if date >= "2026-07-01" then
    "VAT Act No. 14 of 2002 ss. 25A (1), 25C (1) (ii), 25C (3) (h) (20.5 % from 2026-07-01, Act No. 14 of 2026 s. 7 (2) (b)), 25C (5) (a)"
  else
    "VAT Act No. 14 of 2002 ss. 25A (1), 25C (1) (ii), 25C (3) (g) (18 % to 2026-06-30, Act No. 14 of 2026 s. 7 (2) (a)), 25C (5) (a)"

def lineExempt (g : CanonGlobal) (line : Lean.Json) : Bool :=
  TaxKernel.K.«vatFsExempt».bool g.raw false
  || TaxKernel.K.«vatFsExempt».bool line false
  || exemptSupplierTags.contains (TaxKernel.K.«supplierType».str line)
  || exemptSupplierTags.contains (TaxKernel.K.«supplierType».str g.raw)

/-- Consumption-basket path: embedded Chapter IIIA VAT on `good = "financial"` spending. -/
def basketCharges (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  let rawLines := TaxKernel.K.«consumption».arr g.raw
  let finItems := g.consumption.zipIdx.filterMap fun (s, i) =>
    if s.good != .financial || s.amount ≤ 0 then none else
    let line := (rawLines[i]?).getD Lean.Json.null
    let d := effectiveDate g line
    let tax := if lineExempt g line then 0 else taxInclusive s.amount (rateBpAt d)
    some (s.amount, tax, d)
  if finItems.isEmpty then [] else
  let totalBase := isum (finItems.map fun (a, _, _) => a)
  let totalDue := isum (finItems.map fun (_, t, _) => t)
  let firstDate := (finItems.head?.map fun (_, _, d) => d).getD (effectiveDate g)
  [charge .vat "VAT on financial services (Chapter IIIA)" totalBase id (fun _ => totalDue)
    (event := "financialServices") (bearer := .consumer) (statute := rateCite firstDate)]

/-- Company / financial-institution path: direct value-addition calculation under ss. 25A, 25C, 25G. -/
def companyCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company then [] else
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let secs := LkGlobal.Consumption.sectorsOf g
  let hasExplicitVa := TaxKernel.K.«vatFsValueAddition».int co (-1) >= 0
  let hasFinSales := g.company.sales.any fun s => s.good == .financial && !s.exported && s.net > 0
  let isFin := secs.any (fun s => finSectorTags.contains s) || hasExplicitVa || hasFinSales
  if !isFin then [] else
  let isExempt := TaxKernel.K.«vatFsExempt».bool co false || secs.any (fun s => exemptSupplierTags.contains s)
  let d := effectiveDate g
  let dated := TaxKernel.K.«date».str g.raw != ""
  let rbp := rateBpAt d
  let rawVa :=
    let expl := TaxKernel.K.«vatFsValueAddition».int co (-1)
    if expl >= 0 then expl
    else max 0 (g.company.profit + g.company.payroll + TaxKernel.K.«vatFsEconDepAdj».int co 0)
  let shareBp := max 0 (min BP (TaxKernel.K.«vatFsShareBp».int co BP))
  let va := divR .down (rawVa * shareBp) BP
  let deMinimis := if TaxKernel.K.«vatFsPeriod».str co "" == "month" then deMinimisMonthly else deMinimisAnnual
  let belowReg := g.company.turnover > 0 && g.company.turnover ≤ regThresholdAnnual && !TaxKernel.K.«vatFsRegistered».bool co false
  let netOfTax := TaxKernel.K.«vatFsNetOfTax».bool co false
  let due :=
    if isExempt || belowReg || va ≤ deMinimis then 0
    else if !dated then annualTax va netOfTax
    else if netOfTax then taxExclusive va rbp
    else taxInclusive va rbp
  [charge .vat "VAT on financial services (Chapter IIIA, value addition)" va id (fun _ => due)
    (event := "financialServicesValueAddition") (bearer := .entity)
    (statute := (if dated then rateCite d else annualCite) ++ "; ss. 25A (2) (d), 25C (6)")]

def family : Family :=
  { name := "5111 VAT on financial services (Chapter IIIA)",
    covers := [.vat],
    run := fun _ g _ =>
      if g.year != 2026 then []
      else companyCharges g }

def families : List Family := [family]

def unsupported (g : CanonGlobal) : List String :=
  if g.year == 2026 && g.consumption.any (fun s => s.good == .financial && s.amount > 0) then
    ["5111 VAT on financial services (VAT Act Chapter IIIA): charged on the specified institution's value addition (s. 25C (1)), not on the price; household spending on financial services carries no separate charge"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rateBpAt "2026-03-01" == 1800
#guard rateBpAt "2026-06-30" == 1800
#guard rateBpAt "2026-07-01" == 2050
#guard taxInclusive 10000000 2050 == 1701244
#guard taxInclusive 10000000 1800 == 1525423
#guard taxExclusive 10000000 2050 == 2050000
#guard taxExclusive 10000000 1800 == 1800000
-- annual line: 5 000 000 x 18/118 = 762 711; 5 000 000 x 20.5/120.5 = 850 622
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualTax 10000000 false == 1613333
#guard annualTax 10000000 true == 1925000

end LkGlobal.Y2026.Req18VatFinServ

-- B6 statute tests: begin (rupees, company lines dated 1 March 2026 (18 % period), value addition given net of tax; expected values by arithmetic from the anchored thresholds (LkGlobal/Anchors.lean) and the quoted VAT Act sections; not the model's output)
/- VAT Act s. 25A (2) (d): a supplier of financial services with supplies of at most Rs 12 000 000 over 12 months is
   not liable (not registered). Value addition 1 000 000: turnover 12 000 000 -> 0; 12 000 001 -> 18 % x 1 000 000 = 180 000. -/
-- provenance: statute (VAT Act s. 25A (2) (d) Rs 12 000 000, via anchor anchor_LkGlobal_Y2026_Req18VatFinServ_regThresholdAnnual; 18 % to 30 June 2026)
#guard (LkGlobal.Y2026.Req18VatFinServ.companyCharges { id := "l", year := 2026, entity := .company, household := default, company := { turnover := 12000000 }, raw := Lean.Json.mkObj [("date", "2026-03-01"), ("company", Lean.Json.mkObj [("vatFsValueAddition", 1000000), ("vatFsNetOfTax", true)])] }).map (·.due) == [0]
#guard (LkGlobal.Y2026.Req18VatFinServ.companyCharges { id := "l", year := 2026, entity := .company, household := default, company := { turnover := 12000001 }, raw := Lean.Json.mkObj [("date", "2026-03-01"), ("company", Lean.Json.mkObj [("vatFsValueAddition", 1000000), ("vatFsNetOfTax", true)])] }).map (·.due) == [180000]
/- s. 25C (6): no tax while the value addition of a month is at most Rs 75 000. Monthly period, turnover 20 000 000:
   value addition 75 000 -> 0; 75 001 -> 18 % = 13 500,18 -> 13 500; 100 000 -> 18 000. -/
-- provenance: statute (VAT Act s. 25C (6) Rs 75 000 a month, via anchor anchor_LkGlobal_Y2026_Req18VatFinServ_deMinimisMonthly)
#guard (LkGlobal.Y2026.Req18VatFinServ.companyCharges { id := "l", year := 2026, entity := .company, household := default, company := { turnover := 20000000 }, raw := Lean.Json.mkObj [("date", "2026-03-01"), ("company", Lean.Json.mkObj [("vatFsValueAddition", 75000), ("vatFsNetOfTax", true), ("vatFsPeriod", "month")])] }).map (·.due) == [0]
#guard (LkGlobal.Y2026.Req18VatFinServ.companyCharges { id := "l", year := 2026, entity := .company, household := default, company := { turnover := 20000000 }, raw := Lean.Json.mkObj [("date", "2026-03-01"), ("company", Lean.Json.mkObj [("vatFsValueAddition", 75001), ("vatFsNetOfTax", true), ("vatFsPeriod", "month")])] }).map (·.due) == [13500]
#guard (LkGlobal.Y2026.Req18VatFinServ.companyCharges { id := "l", year := 2026, entity := .company, household := default, company := { turnover := 20000000 }, raw := Lean.Json.mkObj [("date", "2026-03-01"), ("company", Lean.Json.mkObj [("vatFsValueAddition", 100000), ("vatFsNetOfTax", true), ("vatFsPeriod", "month")])] }).map (·.due) == [18000]
-- B6 statute tests: end
