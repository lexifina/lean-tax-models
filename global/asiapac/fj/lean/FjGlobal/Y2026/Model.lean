import FjGlobal.Model
import TaxKernel.Global2
import FjGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Fiji: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/fj.json` (reviewer M3: Excise Act amendments 13/2025, 18/2026 read; Budget Supplement 2026-27 ch. 9). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/fj_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed (B; builder 6): FNPF total 16 % from 1.8.2026, employee recovery 8/18 of total under s 39(1) (dated copy `Y2026/Pit`, `Y2026.PitLine`) |
| 1200, 5111 | same (B): Budget Supplement 2026-27 lists no rate change (reviewer M3) |
| 5121 excise | same (A): Acts 13/2025 and 18/2026 read (reviewer M3) |
-/

namespace FjGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "company rate and non-resident withholding (interest 10 %, dividends, royalties) unchanged: Budget Supplement 2026-27 ch. 9 lists incentives, deductions, loss carry-forward and the residents' interest exemption only; Act 9 of 2025 does not touch them; the 2026 Income Tax (Budget Amendment) Act is not on the Internet Archive (reviewer M3, B)"
  | "5111 VAT (two periods)" =>
    .same "VAT rates unchanged: the Budget Supplement 2026-27 lists only import VAT on electric vehicles and an import exemption (drug rehabilitation); the 2026 VAT (Budget Amendment) Act is not on the Internet Archive (reviewer M3, B)"
  | "5121 excise duty (Excise Act 1986)" =>
    .same "Excise Act Schedule 1 items 3.01-3.02 (beer $1.90/$2.21), 4.03-4.05 (spirits) and 5.02 (wine) not touched: Act 13 of 2025 (from 1.8.2025) amends s. 2, 28, Part 8B and item 3 (cider definition) only; Act 18 of 2026 adds liqueur items 4.06-4.07 only (reviewer M3, A)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Income Tax Act 2015 rates unchanged (Budget Supplement 2026-27 ch. 9 lists no rate measure; Act 9 of 2025 touches no rate); FNPF Act 2011 s 37(4A), inserted by Act 21 of 2026 s 2 from 1.8.2026: total 16 % until 31.7.2027, rounded to nearest cent; s 39(1) recovery remains 8/18 of mandated contributions, rounded up to the cent (official consolidation updated 10.8.2026); sources and conditions in owners/FJ/FIXES.md FJ-2026-1",
    families := familyYear,
    absent := [{ oecd := .payroll, why := "List screen (reviewer R14): FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full; (builder B13)" }, { oecd := .wealth, why := "List screen (reviewer R14): FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full; (builder B13)" }, { oecd := .estate, why := "List screen (reviewer R14): FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full; (builder B13)" }, { oecd := .transactions, why := "List screen (reviewer R14): FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full; (builder B13)" }] ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, FJI, general government S13, heading 4100, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. EY Worldwide Personal Tax and Immigration Guide 2026 (Fiji): Fiji does not impose tax on property, net worth, inheritances or gifts. Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X2)" }],
    notes := ["Fiji 2026: kernel 2.10.0 dated model; family statuses in FjGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] }

/-- Municipal rates (3 Dec 2026). Local Government Act 1972 (Laws of Fiji, laws.gov.fj, consolidated text read
3 Dec 2026) s. 58: «A Council may from time to time make and levy a general rate not exceeding in any one year
10 cents in the dollar on the unimproved value of all rateable land within the municipality»; s. 59 (1) (a):
special rates «shall not in the aggregate exceed 5 cents in the dollar on the unimproved value»; s. 61 (2): «The
rate ... shall be assessed upon the unimproved value of such land»; s. 75: recoverable from the owner, or from the
registered lessee. No exemption for an owner's dwelling (s. 60). The rate of the year is published by each council
in a newspaper (s. 72) and the Suva City Council rate of 2026 was not readable, so the rate is an input without a
default: `localRates.propertyTax` (percent of the unimproved value, general and special rates together, at most
15), applied to the `landValue` of the line's real estate (the unimproved value on the council's valuation roll).
Without both nothing is booked and the line is listed. The prompt-payment discount of s. 73A is not applied. -/
def fjLandValue (g : CanonGlobal) : Int :=
  let js := (TaxKernel.K.«assets».arr g.raw).toList
  (g.assets.zipIdx.map fun (a, i) => if a.kind.isRealEstate then max 0 (TaxKernel.K.«landValue».int (js.getD i Lean.Json.null)) else 0).foldl (· + ·) 0

def municipalRates : LocalTax :=
  { key := "propertyTax", name := "Municipal rates (unimproved value)",
    base := .amount (fun g => if g.entity == .company || fjLandValue g ≤ 0 then none else some (fjLandValue g)),
    unit := .percent, maxNum := 15, maxDen := 1,
    regionOf := fun g => (g.assets.find? (·.kind.isRealEstate)).map (·.region) |>.getD "",
    statute := "Local Government Act 1972 ss. 58, 59, 61: general rate up to 10 cents and special rates up to 5 cents in the dollar of the unimproved value, fixed by the council" }

def municipalRates26 : Family := municipalRates.family

def municipalRatesNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.assets.any (·.kind.isRealEstate) && fjLandValue g ≤ 0 then
    ["4100 Municipal rates: real estate without landValue (the unimproved value) is not computed"]
  else municipalRates.unknown g

/-- Employer share of mandated Fiji National Provident Fund (FNPF) contributions, tax year 2026.

Official statutory sources (verified 2026-12-04):
- Fiji National Provident Fund (Budget Amendment) Act 2026 (Act No. 21 of 2026), assented 17 July 2026,
  in force 1 August 2026 (s. 1(2)):
  Parliament of Fiji `https://www.parliament.gov.fj/wp-content/uploads/2026/07/Act-21-Fiji-National-Provident-Fund-Budget-Amendment-Act-2026.pdf`
  (text SHA-256 `f308110dac61ea09db291b7459ab60ce30f2d91561863c4eaf33c434a8aad13f`);
  Laws of Fiji `https://www.laws.gov.fj/api/show_pdf_lawsaspublished/1936`
  (held `owners/FJ/law/act21_2026.pdf`, SHA-256 `f28cf7faa12e58f4a61e6672ace3daa14c6840dc4a8bbbcd8d735c571248f64f`).
  s. 2 (inserting s. 37(4A)): "(4A) Notwithstanding subsection (4), the amount of contributions for an employee
  for a month from 1 August 2026 to 31 July 2027, is the amount equal to 16% of the total wages payable to
  the employee by the employer for the month, which must be rounded off to the nearest cent."
- Fiji National Provident Fund Act 2011 s. 37 (Laws of Fiji consolidated text updated 10 August 2026,
  `https://www.laws.gov.fj/api/retrieve_html/LOF.CAP219.FJAFJ11.S37`,
  SHA-256 `83768d611d9bc530660e502b4a65763830f9a6c9782fabf2c50f065221205b0e`):
  s. 37(1)(a): "No later than the last day of each following month an employer must— (a) pay to the Board,
  for each person who was an employee of the employer for all or part of the month, the amount of
  contributions calculated in accordance with this section."
  s. 37(4): "The amount of contributions for an employee for a month is the amount equal to 18% of the total
  wages payable to the employee by the employer for the month. The amount must be rounded up to the nearest cent."
- Fiji National Provident Fund Act 2011 s. 39 (Laws of Fiji consolidated text updated 10 August 2026,
  `https://www.laws.gov.fj/api/retrieve_html/LOF.CAP219.FJAFJ11.S39`,
  SHA-256 `668265fc6477547e89041b82829692ba655ae9af0aa243fb710b7e5f342a4f9f`):
  s. 39(1): "Despite any provision of a written law or contract to the contrary, an employer may recover from
  the employee an amount equal to eight-eighteenths or 44.4% (whichever is the greater) of the amount paid as
  mandated contributions for the month, rounded up to the nearest cent."

Year in force: 2026 (Jan-Jul under s. 37(4) at 18%; Aug-Dec under s. 37(4A) at 16%; employer net burden is
the mandated total less the s. 39(1) permitted employee recovery, matching `2100` so `2100 + 2200` equals the
mandated total).
Conditions:
- Covered employee with positive domestic wages (including positive domestic wage records in `incomes`): modelled.
- Annual wages distributed evenly across 12 months (`perPeriodIdx 12`, Jan-Jul vs Aug-Dec): modelled.
- Whole-FJD reporting per adult (half-up at ties, matching `FjGlobal.FnpfReporting.displayed`): modelled.
- Statutory exemptions (age under 15, wages <= $28/month, s. 4(5) exempt declarations), partial or waived
  employee recovery under s. 39(1), and voluntary s. 38 contributions: not modelled. -/
def fnpfEmployerMonthCents (mCents : Int) : Int :=
  divR .up (FjTax26.fnpfTotal * mCents) BP - FjTax26.fnpfMonthCents mCents

def fnpfEmployerMonthCents26 (mCents : Int) : Int :=
  divR .halfUp (FjTax26.fnpfTotal26 * mCents) BP - FjTax26.fnpfMonthCents26 mCents

def fnpfEmployerYearCents (w : Int) : Int :=
  if w ≤ 0 then 0 else
  perPeriodIdx 12 (fun i m => if i < 7 then fnpfEmployerMonthCents m else fnpfEmployerMonthCents26 m) (w * 100)

def fnpfEmployerYear (w : Int) : Int :=
  if w ≤ 0 then 0 else divR .halfUp (fnpfEmployerYearCents w) 100

def adultWages26 (g : CanonGlobal) (k : Nat) (base : Int) : Int :=
  base + sumInts ((g.incomes.filter fun i => i.kind == .wages && i.amount > 0 && !i.foreign && i.person == k).map (·.amount))

def employerFnpfFamily26 : Family :=
  { name := "2200 employer FNPF contribution",
    covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, k) =>
        let w := adultWages26 g k a.wages
        if w ≤ 0 || fnpfEmployerYear w ≤ 0 then none else
        some (charge .sscEmployer "Fiji National Provident Fund (employer share)" w id fnpfEmployerYear
          (event := s!"adult {k + 1}") (level := .social) (bearer := .employer)
          (statute := "FNPF Act 2011 ss. 37(1), 37(4), 37(4A) [Act 21 of 2026 s. 2], s. 39(1): mandated 18% Jan-Jul and 16% Aug-Dec 2026 less employee recovery (8/18 of mandated total)")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fnpfEmployerMonthCents 250000 + FjTax26.fnpfMonthCents 250000 == divR .up (FjTax26.fnpfTotal * 250000) BP
#guard fnpfEmployerMonthCents26 250000 + FjTax26.fnpfMonthCents26 250000 == divR .halfUp (FjTax26.fnpfTotal26 * 250000) BP
#guard fnpfEmployerYearCents 25000 == 238421 && fnpfEmployerYear 25000 == 2384
#guard fnpfEmployerYearCents 50000 == 476854 && fnpfEmployerYear 50000 == 4769
#guard fnpfEmployerYearCents 100000 == 953696 && fnpfEmployerYear 100000 == 9537
#guard fnpfEmployerYearCents 250000 == 2384256 && fnpfEmployerYear 250000 == 23843
#guard fnpfEmployerYear 0 == 0

def model : GlobalModel :=
  { FjGlobal.model.forYear plan with
    families := (FjGlobal.model.forYear plan).families ++ [municipalRates26, employerFnpfFamily26],
    unsupported := fun args g => (FjGlobal.model.forYear plan).unsupported args g ++ municipalRatesNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (FjGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end FjGlobal.Y2026

namespace FjGlobal
open TaxKernel TaxKernel.Global

/-- Fiji with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end FjGlobal
