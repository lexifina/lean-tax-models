import FjGlobal.Model
import TaxKernel.Global2
import FjGlobal.Y2026.PitLine

/-!
# Fiji: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

9).

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: FNPF total 16 % from 1.8.2026, employee recovery 8/18 of total under s 39(1) (dated copy `Y2026/Pit`, `Y2026.PitLine`) |
| 1200, 5111 | same: Budget Supplement 2026-27 lists no rate change |
| 5121 excise | same: Acts 13/2025 and 18/2026 read |
-/

namespace FjGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" =>
    .same "company rate and non-resident withholding (interest 10 %, dividends, royalties) unchanged: Budget Supplement 2026-27 ch. 9 lists incentives, deductions, loss carry-forward and the residents' interest exemption only; Act 9 of 2025 does not touch them; the 2026 Income Tax (Budget Amendment) Act is not, archived copy"
  | "5111 VAT (two periods)" =>
    .same "VAT rates unchanged: the Budget Supplement 2026-27 lists only import VAT on electric vehicles and an import exemption (drug rehabilitation); the 2026 VAT (Budget Amendment) Act is not, archived copy"
  | "5121 excise duty (Excise Act 1986)" =>
    .same "Excise Act Schedule 1 items 3.01-3.02 (beer $1.90/$2.21), 4.03-4.05 (spirits) and 5.02 (wine) not touched: Act 13 of 2025 (from 1.8.2025) amends s. 2, 28, Part 8B and item 3 (cider definition) only; Act 18 of 2026 adds liqueur items 4.06-4.07 only"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Income Tax Act 2015 rates unchanged (Budget Supplement 2026-27 ch. 9 lists no rate measure; Act 9 of 2025 touches no rate); FNPF Act 2011 s 37(4A), inserted by Act 21 of 2026 s 2 from 1.8.2026: total 16 % until 31.7.2027, rounded to nearest cent; s 39(1) recovery remains 8/18 of mandated contributions, rounded up to the cent (official consolidation updated 10.8.2026); sources and conditions in owners/FJ/FIXES.md FJ-2026-1",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "List screen: FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full" }, { oecd := .payroll, why := "List screen: FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full" }, { oecd := .wealth, why := "List screen: FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full" }, { oecd := .estate, why := "List screen: FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full" }, { oecd := .transactions, why := "List screen: FRCS 2026-2027 National Budget Summary of Revenue Policies, the complete list of revenue measures from 1.8.2026 (bills 13-26 of 2026), read in full" }] ++ [{ oecd := .propertyRecurrent, why := "4100: not levied in 2025 and 2026: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, FJI, general government S13, heading 4100, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. EY Worldwide Personal Tax and Immigration Guide 2026 (Fiji): Fiji does not impose tax on property, net worth, inheritances or gifts. (dataset, no tax guide reviewed in 2026 contradicts)." }],
    notes := ["Fiji 2026: kernel 2.10.0 dated model; family statuses in FjGlobal/Y2026/Model.lean"],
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
  let js := (arrField g.raw "assets").toList
  (g.assets.zipIdx.map fun (a, i) => if a.kind.isRealEstate then max 0 (intField (js.getD i Lean.Json.null) "landValue") else 0).foldl (· + ·) 0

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

def model : GlobalModel :=
  { FjGlobal.model.forYear plan with
    families := (FjGlobal.model.forYear plan).families ++ [municipalRates26],
    unsupported := fun args g => (FjGlobal.model.forYear plan).unsupported args g ++ municipalRatesNotes26 g }

#guard (FjGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end FjGlobal.Y2026

namespace FjGlobal
open TaxKernel TaxKernel.Global

/-- Fiji with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end FjGlobal
