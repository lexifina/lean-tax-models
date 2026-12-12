import NzGlobal.Model
import NzGlobal.Y2024.Model

/-!
# New Zealand: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/nz.json` (IRD pages Nov 2026) and the ITA 2007 versions of 2026 read for the 2025 build. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/nz_cfg.json`.
Alcohol citation overlay: `cover/Y26D/tools/nz_alcohol_annotation_generator.py`,
from `cover/Y26D/generator_inputs/nz_alcohol_annotation2026.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged (B): income year 2026-27 keeps the 2025-26 table (IRD) |
| 1200 company tax + NRWT | unchanged (ITA 2007 versions as at 1.1.2026 and 10.7.2026) |
| 5111 GST | kept (B); alcohol July 2026 indexation read; other excise C |
| stacked bright-line, customs | unknown |
-/

namespace NzGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((NzGlobal.model.families.filter fun f => ["5111 GST; 5121 excise duty", "1200 corporate income tax and withholding"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Bright-line test: residential land sold within 2 years (income)", "Customs import duty (applied tariff, WTO IDB 2025)", "Excise duty (smoking tobacco)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 GST; 5121 excise duty" => .replace ((NzGlobal.model.families.filter (·.name == "5111 GST; 5121 excise duty")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Bright-line test: residential land sold within 2 years (income)", "Customs import duty (applied tariff, WTO IDB 2025)", "Excise duty (smoking tobacco)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax == "Excise duty (alcohol)" then "; July 2026 alcohol rate indexation read: Excise and Excise-equivalent Duties Table (Alcoholic Beverages Indexation) Amendment Order 2026 cls. 2 and 4(1), effective 2026-07-01; https://www.customs.govt.nz/media/hghdwtzg/ccs260403-oic-alcoholic-beverage-excise-2026-fa.pdf; earlier-period rates, product eligibility and rounding unchanged" else if (["Excise", "Excise duty (alcohol)", "Excise duty (cigarettes)", "Excise duty (motor spirit)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: IRD GST page (Nov 2026): 15 % (GST Act s. 8 (1) not read in a 2026 version): B") } })
  | "1200 corporate income tax and withholding" => .replace ((NzGlobal.model.families.filter (·.name == "1200 corporate income tax and withholding")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Bright-line test: residential land sold within 2 years (income)", "Customs import duty (applied tariff, WTO IDB 2025)", "Excise duty (alcohol)", "Excise duty (cigarettes)", "Excise duty (motor spirit)", "Excise duty (smoking tobacco)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["Excise", "Excise duty (alcohol)", "Excise duty (cigarettes)", "Excise duty (motor spirit)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: Income Tax Act 2007 Sch. 1 Part A cl. 2 (28 %) read in the version as at 10 July 2026 (unchanged since 2011, A); ss. RF 7, RF 8 (NRWT 15 % / 30 %) read in the official version as at 1 January 2026 (B) (both read for the 2025 build, NzGlobal/Corporate.lean)") } })
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 notification identical to 2025 on the 22 HS6 subheadings (2716 electricity: no rate either year; reviewer M5, B)"
  | "1100 income stacked on the 1.x income tax" =>
    -- withStack family (PATTERN 2): rebuilt on this key's PIT (.same: the 1.x NzTax as in 2025-26), never reused
    .replace (((NzGlobal.model0.withStack NzGlobal.Stack.rules).families.filter (·.name == "1100 income stacked on the 1.x income tax")).map fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if (["Excise", "Excise duty (alcohol)", "Excise duty (cigarettes)", "Excise duty (motor spirit)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: Inland Revenue bright-line page (sitemap lastmod 31.3.2026, read 23.11.2026): the 2-year period for sales on or after 1.7.2024, no later change announced; ITA 2007 not re-read (legislation.govt.nz refuses the build server) (reviewer R6; builder B8, B); stacked on this key's PIT (.same)") } })
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "income year 2026-27: IRD tax-rates page (Nov 2026, citing April 2026 guides) keeps the 'From 1 April 2025' table (10.5 / 17.5 / 30 / 33 / 39 % at 15 600 / 53 500 / 78 100 / 180 000) and IETC as modelled (official secondary, ITA 2007 Sch. 1 not read: B); ACC earners' levy, FTC and Best Start 2026-27 not read (2025-26 values kept)",
    families := familyYear,
    absent := [{ oecd := .estate, why := "2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, NZL, general government S13, heading 4300, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % o ... (builder X2)" }, { oecd := .wealth, why := "2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, NZL, general government S13, heading 4200, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % o ... (builder X2)" }, { oecd := .transactions, why := "PwC WWTS New Zealand reviewed 6.7.2026: \"Stamp duty has been abolished in respect of instruments executed after 20 May 1999.\" No land transfer duty in 2026 (the bright-line test is income tax, ent ... (builder B15)" }, { oecd := .sscEmployer, why := "No social security contributions; ACC levies are non-tax compulsory payments in OECD Revenue Statistics. 2026: every version of the Accident Compensation Act 2001 in the window read in new-zealand-law (Statutes Amendment Act 2025 ss 43, 286, 331; SL 2025/238; Taxation (Annual Rates for 2025-26 ...) Act 2026 s 245; editorial) is administrative (reviewer R1, B; builder B1)" }],
    notes := ["New Zealand 2026: kernel 2.10.0 dated model; family statuses in NzGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g }

/-- Council rates on a home (2 Dec 2026). Rates are set by each council under the Local Government (Rating) Act
2002 (its sections were not readable on legislation.govt.nz on 2 Dec 2026). Booked here: Auckland Council, the
largest council, «Rates setting 2026/2027», resolution of the Governing Body of 30 June 2026 (the council's meeting
portal, read 2 Dec 2026), all amounts including GST: «a Uniform Annual General Charge be set, for all rateable land,
at $663 (including GST) per separately used or inhabited part of a rating unit»; general rate on capital value,
Urban residential 0.00245841 in the dollar; Water Quality Targeted Rate 0.00001116, Natural Environment Targeted
Rate 0.00003567 and Climate Action Transport Targeted Rate (Urban residential) 0.00005640 in the dollar of capital
value; waste management targeted rates: minimum base charge 42.72, standard recycling 111.61, standard refuse
203.41 and food scraps 71.81 a part. One part (one dwelling) for each `home` asset; the capital value is the
asset's assessed value (the rating valuation), else its market value. The 2026/2027 rates (from 1 July 2026) are
booked for twelve months. An asset whose `region` names another council is not rated (its rates are not held) and
is listed. Local board, wastewater and other targeted rates of particular areas are not applied. -/
def nzAuckland (a : Asset) : Bool := ["", "Auckland", "auckland", "AKL"].contains a.region

def councilRates26 : Family :=
  { name := "4100 Council rates (Auckland, urban residential)", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.assets.zipIdx.filterMap fun (a, i) =>
        if a.kind != .home || !nzAuckland a then none else
        let cv := pos a.statutoryValue
        -- 0.00245841 + 0.00001116 + 0.00003567 + 0.00005640 = 0.00256164 in the dollar; fixed 663 + 42.72 + 111.61 + 203.41 + 71.81 = 1,092.55
        let due := divR .halfUp (cv * 256164 + 109255 * 1000000) 100000000
        some (flatCharge .propertyRecurrent "Council rates (general rate, UAGC and targeted rates)" due (event := s!"asset {i + 1}") (level := .local) (base := cv)
          (statute := "Auckland Council, Rates setting 2026/2027 (30 June 2026): UAGC $663; urban residential general rate 0.00245841 and targeted rates 0.00010323 in the dollar of capital value; waste charges $429.55")) }

def councilRatesNotes26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (if g.assets.any (fun a => a.kind == .home && !nzAuckland a) then
    ["4100 Council rates: a home outside Auckland is not rated (the rates of its council are not held)"] else []) ++
  (if g.assets.any (fun a => a.kind == .home && nzAuckland a) then
    ["4100 Council rates: Auckland Council 2026/2027 urban residential rates for twelve months, one dwelling, standard waste services; wastewater and local targeted rates not applied"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((councilRates26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 1280000 }] } []).map (·.due)) == [4371]

def model : GlobalModel :=
  { NzGlobal.model.forYear plan with
    families := (NzGlobal.model.forYear plan).families ++ [councilRates26],
    unsupported := fun args g => (NzGlobal.model.forYear plan).unsupported args g ++ councilRatesNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (NzGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard ((NzGlobal.model0.withStack NzGlobal.Stack.rules).families.filter (·.name == "1100 income stacked on the 1.x income tax")).length == 1
#guard model.year == "2026"

end NzGlobal.Y2026

namespace NzGlobal
open TaxKernel TaxKernel.Global

/-- New Zealand with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2024.model, Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2024, 2025, 2026]

end NzGlobal
