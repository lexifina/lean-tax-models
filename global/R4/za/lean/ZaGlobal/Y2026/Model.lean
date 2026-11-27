import ZaGlobal.Model
import ZaGlobal.Y2026.Capital
import ZaGlobal.Y2026.Pit
import ZaGlobal.Y2026.Consumption

/-!
# South Africa: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete) |
| 1200 Corporate income tax, 4400 transfer duty | unchanged |
| all other families | unknown (incomplete) |
| PIT (1.x) | 2027 assessment period, enacted rates and rebates (Act 3 of 2026 s. 2, Act 19 of 2023 s. 3) | `Y2026.Pit` |
| 5111 VAT | unchanged (15 %; thresholds not modelled) |
| 4400 STT, 2200 UIF, 3000 SDL, 4300 estate duty, 1100 dividends tax | unchanged (SARS pages) |
| 4300 donations tax | unchanged: s. 56 (2) (b); the proposed amendment is not applied | `Transfers`, `donationsSourceNotes26` |
| 1100 stacked CGT | changed: exclusions R50 000 / R3 000 000 from YoA 2027, on the 2026 PIT (withStack) | `Y2026.Capital` |
| 5121 Part 2A specific excise | changed: beer, wine, whisky, cigarette amounts from 25.2.2026 | `Y2026.Consumption` |
-/

namespace ZaGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Corporate income tax" =>
    .same "SARS companies page: 27 % for years of assessment ending 1 April 2026 to 31 March 2027, as for 2025-26 (official secondary)"
  | "4400 Transfer duty on the acquisition of property (marginal bands from 1 April 2025)" =>
    .same "SARS transfer duty page: '2027 (With effect from 1 April 2026) – No changes from last year': the bands from 1 April 2025 continue (official secondary)"
  | "5111 Value Added Tax" =>
    .same "SARS VAT page (Nov 2026): standard rate 15 % unchanged; Budget 2026 raised only the registration thresholds (compulsory R2.3 m, voluntary R120 000 from 1 April 2026), which the model does not apply (threshold 0, as in 2025)"
  | "4400 Securities transfer tax (0,25 % on the purchase of shares)" =>
    .same "SARS 'Other taxes' (26/02/2026): '25 February 2026 - No changes from last year' (official secondary, Act not read: B): STT 0.25 %"
  | "2200 Unemployment Insurance Fund, employer contribution (1 % up to R17 712 a month)" =>
    .same "SARS 'Other taxes' (26/02/2026): '25 February 2026 - No changes from last year' (official secondary, Act not read: B): UIF employer 1 % (ceiling not stated on the page: kept)"
  | "3000 Skills Development Levy (1 % of remuneration)" =>
    .same "SARS 'Other taxes' (26/02/2026): '25 February 2026 - No changes from last year' (official secondary, Act not read: B): SDL 1 %, employers under R500 000 exempt"
  | "4300 Estate duty (20 % of the dutiable value to R30 million, 25 % above; R3,5 million abatement; spouse and PBO deductions), on the estate" =>
    .same "SARS 'Other taxes' (26/02/2026): '25 February 2026 - No changes from last year' (official secondary, Act not read: B): estate duty 20 % / 25 % above R30 million, abatement as before"
  | "1100 Dividends tax on dividends received by individuals (20 %, withheld, final)" =>
    .same "SARS 'Interest and dividends' (19/08/2026): dividends tax 20 % '25 February 2026 - No changes' (official secondary: B)"
  | "4300 Donations tax (20 % of donations to R30 million aggregated since 1 March 2018, 25 % above; first R100 000 a year exempt; spouses and PBOs exempt), on the donor" =>
    .same "Income Tax Act s. 56 (2) (b): no enacted change verified; Bill B34-2026 clause 9 remained at Introduction on 2026-11-27"
  | "1100 income stacked on the 1.x income tax" => .replace ZaGlobal.Y2026.stacked26
  | "5121 Health Promotion Levy on sugary beverages (2,1 c per gram of sugar above 4 g per 100 ml)" =>
    .same "SARS HPL page (updated 19.8.2026): 2,1 c per gram of sugar above 4 g per 100 ml, first 4 g free, as in 2025; Customs and Excise Act Sch. 1 Part 7A not re-read (B)"
  | "5121 Specific excise duties (Schedule 1 Part 2A)" => .replace [ZaGlobal.Y2026.excise26]
  | "5123 customs import duties" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C710) read --year 2026 (cache customs/cache/idb/C710_2026, 112 requests) for the 22 HS6 of customs/packs/za.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C710): 89 ..."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [{ oecd := .wealth, why := "PwC South Africa individual other taxes (Last reviewed 29.5.2026): South Africa does not levy any net wealth/worth taxes (not levied in 2026 as in 2025)." }],
    notes := ["South Africa 2026: kernel 2.10.0 dated model; family statuses in ZaGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => donationsSourceNotes26 g }

def model : GlobalModel := ZaGlobal.model.forYear plan

#guard (ZaGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end ZaGlobal.Y2026

namespace ZaGlobal
open TaxKernel TaxKernel.Global

/-- South Africa with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end ZaGlobal
