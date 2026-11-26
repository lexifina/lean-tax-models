import GhGlobal.Model
import GhGlobal.Y2026.Stack
import GhGlobal.Y2026.Pit
import GhGlobal.Y2026.Consumption

/-!
# Ghana: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | changed: Act 1178 bands from 2026-09-01 (GRA PAYE page): 8/12 old + 4/12 new | `Y2026.Pit` |
| 5111 VAT | changed: VAT 15 % (Act 1151 s. 3) + NHIL 2.5 % + GETFund 2.5 % = 20 % (levies: GRA notice) | `Y2026.Consumption` |
| every other family | unknown (research unknown; stacked gains not re-read) |
-/

namespace GhGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GhGlobal.model.families.filter fun f => ["1100 Final withholding tax on dividends paid by resident companies (8 %)", "1100 Final withholding tax on rent paid to a resident individual for residential property (8 %)", "1200 Income tax (companies)", "5111 Value Added Tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Growth and Sustainability Levy (category C: 2,5 % of profit before tax)", "SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %)", "Stamp duty on conveyances or transfers on sale (rate of the value band on the whole consideration)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Value Added Tax" => .replace ((GhGlobal.Y2026.consumptionFamilies26).map fun f => { f with run := fun a g p => (f.run a g p).filter fun ch => !(["Growth and Sustainability Levy (category C: 2,5 % of profit before tax)", "SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %)", "Stamp duty on conveyances or transfers on sale (rate of the value band on the whole consideration)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t) })
  | "1100 Final withholding tax on dividends paid by resident companies (8 %)" => .replace ((GhGlobal.model.families.filter (·.name == "1100 Final withholding tax on dividends paid by resident companies (8 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Growth and Sustainability Levy (category C: 2,5 % of profit before tax)", "SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %)", "Stamp duty on conveyances or transfers on sale (rate of the value band on the whole consideration)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: GRA withholding-tax page (20.8.2026) and corporate-income-tax page (16.10.2026), archived copies: rates as for 2025; Act 1178 (from 1.9.2026) is reported to change only individual bands and the presumptive threshold" } })
  | "1100 Final withholding tax on rent paid to a resident individual for residential property (8 %)" => .replace ((GhGlobal.model.families.filter (·.name == "1100 Final withholding tax on rent paid to a resident individual for residential property (8 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Growth and Sustainability Levy (category C: 2,5 % of profit before tax)", "SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %)", "Stamp duty on conveyances or transfers on sale (rate of the value band on the whole consideration)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: GRA withholding-tax page (20.8.2026) and corporate-income-tax page (16.10.2026), archived copies: rates as for 2025; Act 1178 (from 1.9.2026) is reported to change only individual bands and the presumptive threshold" } })
  | "1200 Income tax (companies)" => .replace ((GhGlobal.model.families.filter (·.name == "1200 Income tax (companies)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Growth and Sustainability Levy (category C: 2,5 % of profit before tax)", "SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %)", "Stamp duty on conveyances or transfers on sale (rate of the value band on the whole consideration)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: GRA withholding-tax page (20.8.2026) and corporate-income-tax page (16.10.2026), archived copies: rates as for 2025; Act 1178 (from 1.9.2026) is reported to change only individual bands and the presumptive threshold" } })
  | "2200 SSNIT first-tier contribution, employer's part (13 % less the 5 % second tier = 8 %)" => .same "SSNIT employer page and FAQs as served 23.11.2026 (no page date): employer 13 % and worker 5.5 % of basic salary, 13.5 % remitted to SSNIT and 5 % to the second tier, so the employer first-tier part is 8 % as in 2025; Act 766 as in force in 2026 not read (B)"
  | "5123 customs import duties" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C288) read --year 2026 (cache customs/cache/idb/C288_2026, 73 requests) for the 22 HS6 of customs/packs/gh.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C288): 50 ..."
  | "1200 Growth and Sustainability Levy (category C: 2,5 % of profit before tax)" =>
    .same "PwC Ghana (Last reviewed 27.10.2026): GSL category C (all entities other than banks and mining/upstream) 2.5 % of profit before tax, applicable for the 2023 to 2028 years of assessment (GSL (Amendment) Act 2025, Act 1131, extended the end date from 2025 to 2028, so the levy continues in 2026 at ..."
  | "1100 income stacked on the 1.x income tax" =>
    .replace GhGlobal.Y2026.Stack.families
  | "4400 Stamp duty on conveyances or transfers on sale (rate of the value band on the whole consideration)" =>
    .same "the 2026 Budget Statement's complete list of revenue measures (paras 780-826: VAT reforms, reviews of the Income Tax, Customs and Excise Duty Acts, port leakages), the 2026 Mid-Year Fiscal Policy Review (Excise Duty Bill) and the 2025 Mid-Year Review (Energy Sector Levies Acts 1135, 1141) contai ..."
  | "6000 Communication Service Tax (Act 754) (G2)" => .replace [GhGlobal.G2Vat1.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Ghana 2026: kernel 2.10.0 dated model; family statuses in GhGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => GhGlobal.G2Vat1.notes26 g ++ GhGlobal.Y2026.consumptionNotes26 g ++ droppedNotes args g }

def model : GlobalModel := GhGlobal.model.forYear plan

#guard (GhGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GhGlobal.Y2026

namespace GhGlobal
open TaxKernel TaxKernel.Global

/-- Ghana with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end GhGlobal
