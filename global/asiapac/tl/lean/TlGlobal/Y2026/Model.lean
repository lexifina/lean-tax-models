import TaxKernel.Global2
import TlGlobal.Model

/-!
# TL: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 1200 corporate income tax and withholding | same: DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax;  |
| 2200 employer social contributions | same: OGE 2026 (Lei 8/2025) art. 3 n. 5 read: contribution rate 10 %, employer 6 %, employee 4 %, as OGE 2025 art. 3 n. 5; Lei |
-/

namespace TlGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((TlGlobal.model.families.filter fun f => ["1200 corporate income tax and withholding", "2200 employer social contributions"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Retenção na fonte sobre rendas (10 %)", "Imposto sobre serviços", "Imposto seletivo de consumo (bebidas alcoólicas)", "Imposto seletivo de consumo (bebidas açucaradas)", "Imposto seletivo de consumo (cerveja)", "Imposto seletivo de consumo (gasolina)", "Imposto seletivo de consumo (gasóleo)", "Imposto seletivo de consumo (vinho)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 corporate income tax and withholding" => .replace ((TlGlobal.model.families.filter (·.name == "1200 corporate income tax and withholding")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Retenção na fonte sobre rendas (10 %)", "Imposto sobre serviços", "Imposto seletivo de consumo (bebidas alcoólicas)", "Imposto seletivo de consumo (bebidas açucaradas)", "Imposto seletivo de consumo (cerveja)", "Imposto seletivo de consumo (gasolina)", "Imposto seletivo de consumo (gasóleo)", "Imposto seletivo de consumo (vinho)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendm ...; DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendm ..." } })
  | "2200 employer social contributions" => .replace ((TlGlobal.model.families.filter (·.name == "2200 employer social contributions")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Retenção na fonte sobre rendas (10 %)", "Imposto sobre serviços", "Imposto seletivo de consumo (bebidas alcoólicas)", "Imposto seletivo de consumo (bebidas açucaradas)", "Imposto seletivo de consumo (cerveja)", "Imposto seletivo de consumo (gasolina)", "Imposto seletivo de consumo (gasóleo)", "Imposto seletivo de consumo (vinho)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: OGE 2026 (Lei 8/2025) art. 3 n. 5 read: contribution rate 10 %, employer 6 %, employee 4 %, as OGE 2025 art. 3 n. 5; Lei 8/2026 leaves n. 5 unchanged; DL 37/2025 (sickness benefits) sets no rate." } })
  | "1100 capital income (final/schedular)" =>
    .same "List screen: Jornal da Republica (mj.gov.tl/jornal) lists of Leis do Parlamento Nacional 2025-26 (Lei 1/2025 to 9/2025, 1/2026 to 12/2026) and Decretos-Leis 2025-26 (DL 1/2025 to 42/2025 except 38/2025, which the list omits; DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), whose art. 3 was read, DL 13/2026 (fuel price cap and subsidies, no tax article) and fee decrees (DL 6/2025, 17/2026, 20/2026). (B; hand tie)"
  | "5126 imposto sobre serviços, 5121 imposto seletivo de consumo" =>
    .same "Imposto sobre serviços: List screen: Jornal da Republica (mj.gov.tl/jornal) lists of Leis do Parlamento Nacional 2025-26 (Lei 1/2025 to 9/2025, 1/2026 to 12/2026) and Decretos-Leis 2025-26 (DL 1/2025 to 42/2025 except 38/2025, which the list omits; DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), whose art. 3 was read, DL 13/2026 (fuel price cap and subsidies, no tax article) and fee decrees (DL 6/2025, 17/2026, 20/2026). Imposto seletivo de consumo: OGE 2026 (Lei 8/2025) art. 3 n. 4 a)-g) read: sugary drinks US$ 3/l, beer below 4.5 % US$ 2.70/l, other beer US$ 4.50/l, wine US$ 4.50/l, tobacco US$ 50/kg, cars 10/20/30 % above US$ 10,000/25,000/50,000, captive-bolt pistols 10 %: the same values as OGE 2025 (Lei 8/2024) art. 3 n. 4; Lei 8/2008 Anexo II (spirits US$ 8.90/l, petrol and diesel US$ 0.06/l) not amended (list screen). Lei 8/2026 (8.6.2026) adds art. 3 n. (B, 3 A,: hand tie)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), whose art. 3 was read, DL 13/2026 (fuel price cap and subsidies, no tax article) and fee decrees (DL 6/2025, 17/2026, 20/2026).",
    families := familyYear,
    absent := [{ oecd := .vat, why := "DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), wh ..." },
               { oecd := .payroll, why := "DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), wh ..." },
               { oecd := .propertyRecurrent, why := "DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), wh ..." },
               { oecd := .wealth, why := "DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), wh ..." },
               { oecd := .estate, why := "DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), wh ..." },
               { oecd := .transactions, why := "DL 1/2026 to 31/2026), titles screened: none amends Lei 8/2008 (Lei Tributaria, Taxes and Duties Act) or creates a tax; fiscal ones are the OGE 2026 (Lei 8/2025) and its amendment (Lei 8/2026), wh ..." }],
    notes := ["TL 2026: kernel 2.10.0 dated model; family statuses in TlGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (TlGlobal.Capital.unsupported args g ++ TlGlobal.Consumption.tobaccoUnsupported g ++ TlGlobal.Consumption.beerUnsupported g ++ TlGlobal.Consumption.petroleumUnsupported g ++ TlGlobal.Consumption.smokingArticlesUnsupported g ++ TlGlobal.Consumption.importSalesUnsupported g) }

def model : GlobalModel := TlGlobal.model.forYear plan

#guard (TlGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TlGlobal.Y2026

namespace TlGlobal
open TaxKernel TaxKernel.Global

/-- TL with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end TlGlobal
