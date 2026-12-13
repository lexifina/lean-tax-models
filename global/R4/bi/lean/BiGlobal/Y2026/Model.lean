import BiGlobal.Model
import BiGlobal.Y2026.Vat

/-!
# BI: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/bi.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/bi_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C108) read with research_m/idb5.py --year 2026 (cache customs/ |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.
-/

namespace BiGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((BiGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Impôt sur les plus-values", "Impôt sur les revenus du capital (dividendes)", "Impôt sur les revenus du capital (intérêts)", "Retenue à la source (art. 122)", "Impôt sur les revenus des sociétés", "INSS occupational risks, employer contribution (3 % up to 80 000 BIF a month)", "INSS pensions, employer contribution (6 % up to 450 000 BIF a month)", "Taxe sur la valeur ajoutée", "Taxe de consommation (alcool et autres boissons, 22 08)", "Taxe de consommation (autres vins)", "Taxe de consommation (bière)", "Taxe de consommation (carburant)", "Taxe de consommation (cigarettes)", "Taxe de consommation (limonades, sodas, jus)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C108) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C108_2026, 74 requests) for the 22 HS6 of customs/packs/bi.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C108): 51 ... (Reviewer R6; builder B7, B)"
  | "5121 Taxe de consommation" =>
    .same "both finance laws in force in 2026 read (OCR of the official scans on finances.gov.bi; tax titles screened article by article): the LF 2025/2026 modifiee (December 2025, January-June 2026) and the LF 2026/2027 (from 1.7.2026); finances.gov.bi lists no other finance law after June 2025. (Reviewer R17; builder B15, B)"
  | "1200 Impôt sur les revenus des sociétés" =>
    .same "both finance laws in force in 2026 read (OCR of the official scans on finances.gov.bi; tax titles screened article by article): the LF 2025/2026 modifiee (December 2025, Januar ...; Art. 122 as restated by the LF 2025/2026 modifiee and the LF 2026/2027 art. 156: 15 % retenue on payments for services of non-residents without a PE and on fees for study, head ... (Reviewer R17; builder B15, B)"
  | "1100 Impôt sur les revenus du capital (dividendes)" =>
    .same "Art. 122 1 as restated (LF 2026/2027 art. 156): 15 % on dividends paid by resident companies, unchanged.; both finance laws in force in 2026 read (OCR of the official scans on finances.gov.bi; tax titles screened article by article): the LF 2025/2026 modifiee (December 2025, Januar ... (Reviewer R17; builder B15, B)"
  | "1100 Impôt sur les revenus du capital (intérêts)" =>
    .same "Art. 122 1 as restated (LF 2026/2027 art. 156): 15 % on dividends paid by resident companies, unchanged.; both finance laws in force in 2026 read (OCR of the official scans on finances.gov.bi; tax titles screened article by article): the LF 2025/2026 modifiee (December 2025, Januar ... (Reviewer R17; builder B15, B)"
  | "1100 Impôt sur les plus-values" =>
    .same "both finance laws in force in 2026 read (OCR of the official scans on finances.gov.bi; tax titles screened article by article): the LF 2025/2026 modifiee (December 2025, January-June 2026) and the LF 2026/2027 (from 1.7.2026); finances.gov.bi lists no other finance law after June 2025. (Reviewer R17; builder B15, B)"
  | "5111 Taxe sur la valeur ajoutée" =>
    .replace [BiGlobal.Y2026.vat26]
  | "2200 INSS pensions, employer contribution (6 % up to 450 000 BIF a month)" => .same "Unchanged ordinary civilian rates and ceilings confirmed by INSS, Calcul des Cotisations, modified 2026-04-13; Loi n° 1/011 du 29 novembre 2002, arts. 7-9; https://inss.gov.bi/calcul-des-cotisations/; held owners/BI/sources/inss_calcul_metadata.json, sha256 629c98cd99dab6b10fba8ff72f8654fa95699938b78c4d37e462a69c30824e1c. Pension employer 6%, ceiling 450000 BIF/month; occupational risks 3%, ceiling 80000 BIF/month. Special categories and monthly variation not modelled."
  | "2200 INSS occupational risks, employer contribution (3 % up to 80 000 BIF a month)" => .same "Unchanged ordinary civilian rates and ceilings confirmed by INSS, Calcul des Cotisations, modified 2026-04-13; Loi n° 1/011 du 29 novembre 2002, arts. 7-9; https://inss.gov.bi/calcul-des-cotisations/; held owners/BI/sources/inss_calcul_metadata.json, sha256 629c98cd99dab6b10fba8ff72f8654fa95699938b78c4d37e462a69c30824e1c. Pension employer 6%, ceiling 450000 BIF/month; occupational risks 3%, ceiling 80000 BIF/month. Special categories and monthly variation not modelled."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "Neither law derogates from arts. 21 (scale 0 % to 1.8 M, 20 % to 3.6 M, 30 % above) or 33 (deductions: employee contributions, transport 15 %, housing 60 %) of Loi n 1/14 du 24.12.2020; both restate art. 30 as the LF 2025/2026 art. 138 did (LF 2026/2027 art. 155; pensions as in 2025, FINDINGS F2). (research A; builder B15)",
    families := familyYear,
    absent := [],
    notes := ["BI 2026: kernel 2.10.0 dated model; family statuses in BiGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (BiGlobal.Y2026.vatNotes26 g) }

/-- Impôt foncier on built property (2 Dec 2026). Loi n°1/10 du 30 juin 2026 portant fixation du Budget général de
l'Etat pour l'exercice 2026/2027 (finances.gov.bi, read 2 Dec 2026) art. 94: «par dérogation aux dispositions de
l'article 33 de la loi n°1/09 du 15 mai 2025 relative à la fiscalité communale, la collecte de l'impôt foncier est
rapatriée au sein de la fiscalité de l'Etat gérée par l'Office Burundais des Recettes» (60 % to the commune, 40 % to
the Treasury); ordonnance ministérielle conjointe n°530/540/196 du 24/07/2026 art. 2: the rules of the communal tax
law in force apply. The tariff articles of the law of 15 May 2025 were not found on an official host. Under the law
it revised (loi n°1/02 du 03 mars 2016, presidence.gov.bi) the tax is «un impôt réel annuel sur les propriétés
foncières bâties» (art. 34), due by the holder of the right (art. 35), on «la superficie extérieure cumulée de tous
les niveaux de la construction» (art. 41), at an amount per square metre fixed by the communal council inside the
law's bands (arts. 52 to 54). The amount per square metre is therefore an input without a default:
`localRates.propertyTax` (francs per square metre; on the line, in the household or on the asset), applied to the
asset's `areaM2`. Without either nothing is booked and the line is listed. Not applied: the two-year exemption of
new buildings and the tax on dependent land. -/
def impotFoncier : LocalTax :=
  { key := "propertyTax", name := "Impôt foncier (superficie bâtie)", base := .area [.home, .realEstate],
    unit := .perUnit,
    statute := "Loi n°1/10 du 30 juin 2026 art. 94; loi relative à la fiscalité communale (impôt foncier: francs per built square metre fixed by the commune)" }

def impotFoncier26 : Family := impotFoncier.family

def model : GlobalModel :=
  { BiGlobal.model.forYear plan with
    families := (BiGlobal.model.forYear plan).families ++ [impotFoncier26],
    unsupported := fun args g => (BiGlobal.model.forYear plan).unsupported args g ++ impotFoncier.unknown g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BiGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D12: on the base and year models, picking a family by its typed id (`isFamily`) selects exactly the families its name did)
#guard BiGlobal.model.families.all fun f => (f.name == BiGlobal.excise.name) == f.isFamily BiGlobal.excise
#guard model.families.all fun f => (f.name == BiGlobal.excise.name) == f.isFamily BiGlobal.excise
end BiGlobal.Y2026

namespace BiGlobal
open TaxKernel TaxKernel.Global

/-- BI with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BiGlobal
