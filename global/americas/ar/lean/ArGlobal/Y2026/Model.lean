import ArGlobal.Model
import ArGlobal.Y2026.Capital
import ArGlobal.Y2026.Transfers
import ArGlobal.Y2026.Corporate
import ArGlobal.Y2026.Consumption
import ArGlobal.Y2026.PitLine
import ArGlobal.Y2026.Caba

/-!
# Argentina: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ar.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ar_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | art.30 amounts and art.94 annual2026 table read; contribution/eligibility limitations recorded | |
| CIT | changed (Y2026/Corporate.lean): escala 2026; withholding dropped C | ARCA |
| contribuciones patronales, internos | unchanged | Infoleg |
| bienes personales | unknown: 2026 scale base amounts not final | |
| others | unknown | |
-/

namespace ArGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 contribuciones patronales (SIPA, INSSJP, FNE, asignaciones familiares)" =>
    .same "Ley 27.541 art. 19 (Infoleg consolidated, Nov 2026): no amending note on the rates since 2024 (B)"
  | "5121 impuestos internos (Ley 24.674)" =>
    .same "Ley 24.674 (Infoleg consolidated, Nov 2026): no 2025-26 amending note on the tobacco and alcohol rates (A); the Titulo II insurance and mobile-telephony items repealed from 1.4.2026 (Ley 27.802) are not charged by the model"
  | "1200 Impuesto a las ganancias (sociedades)" => .replace ArGlobal.Y2026.Corporate.families
  | "5120 impuesto interno sobre seguros" => .replace [ArGlobal.Y2026.Consumption.segF26]
  | "2200 obra social (employer)" =>
    .same "art. 166 repeals from the same date Ley 11.672 art. 74 first paragraph (= Ley 25.565 art. 80, which restored the 6 % employer rate). (Reviewer R1; builder B1, A)"
  | "4100 tasa retributiva ABL (CABA)" =>
    .same "Ley 6927 Anexo art. 42 (was art. 44): TRS = VFH x ab x [1 + (CG x pCG)] x USC, ab 0,80 %, pCG 0,5; art. 43 USC = 1: same as 2025. Not amended by Leyes 6942/6948 (BOCBA record of Ley 6927). (Reviewer R1; builder B1, A)"
  | "5112 impuesto sobre los ingresos brutos (CABA)" => .replace [ArGlobal.Y2026.Caba.iibbF26]
  | "1100 impuesto cedular: inmuebles y acciones que no cotizan (LIG arts. 98 c), 99)" => .replace [ArGlobal.Y2026.Caba.cedF26]
  | "Impuesto al Valor Agregado" => .same "Ley de IVA (t.o. 1997) art. 28 (21 %, 10,5 %, 27 %): Ley 27.802 art. 189 adds only art. 28 m) (electricity for agro-industrial irrigation 10,5 % from 1.4.2026), not an input of the model (reviewer R1, ar 2, A; builder B1)"
  | "4400 impuesto sobre los créditos y débitos en cuentas bancarias (Ley 25.413)" => .same "Decreto 380/2001 art. 7 (6 per mil on credits and debits) and art. 10 u) as amended to Decreto 475/2026, Ley 25.413 art. 1 per Ley 27.541 (ARCA Biblioteca Electronica, read 2026-11-23): unchanged; Decretos 408/2026 and 475/2026 amend only other art. 10 exemptions (kernel maintainer K1)"
  | "4400 Impuesto de Sellos (CABA) on real-estate transfers" => .same "Ley 6.927 (Ley Tarifaria 2026) Anexo art. 34 (Boletín Oficial CABA): 3,50 %, 2,70 % when the higher value is at most $226.100.000, from 1.1.2026: dated inside the family (reviewer R1) (kernel maintainer K2b)"
  | "1100 capital income and gains stacked on the 1.x model" =>
    .replace ArGlobal.Y2026.Capital.families
  | "4100 impuesto inmobiliario (CABA)" =>
    .replace ArGlobal.Y2026.Transfers.families
  | "5121 Impuesto a los combustibles líquidos y al dióxido de carbono (reviewer F2)" => .replace [ArGlobal.F2Excise4.family26]
  | "4200 impuesto sobre los bienes personales" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "5200 patentes sobre vehículos (CABA)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | "4300 Transmisión Gratuita de Bienes (Buenos Aires)" => .replace [] -- 2026 tariff not read; verified 2025 family remains in the base year only.
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Ley 20.628 art. 30: ARCA período anual 2026 amounts (MNI 6.019.671,36; cónyuge 5.669.323,06; hijo 2.859.060,31; especial c) 2 28.894.422,56; RESEARCH_ERRATA ar reviewer E, A); art.94 annual2026 scale and fixed sums directly read in ARCA annual2026 table; 2026-only copy ArGlobal/Y2026/Pit (build/b2/ar_patch26.py), 6 guards; SIPA 2026 maxima not read (C)",
    families := familyYear,
    absent := [] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, ARG, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The registry-named local betterment levy (contribucion de mejoras) yields no recorded revenue. Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["Argentina 2026: kernel 2.10.0 dated model; family statuses in ArGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ArGlobal.F2Excise4.notes26 g ++ ArGlobal.RealProperty.notes g ++ ArGlobal.Flows.notes g ++ ArGlobal.Consumption.unsupported args g ++ ArGlobal.Y2026.Corporate.unsupported args g ++ ArGlobal.Capital.unsupported args g ++ ArGlobal.Social.unsupported args g ++ ArGlobal.Property.unsupported args g ++ ArGlobal.Transfers.unsupported args g ++ ArGlobal.Y2026.Caba.notes26 g ++ (ArGlobal.Y2026.Capital.notes26 g) }

def model : GlobalModel := ArGlobal.Cover.wrapModel ArGlobal.Y2026.Capital.pitOf26 (ArGlobal.model0.forYear plan)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ArGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end ArGlobal.Y2026

namespace ArGlobal
open TaxKernel TaxKernel.Global

/-- Argentina with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end ArGlobal
