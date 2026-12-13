import PtGlobal.Model
import PtGlobal.Y2026.Corporate
import PtGlobal.Y2026.PitLine
import PtGlobal.Y2026.Property
import PtGlobal.Y2026.Consumption
import PtGlobal.Y2026.Req46AzoresReinvest
import PtGlobal.Y2026.Req65MadeiraSolidarity
import PtGlobal.FamilyIds

/-!
# Portugal: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/pt.json` (portugal-law HEAD). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/pt_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (B) | CIRS art. 68.º 2026 (DL 212/2026, OE 2026 limits); IAS, deductions, mínimo, abono at 2025 values |
| 5111 IVA | changed (Y2026/Consumption.lean, builder B8): excises 2026 (ISP two windows, cigarette minimum 154,52) | CIVA art. 18.º; CIEC arts. 76, 92, 103 |
| 1200 IRC | changed (Y2026/Corporate.lean): 19 % / 15 % PME | CIRC art. 87.º |
| mais-valias 28 %, retenção IRS | unchanged | CIRS 71.º, 72.º |
| others | unknown | |
-/

namespace PtGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PtGlobal.model0.families.filter fun f => ["5111 Imposto sobre o valor acrescentado"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Excise"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 Mais-valias mobiliárias (taxa especial)" =>
    .same "CIRS art. 72.º n.º 1 at HEAD (AT text 2026-11-04): taxa autónoma 28 %, al. c) wording Lei 24-D/2022."
  | "1200 Retenção na fonte de IRS (não residentes) (pass 9)" =>
    .same "CIRS art. 71.º(1)(a),(4)(a),(b),(17)(b): 28 % ordinary investment income, 25 % ordinary nonresident royalties, 35 % qualifying listed-state investment income. Portaria 292/2025/1 applies the revised list from 1 January 2026."
  | "1200 Imposto sobre o Rendimento das Pessoas Coletivas" => .replace PtGlobal.Y2026.Corporate.families
  | "5111 Imposto sobre o valor acrescentado" => .replace PtGlobal.Y2026.Consumption.families
  | "5200 Imposto único de circulação (categoria A)" => .same "Código do IUC art. 9.º: portugal-law blob 1442ca22 identical at b6c1257edadb (1.1.2025), 502e43d2c874 (Lei 73-A/2025, OE 2026, from 1.1.2026: ISV arts. 8, 52 only) and ce55842bcd23 (DL 161/2026, from 5.8.2026: IUC arts. 4, 5, 7, 16, 17, 20, 24, 25, not art. 9)"
  | "1200 Retenção na fonte de IRC (não residentes) (pass 8)" =>
    .same "CIRC arts. 87.º(4), 94.º(3)–(5), 97.º(1)(a),(c),(j): final 25/35 %; listed-state capital income includes CIRS art. 5.º(2)(m) IP licences and know-how paid to a non-original holder. Ordinary PE-attributed dividends and interest are withheld on account, subject to dispensations. Portaria 292/2025/1 arts. 1.º–2.º remove Hong Kong, Liechtenstein and Uruguay from 1.1.2026."
  | "5200 Imposto único de circulação (categoria B) (pass 11)" =>
    .same "CIUC art. 10.º untouched in 2025-26: Lei 73-A/2025 amends only CISV arts. 8, 52; DL 161/2026 (from 5.8.2026) amends CIUC arts. 4, 5, 7, 16, 17, 20, 24, 25 (payment), not the rates (portugal-law, errata reviewer L pt 9, A)"
  | "4100 Adicional ao IMI (AIMI)" =>
    .same "CIMI arts. 135.º-B to 135.º-F untouched in 2025-26 (only DL 49/2025, art. 37; OE 2026 and DL 97/2026 amend the CIMT) (portugal-law, errata reviewer L pt 12, A)"
  | "2200/3000 employer contributions" =>
    .same "Código Contributivo art. 53.º for payroll; arts. 140.º, 150.º, 151.º, 155.º, 167.º and 168.º(7) for contracting entities. The 2026 assessment uses the previous service year's IAS (Portaria 6-B/2025/1 art. 2.º)."
  | "4400 Imposto municipal sobre as transmissões onerosas de imóveis (IMT)" => .replace PtGlobal.Y2026.Property.families
  | "4300 Imposto do Selo sobre transmissões gratuitas (verba 1.2) (reviewer F1)" => .same "TGIS verba 1.2 10 %, spouse, descendants and ascendants exempt, unchanged in 2026 (PwC Portugal individual other taxes 3.10.2026; reviewer R15, B) (reviewer F1)"
  | "4100 Imposto municipal sobre imóveis (prédios urbanos, Lisboa)" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "CIRS art. 68.º n.º 1 as written by DL 212/2026 (rates 12,2-48 %, from 1.1.2026) on the OE 2026 limits (research pt.json pit, A); 1.x copy PtGlobal/Y2026/Pit (y2026); IAS 537,13, dedução específica 4 587,09 and mínimo de existência 12 880 (RESEARCH_ERRATA pt, A; build/b2/pt_patch26_ias.py); dependants, IRS Jovem, TSU unchanged (A); abono de família 2026 at 2025 values (builder query), so B",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"There are no net wealth/worth taxes in Portugal\" (PwC 3.10.2026). (builder B13)" }],
    notes := ["Portugal 2026: kernel 2.10.0 dated model; family statuses in PtGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => PtGlobal.F1Gifts14.notes26 g ++ PtGlobal.Capital.unsupported args g ++ PtGlobal.Corporate.unsupported args g ++ PtGlobal.Y2026.Consumption.unsupported args g ++ PtGlobal.Social.unsupported args g ++ PtGlobal.Y2026.Property.unsupported args g ++ ((PtGlobal.Other.unsupported args g).filter (·.startsWith "5200")) }

def model : GlobalModel := ((PtGlobal.Cover.wrapModel 2026 (PtGlobal.model0.forYear plan)).withFamily PtGlobal.Y2026.Req46AzoresReinvest.family).withFamily PtGlobal.Y2026.Req65MadeiraSolidarity.family

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (PtGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard PtGlobal.model0.families.all fun f => (f.name == "5200 Imposto único de circulação (categoria A)") == (f.id == some PtGlobal.FamilyIds.fam5200ImpostoUnicoDeCirculacaoCategoria)
#guard model.families.all fun f => (f.name == "5200 Imposto único de circulação (categoria A)") == (f.id == some PtGlobal.FamilyIds.fam5200ImpostoUnicoDeCirculacaoCategoria)
#guard PtGlobal.model0.families.all fun f => (f.name == "5200 Imposto único de circulação (categoria B) (pass 11)") == (f.id == some PtGlobal.FamilyIds.fam5200ImpostoUnicoDeCirculacaoCategoria2)
#guard model.families.all fun f => (f.name == "5200 Imposto único de circulação (categoria B) (pass 11)") == (f.id == some PtGlobal.FamilyIds.fam5200ImpostoUnicoDeCirculacaoCategoria2)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard PtGlobal.model0.families.all fun f => (f.name == "4300 Imposto do Selo sobre transmissões gratuitas (verba 1.2) (reviewer F1)") == (f.id == some PtGlobal.FamilyIds.fam4300ImpostoDoSeloSobreTransmissoesGra)
#guard model.families.all fun f => (f.name == "4300 Imposto do Selo sobre transmissões gratuitas (verba 1.2) (reviewer F1)") == (f.id == some PtGlobal.FamilyIds.fam4300ImpostoDoSeloSobreTransmissoesGra)
#guard PtGlobal.model0.families.all fun f => (f.name == "5111 Imposto sobre o valor acrescentado") == (f.id == some PtGlobal.FamilyIds.fam5111ImpostoSobreOValorAcrescentado)
#guard model.families.all fun f => (f.name == "5111 Imposto sobre o valor acrescentado") == (f.id == some PtGlobal.FamilyIds.fam5111ImpostoSobreOValorAcrescentado)
end PtGlobal.Y2026

namespace PtGlobal
open TaxKernel TaxKernel.Global

/-- Portugal with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end PtGlobal
