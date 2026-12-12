import AoGlobal.Model
import AoGlobal.Y2026.Pit
import TaxKernel.Global2
import AoGlobal.Y2026.Families
import AoGlobal.Y2026.Customs

/-!
# Angola: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/ao.json` (reviewer R4 row ao 5, 6, 7, 1) by builder B4. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/ao_cfg.json`.

| 2025 family | 2026 |
|---|---|
| INSS employer 8 % | same (A): DP 227/18 art. 12 (reviewer R4 ao 1) |
| IAC dividends, deposit interest, share gains 10 % | same (B as 2025): CIAC art. 27 n. 2 untouched by Lei 14/25 (reviewer R4 ao 5, 6, 7) |
| PIT, IVA, IEC, Imposto Industrial, Selo, Predial, customs | unknown (grade C): 2026 not built (OGE 2026 leads for entries 8, 12) |
-/

namespace AoGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((AoGlobal.model.families.filter fun f => ["2200 INSS employer contribution (8 %)", "1100 Imposto sobre a Aplicação de Capitais on dividends (10 %)", "1100 Imposto sobre a Aplicação de Capitais on bank deposit interest (10 %)", "1100 Imposto sobre a Aplicação de Capitais on gains from shares (10 %)"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Retenções sobre pagamentos a não residentes (Imposto Industrial e IAC)", "Imposto Predial on holding a non-let urban building (0,1 % to Kz 5 m; Kz 5 000 to 6 m; 0,5 % of the excess over 5 m)", "Imposto Predial on let buildings (25 % of rent less 40 %)", "Imposto Predial on the transfer of immovable property (2 %)", "Imposto do Selo on the acquisition of immovable property (Tabela verba 1: 0,3 % of the value, on the acquirer)", "Imposto sobre o Valor Acrescentado", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
/-- AO 10 (Imposto Industrial, CIT) is not read for 2026 (secondary only): its charges, dropped from the 1200 family, are
listed grade C (builder B6). -/
def droppedCit (args : List String) (g : CanonGlobal) : List String :=
  (((AoGlobal.model.families.filter (·.name == "1200 Imposto Industrial")).flatMap fun f => f.run args g []).filter
    fun ch => ch.tax.startsWith "Imposto Industrial").map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "2200 INSS employer contribution (8 %)" => .replace ((AoGlobal.model.families.filter (·.name == "2200 INSS employer contribution (8 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Retenções sobre pagamentos a não residentes (Imposto Industrial e IAC)", "Imposto Predial on holding a non-let urban building (0,1 % to Kz 5 m; Kz 5 000 to 6 m; 0,5 % of the excess over 5 m)", "Imposto Predial on let buildings (25 % of rent less 40 %)", "Imposto Predial on the transfer of immovable property (2 %)", "Imposto do Selo on the acquisition of immovable property (Tabela verba 1: 0,3 % of the value, on the acquirer)", "Imposto sobre o Valor Acrescentado", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: DP 227/18 art. 12 employer 8 %: every Decreto Presidencial of 2025-26 (to 20.8.2026) and every 2025-26 law and DLP on lex.ao screened; the social-protection decrees 15/25, 151/25, 253/25, 11/26, 95/26 read: none changes the rates (DP 151/25 restates 8 %; its 2025 waiver for damaged firms is not held, as in 2025); acts after 20.8.2026 not on lex.ao (reviewer R4 ao 1, A; builder B4)" } })
  | "1100 Imposto sobre a Aplicação de Capitais on dividends (10 %)" => .replace ((AoGlobal.model.families.filter (·.name == "1100 Imposto sobre a Aplicação de Capitais on dividends (10 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Retenções sobre pagamentos a não residentes (Imposto Industrial e IAC)", "Imposto Predial on holding a non-let urban building (0,1 % to Kz 5 m; Kz 5 000 to 6 m; 0,5 % of the excess over 5 m)", "Imposto Predial on let buildings (25 % of rent less 40 %)", "Imposto Predial on the transfer of immovable property (2 %)", "Imposto do Selo on the acquisition of immovable property (Tabela verba 1: 0,3 % of the value, on the acquirer)", "Imposto sobre o Valor Acrescentado", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: CIAC art. 27 n. 2 (10 %) untouched in 2026: Lei 14/25 (OGE 2026, in force 1.1.2026) art. 41 n. 3 revokes only the art. 27 n. 3 reduced rates (5 % on listed debt securities and listed-share dividends of 2014-2019), which the model does not apply; all 2025-26 laws and DLPs on lex.ao screened to 19.8.2026 (reviewer R4 ao 5, A; 2025 grade B kept; builder B4)" } })
  | "1100 Imposto sobre a Aplicação de Capitais on bank deposit interest (10 %)" => .replace ((AoGlobal.model.families.filter (·.name == "1100 Imposto sobre a Aplicação de Capitais on bank deposit interest (10 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Retenções sobre pagamentos a não residentes (Imposto Industrial e IAC)", "Imposto Predial on holding a non-let urban building (0,1 % to Kz 5 m; Kz 5 000 to 6 m; 0,5 % of the excess over 5 m)", "Imposto Predial on let buildings (25 % of rent less 40 %)", "Imposto Predial on the transfer of immovable property (2 %)", "Imposto do Selo on the acquisition of immovable property (Tabela verba 1: 0,3 % of the value, on the acquirer)", "Imposto sobre o Valor Acrescentado", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: CIAC art. 27 n. 2 (10 %) untouched in 2026: Lei 14/25 (OGE 2026, in force 1.1.2026) art. 41 n. 3 revokes only the art. 27 n. 3 reduced rates (5 % on listed debt securities and listed-share dividends of 2014-2019), which the model does not apply; all 2025-26 laws and DLPs on lex.ao screened to 19.8.2026 (reviewer R4 ao 6, A; 2025 grade B kept; builder B4)" } })
  | "1100 Imposto sobre a Aplicação de Capitais on gains from shares (10 %)" => .replace ((AoGlobal.model.families.filter (·.name == "1100 Imposto sobre a Aplicação de Capitais on gains from shares (10 %)")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Retenções sobre pagamentos a não residentes (Imposto Industrial e IAC)", "Imposto Predial on holding a non-let urban building (0,1 % to Kz 5 m; Kz 5 000 to 6 m; 0,5 % of the excess over 5 m)", "Imposto Predial on let buildings (25 % of rent less 40 %)", "Imposto Predial on the transfer of immovable property (2 %)", "Imposto do Selo on the acquisition of immovable property (Tabela verba 1: 0,3 % of the value, on the acquirer)", "Imposto sobre o Valor Acrescentado", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: CIAC art. 27 n. 2 (10 %) untouched in 2026: Lei 14/25 (OGE 2026, in force 1.1.2026) art. 41 n. 3 revokes only the art. 27 n. 3 reduced rates (5 % on listed debt securities and listed-share dividends of 2014-2019), which the model does not apply; all 2025-26 laws and DLPs on lex.ao screened to 19.8.2026 (reviewer R4 ao 7, A; 2025 grade B kept; builder B4)" } })
  | "4400 Imposto do Selo on the acquisition of immovable property (Tabela verba 1: 0,3 % of the value, on the acquirer)" =>
    .same "art. 35.º adds an IVA and Selo exemption for BNA-authorised mobile instant-payment transactions; verba 1 is not touched. (Reviewer R5; bulk builder, B)"
  | "4100 Imposto Predial on let buildings (25 % of rent less 40 %)" =>
    .same "OGE 2026 (Lei 14/25, in force 1.1.2026, art. 43.º) read against OGE 2025 (Lei 18/24, read in this pass): the only Imposto Predial articles are art. 27.º (transfers of housing) and art. 33.º n.º 5 (amnesty of 2020-2023 holding tax for property registered in 2026); rent rates untouched. (Reviewer R5; bulk builder, A)"
  | "4100 Imposto Predial on holding a non-let urban building (0,1 % to Kz 5 m; Kz 5 000 to 6 m; 0,5 % of the excess over 5 m)" =>
    .same "OGE 2026 (Lei 14/25, in force 1.1.2026, art. 43.º) read against OGE 2025 (Lei 18/24, read in this pass): art. 33.º n.º 5 forgives 2020-2023 holding tax for property registered and declared in 2026 (no rate change); art. 27.º concerns transfers only. (Reviewer R5; bulk builder, A)"
  | "5121 Imposto Especial de Consumo" => .replace [AoGlobal.Y2026.excise26]
  | "4400 Imposto Predial on the transfer of immovable property (2 %)" => .replace [AoGlobal.Y2026.ipTransmissao26]
  | "5111 Imposto sobre o Valor Acrescentado" => .same "Código do IVA (Lei 7/19 as republished by Lei 14/23) art. 19.º n.º 1: 14 / 7 / 5 / 1 % untouched in 2026; Lei 14/25 (OGE 2026) art. 23.º repeats the OGE 2025 5 % on industrial equipment (not modelled), art. 35.º newly exempts mobile instant-payment transactions (not an input, listed); every 2025-26 law and DLP on lex.ao screened to 19.8.2026 (reviewer R5 ao 8, A; builder B5)"
  | "1200 Imposto Industrial" => .replace ((AoGlobal.model.families.filter (·.name == "1200 Imposto Industrial")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !([].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "Imposto Industrial" then "; 2026: reviewer C3 brief pass: PwC corporate significant developments (last reviewed 24 June 2026) lists no change to the corporate income tax rate for 2025-26; Imposto Industrial 25 % as in the 2025 model assumed. SECONDARY (B). CII art. 64.º itself: OGE 2026 (Lei 14/25) read against OGE 2025 (Lei 18/24), no change, and no other 2025-26 act touches the code (lex.ao screen to 19.8.2026; reviewer R5 ao 11, cited on the same family). (research B; builder B16: charges no longer dropped)" else "; 2026: OGE 2026 (Lei 14/25, in force 1.1.2026) read against OGE 2025 (Lei 18/24): no change to CII art. 64.º or CIAC art. 27.º n.ºs 1-2 (art. 41.º n.º 3 revokes only the 5 % reduced IAC rate, not charged here); lex.ao screen of every 2025-26 law and Decreto Legislativo Presidencial to 19.8.2026: no other act touches the codes (reviewer R5 ao 11, A; builder B6)") } })
  | "5123 customs import duties" => .replace [AoGlobal.Y2026.customs26]
  | _ => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun _ c => (AoGlobal.Y2026.Pit.out c).toJson) "Lei 14/25 (OGE 2026) art. 21(3), Annex I, Diario da Republica I Serie 244 of 30 December 2025 p.23180, art.43: employment table from 1 January 2026; gazette image read by y26b. INSS and Group B rules carried forward, 2026 unverified.",
    families := familyYear,
    absent := [],
    notes := ["Angola 2026: kernel 2.10.0 dated model; family statuses in AoGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ AoGlobal.Y2026.notes26 g ++ AoGlobal.Y2026.customsUnsupported26 g }

def model : GlobalModel := AoGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (AoGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end AoGlobal.Y2026

namespace AoGlobal
open TaxKernel TaxKernel.Global

/-- Angola with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end AoGlobal
