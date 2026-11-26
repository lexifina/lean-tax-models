import BoGlobal.Model
import BoGlobal.Y2026.PitLine
import BoGlobal.Y2026.Capital
import TaxKernel.Global2

/-!
# Bolivia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x copy), stacked capital income | changed: SMN Bs 3 300, credit 1 SMN (Y2026/PitLine.lean, Y2026/Capital.lean; bo pit, 0) | |
| others | unknown unless listed in `familyYear` | |
-/

namespace BoGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 excises" =>
    .same "SIN Ley 843 texto ordenado actualizado al 31/10/2026 (impuestos.gob.bo, 2026/11 upload): Anexo art. 79 Tabla 1 (demás tabacos 50 %) as in 2025; Ley 1733 (27.5.2026: IVA on the net price) not in force: it applies from the month after its regulatory D.S., none traced at 22.11.2026"
  | "1200 Impuesto sobre las Utilidades de las Empresas (IUE)" =>
    .same "SIN Ley 843 texto ordenado actualizado al 31/10/2026 (impuestos.gob.bo, 2026/11 upload): arts. 50 (IUE 25 %) and 51 (12,5 % on payments abroad) as in 2025"
  | "1100 capital income and gains stacked on the 1.x model" => .replace [BoGlobal.Y2026.Capital.capF26]
  | "2200 employer pension contributions (Ley 065)" => .same "Ley 065 art. 87 c) as amended by Ley 1582 art. 2 II (3,5 %, from gestion 2024) and D.S. 5280 (20.11.2024) annex: Aporte Patronal Solidario 3.50 %, Prima por Riesgo Profesional 1.71 %; SIN RND 102500000052 (Dec 2025) art. 5 restates 1.71 %; no later change found (B; the 2025 family fixed to 3,5 %)"
  | "2200 employer health contribution (Ley 924)" => .same "Ley 924 (1987) art. 3: aporte patronal 10 %; SIN RND 102500000052 (Dec 2025, official) art. 5 b) states 10 %; no 2026 act on the rate found (B)"
  | "3000 employer housing contribution (D.S. 28794)" =>
    .same "PwC WWTS Bolivia (pages last reviewed 21.7.2026). Employer social charges 17.21 % of gross salary (19.51 % mining) = CNS 10 % + professional risk 1.71 % + Aporte Patronal Solidario 3.5 % + housing 2 %: the 2 % housing contribution modelled is part of the stated total."
  | "4200 impuesto a las grandes fortunas" =>
    .same "PwC WWTS Bolivia (pages last reviewed 21.7.2026). Impuesto a las Grandes Fortunas: net wealth above BOB 30 million at 31 December, progressive 1.4 % to 2.4 %, residents on worldwide assets, as modelled (Ley 1357); no 2026 change listed (individual developments: none)."
  | "4300 Impuesto a la Transmisión Gratuita de Bienes (Ley 843 Título VI)" => .same "Ley 843 Texto Ordenado (SIN, actualizado al 31.10.2026): Título VI arts. 99-103 carry no amending note; rates 1 / 10 / 20 % unchanged in 2026 (R12, A)"
  | "4100 recurrent property (4100) (F2)" => .same "Ley 843 Titulo IV as in the SIN texto ordenado updated to 31.10.2026 (official; every amendment carries an editor note): the last change to these articles is Ley 2493 of 4.8.2003, so the 2025 and 2026 text is the same; art. 63 has the Executive update the band amounts by the official USD/BOB rate, which has stayed at 6.96 since 2011. Deloitte Highlights 2025 and 2026 describe the same municipal tax. IPBI: marginal scale of art. 57 on the avaluo fiscal (art. 54) with fixed amounts 0 / 700 / 1 700 / 3 700 Bs; La Paz applies this scale through its own municipal tax law, and its cadastral discounts (heritage values) are outside the scale. (text A; the municipal adoption from the guides)."
  | "5120 Impuesto al Juego (IJ) (K3)" => .replace [BoGlobal.K3Records11.family26]
  | "6000 Impuesto a las Transacciones Financieras (ITF) (K4)" => .replace [BoGlobal.K4Attr13.family26]
  | "5111 IVA" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "bo pit (A): SIN Ley 843 Texto Ordenado al 31.10.2026: art. 26 I (minimo no imponible 2 SMN) and art. 30 (13 %) unchanged; D.S. 21531 art. 8 c) 2 as modified by D.S. 5383 (1.5.2025), Disposicion Adicional Unica: the employees' presumed IVA credit is 13 % of ONE SMN; SMN 2026 Bs 3 300 (D.S. 5516 of 13.1.2026; MTEPS communique DGTHSO-014/2026; from 1.1.2026 per secondary reports); the SIP 60-SMN cap moves with the SMN (ANS thresholds as printed in 2019); 1.x copy BoGlobal/Y2026/Pit",
    families := familyYear,
    absent := [],
    notes := ["Bolivia 2026: kernel 2.10.0 dated model; family statuses in BoGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => BoGlobal.K4Attr13.notes26 g ++ BoGlobal.K3Records11.notes26 g ++ BoGlobal.F2Property8.notes26 g ++ [] ++ BoGlobal.Capital.unsupported args g ++ BoGlobal.Tgb.notes g }

def model : GlobalModel := BoGlobal.model.forYear plan

#guard (BoGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end BoGlobal.Y2026

namespace BoGlobal
open TaxKernel TaxKernel.Global

/-- Bolivia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end BoGlobal
