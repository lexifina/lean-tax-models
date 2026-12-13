import BrGlobal.Y2026.Transfers
import BrGlobal.Model
import BrGlobal.Y2026.Property
import BrGlobal.Y2026.Corporate
import BrGlobal.Y2026.PitLine
import BrGlobal.Y2026.IrrfWithholding
import BrGlobal.Y2026.Excise
import BrGlobal.Y2026.Social
import BrGlobal.Y2026.Req57SimplesSublimit
import BrGlobal.Y2026.Req61IbsCbsVehicle
import BrGlobal.FamilyIds

/-!
# Brazil: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/br.json` (pit) and RESEARCH_ERRATA br. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/br_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT | changed (Y2026/PitLine.lean): annual table 2026, art. 11-A reduction, simplified cap 17 640 | Lei 15.270/2025 |
| every other family | unknown (br.json: not researched) | |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).
-/

namespace BrGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- 2026 citation of the IRPJ and CSLL charges the split `1200 IRPJ` family keeps (builder B1, research br 8, 9). -/
def irpjEv : String :=
  "; 2026: Lei 9.249/1995 art. 3 (15 % + 10 % adicional) and Lei 7.689/1988 art. 3 III (9 %) unchanged in the Planalto compiled texts (an archived copy 20.10.2026 and 3.10.2026; research br 8, 9, reviewer H2, A); Lei 15.525/2026 and LC 224/2025 change only reinsurer and financial-sector rules (not modelled)"

/-- Legacy helper (superseded by `BrGlobal.Y2026.Corporate.families`, which models full 2026 IRPJ, CSLL and non-resident WHT). -/
def irpjKeep (t : String) : Bool := t == "IRPJ" || t == "CSLL"

open AmerCommon in
/-- The 1.x income tax on the 2026 table (`k26`): the base the 2026 stacked family stacks on. -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax ((k26.computeWith args c).toJson)

open AmerCommon in
/-- BR 0 (builder Z3): the 2025 withStack family rebuilt on the 2026 PIT (PATTERN 2): charge = the 2026-table income tax with the stacked income less without it.
Dividends over R$ 50,000 a month from one payer (10 % IRRF, Lei 9.250 art. 6-A by Lei 15.270/2025) and the IRPFM (art. 16-A) are not modelled: no per-payer monthly input, listed. -/
def capF26 : Family := stackFamily pitOf26 "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax) on the 2026 table (Lei 15.270/2025: annual table ano-calendario 2026, art. 11-A reduction); dividend IRRF over R$ 50,000 a month and IRPFM not modelled"

set_option linter.unusedVariables false in
def irpjDropped (args : List String) (g : CanonGlobal) : List String :=
  ((((BrGlobal.model0.families.filter ((·.id == some BrGlobal.FamilyIds.fam1200Irpj))).flatMap fun f => f.run args g []).filter fun ch => !irpjKeep ch.tax).map (fun ch => s!"{ch.oecd.code} {ch.tax}")).eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C: Lei 9.249/1995 art. 10 § 4, 10 % on dividends paid abroad from 1.1.2026 by Lei 15.270/2025, and the other rates not built)"

set_option linter.unusedVariables false in
def repeatRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def repeatInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := repeatRaw g.raw, household := { g.household with year := 2025, raw := repeatRaw g.household.raw } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1100 capital income and gains stacked on the 1.x model" => .replace [capF26]
  | "5120 IOF-Seguros" =>
    .same "RIOF art. 22 § 1º II-IV: 0,38 / 2,38 / 7,38 % unchanged in 2026 (research I2 c2025/br.json entry 12, A); the VGBL threshold (R$600 000 a year across insurers from 1.1.2026, Decreto 12.466/2025) is not modelled"
  | "5111/5112 ICMS, PIS/COFINS, ISS" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ (if ch.tax.startsWith "PIS/COFINS" then "; 2026: Reviewer H2: Planalto compiled text, an archived copy of 20 and 24.10.2026 (planalto refuses the build server): Lei 10.637/2002 art. 2 caput 1,65 % and Lei 10.833/2003 art. 2 caput 7,6 % unchanged; LC 214/2025 notes concern § 1º-A (etanol) and the 2027 extinction (\"Vide\"). (research A; builder B13: charges no longer dropped)" else "; 2026: ICMS (Lei SP 6.374/1989) art. 34 and ISS (São Paulo) art. 16 unchanged in the compiled texts read 22.11.2026 (ALESP; Prefeitura de São Paulo; errata H3 br 2, 4, 21, 22)") } })
  | "4100 IPTU São Paulo" => .same "IPTU (Lei SP 6.989/1966) arts. 7, 7-A, 8, 8-A unchanged in the compiled texts read 22.11.2026 (ALESP; Prefeitura de São Paulo; errata H3 br 2, 4, 21, 22)"
  | "4400 ITBI São Paulo" => .same "ITBI (Lei SP 11.154/1991) art. 10 unchanged in the compiled texts read 22.11.2026 (ALESP; Prefeitura de São Paulo; errata H3 br 2, 4, 21, 22)"
  | "5200 IPVA (São Paulo)" => .replace [BrGlobal.Y2026.Transfers.ipvaF26]
  | "5121 IPI (cigarros, bebidas, demais tabacos), CIDE-combustíveis" => .replace BrGlobal.Y2026.Excise.families
  | "2300 contribuinte individual (Lei 8.212 art. 21)" => .replace [BrGlobal.Y2026.Social.ciF26]
  | "1100 ganho de capital de pessoa física (Lei 8.981 art. 21)" =>
    .same "Planalto compiled text, an archived copy of 26.10.2026 (planalto refuses the build server): Lei 8.981/1995 art. 21 I-IV (15 / 17,5 / 20 / 22,5 %, wording of Lei 13.259/2016); no 2024-2026 amendment note in the article. (Reviewer H2; bulk builder, B)"
  | "1100 ganho de capital: alienação em partes do mesmo bem (Lei 8.981 art. 21 § 3)" =>
    .same "Lei 8.981/1995 art. 21 § 3 (Câmara dos Deputados compiled text, read 3 Dec 2026): gains of parts of the same asset sold up to the end of the following calendar year are summed, the tax paid on earlier parts deducted (A)"
  | "2200 contribuição patronal (Lei 8.212 art. 22 I)" =>
    .same "Planalto compiled text, an archived copy of 18.10.2026 (planalto refuses the build server): Lei 8.212/1991 art. 22 I 20 % unchanged; the only 2024-26 notes in art. 22 are Lei 14.973/2024 (already in force in 2025). (Reviewer H2; bulk builder, A)"
  | "2200 RAT/GILRAT (Lei 8.212 art. 22 II a))" =>
    .same "Planalto compiled text, an archived copy of 18.10.2026 (planalto refuses the build server): Lei 8.212/1991 art. 22 II a)-c) 1 / 2 / 3 % unchanged (no 2025-26 note). (Reviewer H2; bulk builder, B)"
  | "3000 salário-educação (Lei 9.424 art. 15)" =>
    .same "Planalto compiled text, an archived copy of 15.10.2026 (planalto refuses the build server): Lei 9.424/1996 art. 15 2,5 % (wording of Lei 10.832/2003); no later note. (Reviewer H2; bulk builder, A)"
  | "1100 ganho líquido em ações e ganho de capital agregado (Lei 11.033 art. 2; Lei 14.754 art. 2; Lei 8.981 art. 21)" =>
    -- Senado Legis official texts verified 2026-11-27: Lei 11.033/2004 arts. 2º I-II, 3º I (norma 570482/34620905), Lei 14.754/2023 arts. 2º § 1º, 3º (norma 37911511/37928599), Lei 8.981/1995 art. 21 I-IV (norma 550857/34619605); MP 1.303/2025 vigência encerrada (Ato PCN 67/2025, DOU 15/10/2025).
    .same "Senado Legis official compiled texts (read 2026-11-27, grade A): Lei 11.033/2004 arts. 2º I-II (20 % day trade; 15 % demais hipóteses) e 3º I (isenção <= R$ 20.000/mês mercado à vista, norma 570482/34620905), Lei 14.754/2023 arts. 2º § 1º e 3º (15 % aplicações/controladas no exterior, norma 37911511/37928599), e Lei 8.981/1995 art. 21 I-IV (15-22,5 %, norma 550857/34619605) inalterados em 2026; MP 1.303/2025 teve vigência encerrada pelo Ato do Presidente do Congresso Nacional nº 67/2025 (DOU 15/10/2025)"
  | "1200 IRPJ" =>
    .replace BrGlobal.Y2026.Corporate.families
  | "5120 IOF-Seguros (reviewer K3)" => .same "RIOF art. 22 with its amendment notes (Câmara norma atualizada, 22.11.2026): no 2026 decree touches the 7,38 / 2,38 / 0,38 % rates; VGBL: 5 % above R$ 600 000 a year from 1.1.2026 (Decreto 12.499/2025), listed (A) (reviewer K3)"
  | "4300 ITCMD (São Paulo2025)" => .replace [BrGlobal.Y2026.Property.itcmdF]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Receita Federal Tabelas 2026 (annual table ano-calendario 2026, A); Lei 9.250 art. 11-A reducao anual and art. 10 X desconto simplificado 17.640,00 (Lei 15.270/2025, A); Portaria Interministerial MPS/MF 13/2026 INSS employee bands 2026 (Y2026/PitLine.lean, A); Lei 9.250 arts. 6º-A, 16-A and 16-B dividend withholding, annual minimum IRPFM and reducer modelled on complete optional inputs (Cover.lean, A)",
    families := familyYear,
    extra := [BrGlobal.Y2026.IrrfWithholding.family, BrGlobal.Y2026.Req57SimplesSublimit.family, BrGlobal.Y2026.Req61IbsCbsVehicle.family],
    absent := [{ oecd := .wealth, why := "PwC WWTS Brazil (pages last reviewed 23.9.2026): there are no net wealth/worth taxes in Brazil (the federal large-fortunes tax of Constituicao art. 153 VII has never been instituted), as in the 20 ... (builder B13)" }] ++ [{ oecd := .propertyOther, why := "4500: not levied in 2025 and 2026: reviewer RF 2026-11-23: OECD Global Revenue Statistics (dataflow DSD_REV_COMP_GLOBAL@DF_RSGLOBAL, BRA, general government S13, heading 4500, % of GDP): 2022 0.000, 2023 0.000, 2024 0.000; nil (under 0.001 % of GDP) in every year published, so no tax is booked under this heading around the 2025-26 model years. The contribuicao de melhoria yields no recorded revenue. Grade B (dataset, no tax guide reviewed in 2026 contradicts). (reviewer X3)" }],
    notes := ["Brazil 2026: kernel 2.10.0 dated model; family statuses in BrGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => BrGlobal.Y2026.Req61IbsCbsVehicle.unsupported g ++ BrGlobal.Y2026.Req57SimplesSublimit.unsupported g ++ BrGlobal.Y2026.IrrfWithholding.unsupported g ++ BrGlobal.K3Records12.notes26 g ++ BrGlobal.Y2026.Transfers.unsupported26 g ++ BrGlobal.Consumption.unsupported args g ++ BrGlobal.Corporate.unsupported args g ++ BrGlobal.Capital.unsupported args g ++ BrGlobal.Social.unsupported args g ++ BrGlobal.Y2026.Property.unsupported args g ++ BrGlobal.Transfers.unsupported args g ++ BrGlobal.Y2026.Excise.unsupported args g ++ (BrGlobal.Y2026.Corporate.unsupported26 g) }

def model : GlobalModel :=
  -- Lei 8.212/1991 arts. 20, 28 I, § 9º "j" + Portaria Interministerial MPS/MF 13/2026: wire 2026 INSS bands into Cover.plrF
  let m := BrGlobal.Cover.wrapModel pitOf26 2026 (BrGlobal.model0.forYear plan) inssAnnual26 decl26
  { m with families := m.families.filter (fun f => f.id != some BrGlobal.FamilyIds.fam4300ItcmdSaoPauloOptionalInput) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BrGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard ((BrGlobal.model0.families.filter (·.name == "1100 capital income and gains stacked on the 1.x model")).map (·.name)) == [capF26.name]
#guard irpjKeep "IRPJ" && irpjKeep "CSLL" && !irpjKeep "Withholding tax (non-residents)"
#guard BrGlobal.Corporate.regime.citTax { profit := 1000000 } == 36000 + 190000
#guard model.year == 2026
-- Lei 8.212/1991 arts. 20, 28 I, § 9º "j" + Portaria Interministerial MPS/MF 13/2026:
-- non-complying PLR of R$ 12,000 on R$ 96,000 wages (R$ 8,000/mo -> R$ 9,000/mo) hits the 2026 INSS ceiling (R$ 8,475.55) not 2025 (R$ 8,157.41)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard BrTax.toReais (inssAnnual26 (96000 + 12000) - inssAnnual26 96000) == 799
#guard BrTax.toReais (BrTax.inssAnnual (96000 + 12000) - BrTax.inssAnnual 96000) == 264
#guard BrTax.toReais (inssAnnual26 (18000 + 12000) - inssAnnual26 18000) == 1058
#guard BrTax.toReais (BrTax.inssAnnual (18000 + 12000) - BrTax.inssAnnual 18000) == 1077
-- Lei 11.033/2004 arts. 2º I-II, 3º I & Lei 8.981/1995 art. 21 I: verified unchanged for 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (BrGlobal.Capital.listedShareCharge 700 false 5000 "year").due == 0
#guard (BrGlobal.Capital.listedShareCharge 700 false 20000 "year").due == 0
#guard (BrGlobal.Capital.listedShareCharge 700 false 20001 "year").due == 105
#guard (BrGlobal.Capital.listedShareCharge 700 true 5000 "year").due == 140
#guard BrGlobal.Capital.gcTax 700 == 105

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5111/5112 ICMS, PIS/COFINS, ISS"].all fun n => (BrGlobal.model0.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard BrGlobal.model0.families.all fun f => (f.name == "2200 RAT/GILRAT (Lei 8.212 art. 22 II a))") == (f.id == some BrGlobal.FamilyIds.fam2200RatGilratLei8212Art22IiA)
#guard model.families.all fun f => (f.name == "2200 RAT/GILRAT (Lei 8.212 art. 22 II a))") == (f.id == some BrGlobal.FamilyIds.fam2200RatGilratLei8212Art22IiA)
#guard BrGlobal.model0.families.all fun f => (f.name == "4300 ITCMD (São Paulo, optional input)") == (f.id == some BrGlobal.FamilyIds.fam4300ItcmdSaoPauloOptionalInput)
#guard model.families.all fun f => (f.name == "4300 ITCMD (São Paulo, optional input)") == (f.id == some BrGlobal.FamilyIds.fam4300ItcmdSaoPauloOptionalInput)
#guard BrGlobal.model0.families.all fun f => (f.name == "4400 ITBI São Paulo") == (f.id == some BrGlobal.FamilyIds.fam4400ItbiSaoPaulo)
#guard model.families.all fun f => (f.name == "4400 ITBI São Paulo") == (f.id == some BrGlobal.FamilyIds.fam4400ItbiSaoPaulo)
-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard BrGlobal.model0.families.all fun f => (f.name == "1200 IRPJ") == (f.id == some BrGlobal.FamilyIds.fam1200Irpj)
#guard model.families.all fun f => (f.name == "1200 IRPJ") == (f.id == some BrGlobal.FamilyIds.fam1200Irpj)
#guard BrGlobal.model0.families.all fun f => (f.name == "2200 contribuição patronal (Lei 8.212 art. 22 I)") == (f.id == some BrGlobal.FamilyIds.fam2200ContribuicaoPatronalLei8212Art22I)
#guard model.families.all fun f => (f.name == "2200 contribuição patronal (Lei 8.212 art. 22 I)") == (f.id == some BrGlobal.FamilyIds.fam2200ContribuicaoPatronalLei8212Art22I)
#guard BrGlobal.model0.families.all fun f => (f.name == "3000 salário-educação (Lei 9.424 art. 15)") == (f.id == some BrGlobal.FamilyIds.fam3000SalarioEducacaoLei9424Art15)
#guard model.families.all fun f => (f.name == "3000 salário-educação (Lei 9.424 art. 15)") == (f.id == some BrGlobal.FamilyIds.fam3000SalarioEducacaoLei9424Art15)
-- provenance: property (L057 reviewer D13: on the base and year models, picking the capital stacking family by its typed id (AmerCommon.capitalStackId) selects exactly the families its printed name did)
#guard BrGlobal.model0.families.all fun f => (f.name == "1100 capital income and gains stacked on the 1.x model") == (f.id == some AmerCommon.capitalStackId)
#guard model.families.all fun f => (f.name == "1100 capital income and gains stacked on the 1.x model") == (f.id == some AmerCommon.capitalStackId)
end BrGlobal.Y2026

namespace BrGlobal
open TaxKernel TaxKernel.Global

/-- Brazil with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end BrGlobal
