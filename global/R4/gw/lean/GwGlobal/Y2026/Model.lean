import GwGlobal.Model
import GwGlobal.Y2026.Oge2026
import GwGlobal.Y2026.Ci2026

/-!
# GW: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/gw.json` (unchanged rows) by the bulk builder. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/gw_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same (B): WTO IDB applied tariff notified for 2026 (HS 2022, member C624) read with research_m/idb5.py --year 2026 (cache customs/ |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): the customs arm's tax-prefix drop is gone: every customs charge carries its rule's name (kernel TariffRule.charges_tax) and no rule name starts with a dropped prefix (#guard below), so it kept every charge (customsFamily_filter_vacuous).
-/

namespace GwGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GwGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Imposto sobre o Valor Acrescentado (IVA)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C624) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C624_2026, 73 requests) for the 22 HS6 of customs/packs/gw.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C624): 50 ... (Reviewer R6; builder B7, B)" } })
  | "5111 Imposto sobre o Valor Acrescentado (IVA)" =>
    .same "carried forward, 2026 unverified: current official MEF OGE2026 PDF downloaded26Nov2026 still leaves law number/date blank; no enacted amendment identified. 2025 computation retained pending enacted text; source Y26/work/y26b/sources/GW_fresh165.txt."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "carried forward, 2026 unverified: current official MEF OGE2026 PDF downloaded26Nov2026 still leaves law number/date blank; no enacted amendment identified. 2025 computation retained pending enacted text; source Y26/work/y26b/sources/GW_fresh165.txt.",
    families := familyYear,
    extra := [GwGlobal.Y2026.Ci.family],  -- rc 1 Dec 2026: contribuição industrial 25 %, 1 % minimum, derrama 2 % (Y2026/Ci2026.lean)
    absent := [],
    notes := ["GW 2026: kernel 2.10.0 dated model; family statuses in GwGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => ["1100 IDPC 2026: not computed; new tax appears in official budget copy with blank law number/date, enacted provision not read. The predecessor2025 Imposto de Democracia was unpriced, so no amount can be carried. Other budget-amendment classifications/exemptions remain unverified."] ++ [] ++ droppedNotes args g ++ ((if g.consumption.any (fun s => s.good == .food || s.good == .transport) then ["5111 IVA: 2025 classification carried forward, 2026 unverified; current MEF budget PDF law number/date blank, enactment not read."] else [])) }

/-- SISA (Contribuição de Registo) and Imposto de Selo Especial on a purchase of immovable property, and the
Contribuição Predial Urbana (2 Dec 2026). Direção-Geral das Contribuições e Impostos, «SISA - Folha de Cálculo da
Contribuição de Registo (SISA) e Imposto de Selo Especial» (version of 06/04/2021, kontaktu.mef.gw, read 2 Dec
2026), citing art. 23º da Lei nº 3/2015 and art. 15-A da Lei nº 2/2018: «Taxa: 5%»; «Contribuinte: Adquirente»;
«Valor tributável: O maior valor entre: a) valor da transmissão ou valor de aquisição/compra; b) mínimo fixado»
(4.000 FCFA a square metre of urban land); «Imposto de Selo Especial: artigo 50º da tabela do Código do IS. Base
tributável: valor da SISA, Taxa de 7%, mas valor mínimo deve ser 4.000 FCFA; Contribuinte é o adquirente». The two
laws themselves were not read. The minimum by area is not applied (the price, or the assessed value where higher).
Código da Contribuição Predial Urbana (DGCI text updated to 31-12-2020, same site): art. 1º a tax on «o rendimento
de prédios urbanos»; art. 16º b) for a building not let «o valor da utilidade correspondente» fixed by valuation;
art. 8º exempt where «o rendimento colectável não ultrapasse 120.000 FCFA»; art. 27º (Lei nº 03/2015): «a.
Rendimento colectável excedente a 600.000 FCFA e não superior a 1.200.000 FCFA: 15%; b. Rendimento colectável
excedente a 1.200.000 FCFA: 18%»; art. 26º nº 2 no assessment under 2.000 FCFA. The rendimento colectável is the
asset's `annualValue`; the rate of its band is applied to the whole of it; the text names no rate from 120.001 to
600.000 FCFA and nothing is booked there (listed). Not applied: art. 9º (five years' exemption of a new dwelling
of its owner). -/
def sisa26 : Family :=
  { name := "4400 SISA e Imposto de Selo Especial (transmissão de imóveis)", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.flatMap fun (p, i) =>
        if !p.kind.isRealEstate then [] else
        let v := max p.price p.assessed
        let sisa := divR .down (5 * v) 100
        if sisa ≤ 0 then [] else
        [flatCharge .transactions "SISA - Contribuição de Registo (5 %)" sisa (event := s!"purchase {i + 1}") (base := v)
          (statute := "DGCI, folha de cálculo da SISA (art. 23º da Lei nº 3/2015; art. 15-A da Lei nº 2/2018): 5 % of the value of the transfer, on the acquirer"),
         flatCharge .transactions "Imposto de Selo Especial (7 % da SISA)" (max 4000 (divR .down (7 * sisa) 100)) (event := s!"purchase {i + 1}") (base := sisa)
          (statute := "Código do Imposto do Selo, tabela art. 50º (DGCI, folha de cálculo da SISA): 7 % of the SISA, minimum 4.000 FCFA, on the acquirer")] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((sisa26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 30000000 }] } []).map (·.due)) == [1500000, 105000]

/-- Contribuição Predial Urbana: the rule and its source are set out above `sisa26`. How the rates of art. 27º
apply is stated by the Despacho Nº 085/MEF/2016 of the Minister of Finance (kontaktu.mef.gw, read 3 Dec 2026),
n.º 13: «As taxas da CPU a serem aplicadas sobre o rendimento colectável mensal devem ser as mesmas previstas no 27º
do Código de CPU, alterada pelo artigo 14º da Lei nº 3/2015 ... devendo as faixas de valores da tabela de incidência
anual ... serem divididas por doze»; monthly table from January 2016: «Até 50.000: 0% isento; entre 50.001 a
100.000: 15%, parcela a abater 7.500; acima de 100.000: 18%, parcela a abater 10.500». On the year: nothing to
600.000 FCFA; 15 % less 90.000 to 1.200.000; 18 % less 126.000 above: the rates bear on the slices, not on the
whole rendimento colectável. -/
def cpu26 : Family :=
  { name := "4100 Contribuição Predial Urbana", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      g.assets.zipIdx.filterMap fun (a, i) =>
        if !(a.kind == .home || a.kind == .realEstate) || a.annualValue ≤ 600000 then none else
        let due := if a.annualValue > 1200000 then divR .down (18 * a.annualValue) 100 - 126000 else divR .down (15 * a.annualValue) 100 - 90000
        if due ≤ 0 then none else
        some (flatCharge .propertyRecurrent "Contribuição Predial Urbana" due (event := s!"asset {i + 1}") (base := a.annualValue)
          (statute := "Código da Contribuição Predial Urbana arts. 1º, 16º, 27º (Lei nº 03/2015): Despacho Nº 085/MEF/2016 n.º 13: nothing to 600.000 FCFA of rendimento colectável, 15 % less 90.000 to 1.200.000, 18 % less 126.000 above")) }

def cpuNotes26 (g : CanonGlobal) : List String :=
  (if g.assets.any (fun a => (a.kind == .home || a.kind == .realEstate) && a.annualValue < 0) then
    ["4100 Contribuição Predial Urbana: a building without annualValue (the rendimento colectável fixed by valuation) is not computed"] else []) ++
  []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((cpu26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 30000000, annualValue := 1000000 }] } []).map (·.due)) == [60000]

/-- INSS employer social security contribution (2200, national level, tax year 2026).
Sources:
* Decreto-Lei n.º 5/86, de 29 de Março (Regulamento do Regime Geral de Previdência Social;
  https://storage-api.inss.gw/cms-prod/Dec_Lei_5_86_70ca628ce4.pdf; held `owners/GW/sources/inss_decree.pdf`,
  SHA-256 `8b261fbae8eaeb85fea9f1c0e55615231a924c06e3ba6b1099e66e7273187a75`):
  - Artigo 81.º n.º 1: «As entidades empregadoras e trabalhadores abrangidos pelo regime de Previdência Social ficam
    sujeitos ao pagamento das contribuições, fixadas em percentagens das remunerações pagas e recebidas.»
  - Artigo 81.º n.º 5: «A qualidade de pensionista não exime do pagamento de contribuições pelo exercício de actividade
    obrigatoriamente abrangida pelo presente diploma.»
  - Artigo 82.º n.º 1: «Consideram-se remunerações para efeito de base de incidência de contribuições, as prestações a
    que, nos termos do contrato de trabalho, das normas que o regem, ou dos usos, o trabalhador tem direito...»
  - Artigo 84.º n.º 1: «A taxa contributiva do regime é de 22%, correspondendo 14% à entidade empregadora e 8% ao
    trabalhador.» (No earnings floor or ceiling.)
  - Artigo 84.º n.º 3: «À taxa contributiva referida no número 1. acrescerá a que for fixada em legislação própria para
    o risco de doenças profissionais e acidentes de trabalho.» (Separate work-injury scheme under Decretos n.º 4/80 e
    6/80, 2%–10% by risk class; not modelled.)
* INSS Declaração de Remunerações 2025 (https://storage-api.inss.gw/cms-prod/MAPA_FOS_2025_1_660518b5b0.pdf; held
  `owners/GW/sources/inss_form2025.pdf`, SHA-256 `00550bea7a0edad266d61717156b1fbd75661fa93ef12a75289b3dce721a1e11`):
  «REFERENTE AO MÊS/ANO 2025», «TAXA CONTRIBUTIVA», «RG (8% + 14%)», «8%- Trabalhador», «14% Patronato».
* INSS official revision notice (https://www.inss.gw/inss-apresenta-proposta-de-revisao-das-leis-aos-trabalhadores-e-empregadores;
  fetched 26 Nov 2026; held `owners/GW/sources/inss_2026_revision_full.html`,
  SHA-256 `95f7cbaa5245f617b91e3e9400dd3d060385d909915f167c8993deed22f8db6b`): confirms Lei n.º 4/2007 (Lei de
  Enquadramento da Proteção Social) and Decreto-Lei n.º 5/86 remained in force in 2026 while revision proposals were
  under consultation.
Conditions: covered employment wages/payroll at 14% with no ceiling (modelled, incl. working pensioners under
art. 81.º n.º 5); public-sector statutory exclusion (art. 2.º), foreign-worker posting rules (art. 5.º), art. 82.º n.º 2
remuneration exclusions, art. 81.º n.º 4 monthly upward rounding, and art. 84.º n.º 3 separate occupational-risk
insurance (Decretos n.º 4/80 e 6/80) are not modelled. -/
def inssEmployer26 : Family :=
  R4.payrollCapFamily .sscEmployer
    "INSS — contribuição da entidade empregadora (14 %)"
    1400 (-1)
    "Decreto-Lei n.º 5/86 art. 81.º n.º 1, art. 82.º n.º 1 e art. 84.º n.º 1 (Regulamento do Regime Geral de Previdência Social; Lei n.º 4/2007): 14 % of gross wages/payroll, no ceiling (INSS 2025 DR form; INSS Nov 2026 revision notice confirms in force for 2026)"
    (level := .social)

def inssEmployerNotes26 (g : CanonGlobal) : List String :=
  if (g.entity == .company && g.company.payroll > 0) || (g.entity != .company && g.household.adults.any (·.wages > 0)) then
    ["2200 INSS employer contributions: 14 % general scheme modelled (Decreto-Lei n.º 5/86 art. 84.º n.º 1); not modelled: separate occupational-risk tariff (art. 84.º n.º 3, Decretos n.º 4/80 e 6/80, 2 %–10 % by risk class), public-sector statutory exclusion (art. 2.º), art. 82.º n.º 2 remuneration exclusions, and art. 81.º n.º 4 monthly rounding"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((inssEmployer26.run [] { id := "h", household := { id := "h", adults := [{ wages := 3600000 }] } } []).map (·.due)) == [504000]
#guard ((inssEmployer26.run [] { id := "h2", household := { id := "h2", adults := [{ wages := 3600000 }, { wages := 1800000 }] } } []).map (·.due)) == [504000, 252000]
#guard ((inssEmployer26.run [] { id := "h0", household := { id := "h0", adults := [{ wages := 0 }] } } []).map (·.due)) == []
#guard ((inssEmployer26.run [] { id := "c", entity := .company, household := { id := "c" }, company := { payroll := 10000000, employees := 5 } } []).map (·.due)) == [1400000]

def model : GlobalModel :=
  { GwGlobal.model.forYear plan with
    families := (GwGlobal.model.forYear plan).families ++ [sisa26, cpu26, inssEmployer26],
    unsupported := fun args g => (GwGlobal.model.forYear plan).unsupported args g ++ cpuNotes26 g ++ inssEmployerNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (GwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5123 customs import duties"].all fun n => (GwGlobal.model.families.filter (·.name == n)).length == 1
-- provenance: property (L057 reviewer D12: no customs rule's name starts with a prefix the plan dropped, so the drop kept every customs charge: kernel customsFamily_filter_vacuous)
#guard [GwGlobal.tariff].all fun t => !(["Imposto sobre o Valor Acrescentado (IVA)"].any fun d => t.name.startsWith d)
end GwGlobal.Y2026

namespace GwGlobal
open TaxKernel TaxKernel.Global

/-- GW with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end GwGlobal

-- B2 payroll tests: begin (expected values: arithmetic on the rate and ceiling quoted in this module, checked by the build tools; not the model's output)
-- provenance: statute (Decreto-Lei n.º 5/86 art. 81.º n.º 1, art. 82.º n.º 1 e art. 84.º n.º 1 (Regulamento do Regime Geral de Previdência Social; Lei n.º 4/2007): 14 % of gross wages; rate 14 % with no ceiling, quoted): payroll 1,000,000 -> rate x 1,000,000; 10,000 employees at 10,000,000 each: no ceiling applies
#guard ((GwGlobal.Y2026.inssEmployer26.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 1000000, employees := 1 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [140000]
#guard ((GwGlobal.Y2026.inssEmployer26.run [] ({ id := "c", entity := .company, household := { id := "c" }, company := { payroll := 100000000000, employees := 10000 } } : TaxKernel.Global.CanonGlobal) []).map (·.due)) == [14000000000]
-- B2 payroll tests: end
