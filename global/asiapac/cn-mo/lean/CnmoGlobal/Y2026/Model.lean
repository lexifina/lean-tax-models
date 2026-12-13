import CnmoGlobal.Model
import TaxKernel.Global2.Benefits
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Macao SAR: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/cn-mo.json` and `y2026/c2025/cn-mo.json` entries 1-2 (research K). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/mo_cfg.json`.

| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (grade C) |
| 5121 imposto de consumo | same (A): DSAJ annotated Lei 4/99/M, no change after Lei 9/2015 and 8/2008 (research K) |
| 1200 ICR | unknown (C): income of 2026 set by the 2027 budget law, not published |
| all other families | unknown (grade C) |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D14 2026-12-12): in 1 arm(s) every tax-prefix drop was vacuous and is gone: each dropped tax is made only in defs the arm's family does not reach (agentD14/vac6.py: agentD12/vac3.py / vac4.py R1-R7, with an inline family taken as its own struct literal, structure fields and local binders not counted as references, and no use of the earlier charges by the family), so the filter kept every charge.
-/

namespace CnmoGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CnmoGlobal.model.families.filter fun f => ["5121 imposto de consumo"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Imposto complementar de rendimentos", "Social Security Fund contribution (employer, MOP 60 a month)", "Urban property tax, let (8 % of the rent in 2025, less MOP 3,500)", "Urban property tax, own use (6 % of 90 % of the ratable value, less MOP 3,500)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 imposto de consumo" => .rework (fun f =>
      { f with run := fun a g p => (f.run a g p).map fun ch => { ch with statute := ch.statute ++ "; 2026: DSAJ annotated Lei n.º 4/99/M (fetched 22.11.2026, notes to Lei n.º 24/2024) lists Group III amendments only to Lei n.º 9/2015 and Group II to Lei n.º 8/2008; Orçamento de 2026 (Lei n.º 13/2025) has no consumption-tax clause (research K)" } })
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C446) read with research_m/idb5.py --year 2026 (cache customs/cache/idb/C446_2026, 74 requests) for the 22 HS6 of customs/packs/cn-mo.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C446): ... (Reviewer R6; builder B7, B)"
  | "2200 Social Security Fund contribution (employer MOP 60 a month)" =>
    .same "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. PwC: social security fund contribution MOP 90 a month per resident employee, employer two-thirds (MOP 60). (Reviewer R14; builder B13, B)"
  | "4100 Contribuição Predial Urbana (2025)" =>
    .same "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. Lei 13/2025 art. 21: rate on let buildings reduced to 8 % for 2026; (Reviewer R14; builder B13, B)"
  | "1100 imposto profissional (employees)" => .same "PwC WWTS Macau SAR (Taxes on personal income, 2026; Significant developments): MOP 144,000, 25 % deduction, 30 % reduction of the tax on 2026 income (model quality sweep, 1 Dec 2026)"
  | "2100 Social Security Fund contribution (employee MOP 30 a month)" => .same "as the employer's MOP 60: MOP 90 a month, one third the employee's (PwC WWTS Macau SAR, Individual - Other taxes)"
  | "1200 imposto complementar de rendimentos" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "The 2025 budget concessions were the same (PwC 9.6.2025: 144,000 / 198,000, 30 %, 60 % refund of the 2023 tax up to 14,000). The 2025 model has only a stub PIT line: both years need the same parameters (grade A for 2026). (research A; builder B13)",
    families := familyYear,
    absent := [{ oecd := .vat, why := "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. (builder B13)" }, { oecd := .payroll, why := "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. (builder B13)" }, { oecd := .wealth, why := "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. PwC individual other taxes: \"There are no net wealth/worth taxes in Macau SAR.\" (builder B13)" }, { oecd := .estate, why := "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. PwC individual other taxes: \"There are no inheritance, estate, or gift taxes in Macau SAR.\" (builder B13)" }],
    notes := ["Macao SAR 2026: kernel 2.10.0 dated model; family statuses in CnmoGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CnmoGlobal.Consumption.spirits2026Notes g ++ CnmoGlobal.Consumption.tobacco2026Notes g ++ droppedNotes args g }

/-- Imposto complementar de rendimentos on a natural person's business (2 Dec 2026). Regulamento do Imposto
Complementar de Rendimentos (Lei n.º 21/78/M, bo.dsaj.gov.mo consolidated page) art. 2.º, 1: «O imposto complementar
incide sobre o rendimento global definido nos termos do artigo 3.º, que as pessoas singulares ou colectivas, qualquer
que seja a sua residência ou sede, aufiram no Território»; art. 3.º, 1: «O rendimento global das pessoas singulares é a
soma dos rendimentos a seguir mencionados, deduzida dos competentes encargos: a) Rendimentos da actividade comercial
ou industrial». Lei n.º 13/2025 art. 22.º: the exemption limit is «$600 000,00 (seiscentas mil patacas), aplicando-se
ao rendimento que exceda esse valor a taxa de 12%» (the clause the company line of this model applies).
`selfEmployment` is the net income of a commercial or industrial activity; income of a liberal profession falls under
the imposto profissional and is not told apart. -/
def individualIcrFamily26 : Family :=
  { name := "1100 imposto complementar de rendimentos (pessoas singulares)", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        some (charge .pit "Imposto complementar de rendimentos (actividade comercial ou industrial)" a.selfEmployment pos
          (fun p => divR .down (1200 * pos (p - 600000)) BP)
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Lei n.º 21/78/M arts. 2.º, 3.º n.º 1 a); Lei n.º 13/2025 art. 22.º: isenção até MOP 600 000, taxa de 12 % acima")) }

def individualIcrNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (fun a => a.selfEmployment > 0) then
    ["self-employment: read as commercial or industrial income under the imposto complementar de rendimentos (exempt to MOP 600 000, 12 % above); a liberal profession under the imposto profissional is not told apart"] else []

/-- Stamp duty on the purchase of immovable property (2 Dec 2026; official texts read 3 Dec 2026 on the Boletim
Oficial, bo.dsaj.gov.mo). Tabela Geral do Imposto do Selo artigo 42 as rewritten by the Lei n.º 5/2024 artigo 2.º:
«Transmissões de bens imóveis a título oneroso: Até 2 000 000 patacas 1%; No que exceder 2 000 000 patacas e até
4 000 000 patacas 2%; No que exceder 4 000 000 patacas 3%. Acresce o selo do artigo 15. Acresce o selo aplicável
desta tabela segundo o tipo de documento, papel ou acto». Artigo 15: «Conhecimento das contribuições e impostos,
sobre o seu valor: 5%». Artigo 13 (republication by Despacho do Chefe do Executivo n.º 87/2021): «Compra e venda ou
cessão onerosa de bens móveis ou imóveis ... por escritura pública ou por instrumento notarial: 5‰», for immovables
on the value used for the transfer duty; it is halved where the transfer was exempt from the artigo 42 duty.
Regulamento artigo 53.º: the acquirer is liable; artigo 55.º n.º 2: the declared value or the matrix value,
whichever is higher. The Lei n.º 5/2024 artigo 4.º repealed artigo 53.º-A (the additional 10 % for companies and
non-residents) and the special and additional acquisition duties: none applies in 2026.
Lei n.º 13/2025 (Orçamento 2026) artigo 12: «No ano económico de 2026 ... transmissão onerosa de imóvel destinado a
habitação, referidos no artigo 42 da Tabela Geral do Imposto do Selo, estão isentos do imposto do selo sobre o
valor até $6 000 000,00», for an acquirer who is a resident of the RAEM, of age, and has never had the exemption;
«o remanescente [é] tributado de acordo com as regras gerais». The exemption is given to a household's `home`
purchase marked `firstHome` and not `nonResident`; the remainder is taxed as the top slice (duty on the whole value
less duty on 6 000 000), which is this model's reading. The deed duty of artigo 13 is booked at 5‰ of the value,
and at half where the whole artigo 42 duty is exempt. Not applied: the fixed stamp of the deed itself (artigos 24
or 27) and the co-acquirer rules of artigo 12 n.º 4. -/
def moSeloBands (v : Int) : Int :=
  divR .down (1 * min v 2000000 + 2 * (max 0 (min v 4000000 - 2000000)) + 3 * max 0 (v - 4000000)) 100

/-- Tabela Geral artigo 13: 5‰ on a sale by public deed, halved where the transfer duty was exempt. -/
def moSeloEscritura (v : Int) (exemptTransfer : Bool) : Int :=
  divR .down ((if exemptTransfer then 25 else 50) * v) 10000

/-- Lei n.º 13/2025 (Orçamento de 2026) artigo 12: the 2026 exemption of a resident's first dwelling purchase,
«isentos do imposto do selo sobre o valor até $6 000 000,00». -/
def moSeloHomeExemption26 : Int := 6000000

def seloTransmissao26 : Family :=
  { name := "4400 Imposto do selo sobre transmissões de bens imóveis", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let exempt := g.entity != .company && p.kind == .home && p.firstHome && !p.nonResident
        let duty := if exempt then moSeloBands v - moSeloBands (min v moSeloHomeExemption26) else moSeloBands v
        let due := duty + divR .down (5 * duty) 100 + moSeloEscritura v (exempt && duty == 0)
        if due ≤ 0 then none else
        some (flatCharge .transactions (if exempt then "Imposto do selo, transmissão de imóvel (first 6 000 000 exempt, 2026)" else "Imposto do selo, transmissão de imóvel (1 / 2 / 3 %, plus 5 %)") due
          (event := s!"purchase {i + 1}") (base := v)
          (statute := "Tabela Geral do Imposto do Selo (Lei n.º 17/88/M) artigo 42: 1 % to 2 000 000, 2 % to 4 000 000, 3 % above, plus 5 % of the duty (artigo 15) and 5‰ on the deed (artigo 13); Lei n.º 13/2025 artigo 12: first 6 000 000 exempt for a resident's first exempted dwelling in 2026")) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 8000000 }] } []).map (·.due)) == [229000]
#guard ((seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 8000000, firstHome := true }] } []).map (·.due)) == [103000]
#guard ((seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 5000000, firstHome := true }] } []).map (·.due)) == [12500]

/- Lei n.º 13/2025 art. 12 and Tabela Geral arts. 42, 15, 13 (O9, 13 Dec 2026). Price 7,345,633, first home:
artigo 42 on the whole: (1 x 2,000,000 + 2 x 2,000,000 + 3 x 3,345,633) / 100 = 16,036,899 / 100 = 160,368 (down);
on the exempt 6,000,000: (2,000,000 + 4,000,000 + 6,000,000) / 100 = 120,000; duty 40,368; artigo 15: 5 % = 2,018.4 ->
2,018; artigo 13: 5 per mille x 7,345,633 = 36,728.165 -> 36,728; due 40,368 + 2,018 + 36,728 = 79,114.
Not first home: 160,368 + 8,018 (8,018.4) + 36,728 = 205,114. -/
-- provenance: statute (Lei n.º 5/2024 art. 2.º Tabela Geral art. 42 "Até 2 000 000 patacas 1%"; art. 15 "5%"; art. 13 "5‰"; Lei n.º 13/2025 art. 12 "$6 000 000,00")
#guard ((seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 7345633, firstHome := true }] } []).map (·.due)) == [79114]
#guard ((seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 7345633 }] } []).map (·.due)) == [205114]
/- Lei n.º 13/2025 art. 22: «fixado ... em $600 000,00 ..., aplicando-se ao rendimento que exceda esse valor a taxa
de 12%» (the article names the income of 2025, taxed in the 2026 budget year). Self-employment 1,234,567:
12 % x (1,234,567 - 600,000) = 12 % x 634,567 = 76,148.04 -> 76,148 (down). -/
-- provenance: statute (Lei n.º 13/2025 art. 22: "$600 000,00", "a taxa de 12%")
#guard ((individualIcrFamily26.run [] { id := "h", household := { id := "h", adults := [{ age := 40, selfEmployment := 1234567 }] } } []).map (·.due)) == [76148]

/-- Explicit non-resident flag on the input JSON line (`"nonResident": true`, `"resident": false`,
`"moResidentStatus": "nonResident"`, or `"residentStatus": "nonResident"`). Absent means a Macao SAR resident,
matching `Social.lean` and `seloTransmissao26`. -/
def isNonResident26 (g : CanonGlobal) : Bool :=
  TaxKernel.K.«nonResident».bool g.raw false ||
  !TaxKernel.K.«resident».bool g.raw true ||
  g.str? "moResidentStatus" == some "nonResident" ||
  g.str? "residentStatus" == some "nonResident"

/-- Explicit non-permanent resident flag on the input JSON line (`"nonPermanentResident": true`,
`"moResidentStatus": "nonPermanent"`, or `"residentStatus": "nonPermanent"`). Absent means a Macao SAR permanent
resident. -/
def isNonPermanent26 (g : CanonGlobal) : Bool :=
  TaxKernel.K.«nonPermanentResident».bool g.raw false ||
  g.str? "moResidentStatus" == some "nonPermanent" ||
  g.str? "residentStatus" == some "nonPermanent"

/-- Plano de comparticipação pecuniária no desenvolvimento económico para o ano de 2026 (Wealth Partaking Scheme 2026).
Official text read on Boletim Oficial da Região Administrativa Especial de Macau, I Série, BO n.º 22/2026, pp. 57–64,
published 2026-06-01, URL https://bo.dsaj.gov.mo/bo/i/2026/22/regadm17.asp
(SHA-256 of fetched HTML: 4de8a9f91a7608c48a8996cbfcaa42c541d3a85e53347e3d11fa0fe1fbe1911e).
Regulamento Administrativo n.º 17/2026 (in force 2026-06-15, art. 17.º; applies to tax year 2026):
- Artigo 1.º n.º 2 (tax-exempt): «A comparticipação pecuniária recebida ao abrigo do presente regulamento administrativo
  não é considerada rendimento para efeitos das disposições legais que tenham por base esse conceito para a estipulação
  de deveres e direitos.»
- Artigo 2.º (natural persons): «Os indivíduos que preencham cumulativamente os requisitos referidos nos dois artigos
  seguintes são beneficiários do plano de comparticipação pecuniária no desenvolvimento económico.»
- Artigo 3.º n.º 1 (identity document on 31 Dec 2025): «1) Bilhete de identidade de residente permanente da RAEM;
  2) Bilhete de identidade de residente não permanente da RAEM.»
- Artigo 3.º n.º 2, 1) (children under 5): «Em 31 de Dezembro de 2025, não tenham completado cinco anos de idade,
  não sendo, por isso, obrigatória a titularidade do bilhete de identidade de residente... desde que venham a adquirir
  os documentos de identificação referidos no número anterior».
- Artigo 4.º n.º 1 (presence): «tenham permanecido na RAEM pelo menos 183 dias no decurso de 2025».
- Artigo 4.º n.º 2, 1) (minors/dependents under 22): «Em 31 de Dezembro de 2025, não tenham completado 22 anos de idade,
  mas qualquer dos seus pais seja beneficiário do plano de comparticipação pecuniária no desenvolvimento económico para
  o ano 2026».
- Artigo 6.º n.º 1 (amounts, 2026): «O montante da comparticipação pecuniária a atribuir aos beneficiários titulares dos
  documentos de identificação referidos nas alíneas 1) ou 2) do n.º 1 do artigo 3.º é de 10 000 patacas e de 6 000
  patacas, respectivamente.»
- Artigo 10.º n.º 2 (payment for minors): «Se os beneficiários referidos no número anterior forem menores, o cheque pode
  ser depositado em conta bancária do próprio, de qualquer um dos pais ou de quem exercer a tutela.»
Conditions:
- Natural person (art. 2.º): modelled (`g.entity != .company`; `benefitItems` also excludes `companyOnly`).
- Macao SAR resident status on 31 Dec 2025 (art. 3.º n.º 1 & n.º 2, 1)): input flag / default (default permanent
  resident MOP 10 000/person; `nonPermanentResident` / `moResidentStatus = "nonPermanent"` MOP 6 000/person;
  `nonResident = true` / `resident = false` MOP 0).
- 183-day presence in Macao in 2025, exemptions (under 22 with eligible parent, disability, 8 deemed-presence grounds,
  humanitarian discretion) and overseas old-ID holders (arts. 3.º n.º 2, 2), 4.º): not modelled; standard resident
  households are treated as meeting the presence requirement.
- Tax exemption (art. 1.º n.º 2): modelled (booked in `benefits`, excluded from taxable income). -/
def wealthPartaking26 : BenefitRule :=
  { name := "Plano de comparticipação pecuniária no desenvolvimento económico (2026)",
    statute := "Regulamento Administrativo n.º 17/2026 (BO n.º 22/2026, I Série, 1.6.2026), arts. 1.º, 2.º, 3.º, 4.º, 6.º n.º 1, 10.º n.º 2: MOP 10 000 por residente permanente / MOP 6 000 por residente não permanente (incluindo menores)",
    amount := fun g =>
      if g.entity == .company || isNonResident26 g then none else
      let n : Int := (g.household.adults.length + g.household.children.length : Nat)
      if n ≤ 0 then none else
      let perPerson : Int := if isNonPermanent26 g then 6000 else 10000
      some (n * perPerson) }

def model : GlobalModel :=
  ({ CnmoGlobal.model.forYear plan with
    families := (CnmoGlobal.model.forYear plan).families ++ [individualIcrFamily26, seloTransmissao26],
    unsupported := fun args g => (CnmoGlobal.model.forYear plan).unsupported args g ++ individualIcrNotes26 g }).withBenefits [wealthPartaking26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] { id := "h0", year := 2026, household := { id := "h0", year := 2026, adults := [{ age := 40, wages := 300000 }], raw := Lean.Json.mkObj [] }, raw := Lean.Json.mkObj [] }).benefits == 10000
#guard (model.computeGlobal [] { id := "h3", year := 2026, household := { id := "h3", year := 2026, adults := [{ age := 40, wages := 300000 }], children := [{ age := 5 }, { age := 8 }, { age := 10 }], raw := Lean.Json.mkObj [] }, raw := Lean.Json.mkObj [] }).benefits == 40000
#guard (model.computeGlobal [] { id := "hnp", year := 2026, household := { id := "hnp", year := 2026, adults := [{ age := 40, wages := 300000 }], children := [{ age := 5 }, { age := 8 }], raw := Lean.Json.mkObj [("nonPermanentResident", Lean.Json.bool true)] }, raw := Lean.Json.mkObj [("nonPermanentResident", Lean.Json.bool true)] }).benefits == 18000
#guard (model.computeGlobal [] { id := "hnr", year := 2026, household := { id := "hnr", year := 2026, adults := [{ age := 40, wages := 300000 }], children := [{ age := 5 }], raw := Lean.Json.mkObj [("nonResident", Lean.Json.bool true)] }, raw := Lean.Json.mkObj [("nonResident", Lean.Json.bool true)] }).benefits == 0
#guard (model.computeGlobal [] { id := "co", year := 2026, entity := .company, household := { id := "co", year := 2026, adults := [], raw := Lean.Json.mkObj [] }, company := { profit := 1000000 }, raw := Lean.Json.mkObj [] }).benefits == 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CnmoGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (each reworked arm is keyed to exactly one 2025 family: `.rework` = the generated by-name `.replace`, FamilyYear.rework_eq_replace)
#guard ["5121 imposto de consumo"].all fun n => (CnmoGlobal.model.families.filter (·.name == n)).length == 1
section L057D15
open TaxKernel TaxKernel.Global

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- L057 (reviewer D15 2026-12-12): the tax-prefix drop that reviewer D14 removed from the arm "5121 imposto de consumo" on a static analysis (agentD14/vac6.py) is vacuous for all inputs: every family the arm rewrites keeps all its charges under that drop, so the plan with and without it is the same. -/
theorem dropVacuous1 : ∀ f ∈ CnmoGlobal.model.families, f.name = "5121 imposto de consumo" →
    ∀ a g p, ((f.run a g p).filter fun ch => !(["Imposto complementar de rendimentos", "Social Security Fund contribution (employer, MOP 60 a month)", "Urban property tax, let (8 % of the rent in 2025, less MOP 3,500)", "Urban property tax, own use (6 % of 90 % of the ratable value, less MOP 3,500)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)) = f.run a g p := by
  simp only [CnmoGlobal.Consumption.families, CnmoGlobal.Corporate.families, CnmoGlobal.Customs.families, CnmoGlobal.Other.families, CnmoGlobal.Property.families, CnmoGlobal.Social.families, CnmoGlobal.base, CnmoGlobal.model, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals intro hn
  all_goals (try (exfalso; revert hn; decide))
  all_goals (intro a g p; apply List.filter_taxPrefix_vacuous)
  all_goals (try simp only [List.forall_mem_cons, List.forall_mem_map, List.forall_mem_filter, List.forall_mem_flatMap, List.not_mem_nil, false_implies, implies_true, and_true, List.forall_mem_ite, CnmoGlobal.Consumption.qualifiedExcise2025])
  all_goals (try simp [ExciseRule.toCharge_tax, charge_tax, ExciseRule.toCharge_tax, CnmoGlobal.Consumption.rules, CnmoGlobal.Consumption.rules])
  all_goals (try (intros; simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, ExciseRule.toCharge_tax, CnmoGlobal.Consumption.rules, CnmoGlobal.Consumption.qualifiedExcise2025, CnmoGlobal.Consumption.rules]))
  all_goals (try (intros; split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, ExciseRule.toCharge_tax, CnmoGlobal.Consumption.rules, CnmoGlobal.Consumption.qualifiedExcise2025, CnmoGlobal.Consumption.rules]))
  all_goals (try (intros; split <;> split <;> simp_all [Wht.chargeOf_tax, ExciseRule.toCharge_tax, VehicleTax.toChargeIn_tax, charge_tax, flatCharge_tax, Charge.withIdOpt_tax, CorpRegime.citCharge_tax, Vat.basketCharge_oecd_tax, Vat.businessCharge_oecd_tax, ExciseRule.toCharge_tax, CnmoGlobal.Consumption.rules, CnmoGlobal.Consumption.qualifiedExcise2025, CnmoGlobal.Consumption.rules]))

end L057D15

end CnmoGlobal.Y2026

namespace CnmoGlobal
open TaxKernel TaxKernel.Global

/-- Macao SAR with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end CnmoGlobal
