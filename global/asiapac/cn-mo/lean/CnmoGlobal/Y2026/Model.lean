import CnmoGlobal.Model

/-!
# Macao SAR: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete) |
| 5121 imposto de consumo | same: DSAJ annotated Lei 4/99/M, no change after Lei 9/2015 and 8/2008 |
| 1200 ICR | unknown: income of 2026 set by the 2027 budget law, not published |
| all other families | unknown (incomplete) |
-/

namespace CnmoGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CnmoGlobal.model.families.filter fun f => ["5121 imposto de consumo"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Imposto complementar de rendimentos", "Social Security Fund contribution (employer, MOP 60 a month)", "Urban property tax, let (8 % of the rent in 2025, less MOP 3,500)", "Urban property tax, own use (6 % of 90 % of the ratable value, less MOP 3,500)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 imposto de consumo" => .replace ((CnmoGlobal.model.families.filter (·.name == "5121 imposto de consumo")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Imposto complementar de rendimentos", "Social Security Fund contribution (employer, MOP 60 a month)", "Urban property tax, let (8 % of the rent in 2025, less MOP 3,500)", "Urban property tax, own use (6 % of 90 % of the ratable value, less MOP 3,500)", "Customs import duty (applied tariff, WTO IDB 2025)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: DSAJ annotated Lei n.º 4/99/M (fetched 22.11.2026, notes to Lei n.º 24/2024) lists Group III amendments only to Lei n.º 9/2015 and Group II to Lei n.º 8/2008; Orçamento de 2026 (Lei n.º 13/2025) has no consumption-tax clause" } })
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB applied tariff notified for 2026 (HS 2022, member C446) read --year 2026 (cache customs/cache/idb/C446_2026, 74 requests) for the 22 HS6 of customs/packs/cn-mo.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C446): ..."
  | "2200 Social Security Fund contribution (employer MOP 60 a month)" =>
    .same "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. PwC: social security fund contribution MOP 90 a month per resident employee, employer two-thirds (MOP 60)."
  | "4100 Contribuição Predial Urbana (2025)" =>
    .same "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. Lei 13/2025 art. 21: rate on let buildings reduced to 8 % for 2026"
  | "1100 imposto profissional (employees)" => .same "PwC WWTS Macau SAR (Taxes on personal income, 2026; Significant developments): MOP 144,000, 25 % deduction, 30 % reduction of the tax on 2026 income (model quality sweep, 1 Dec 2026)"
  | "2100 Social Security Fund contribution (employee MOP 30 a month)" => .same "as the employer's MOP 60: MOP 90 a month, one third the employee's (PwC WWTS Macau SAR, Individual - Other taxes)"
  | "1200 imposto complementar de rendimentos" => .same "carried forward, 2026 unverified (Y26, 2026-11-26): the 2025 rule is applied on the 2026 key; no 2026 source was read"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "The 2025 budget concessions were the same (PwC 9.6.2025: 144,000 / 198,000, 30 %, 60 % refund of the 2023 tax up to 14,000). The 2025 model has only a stub PIT line: both years need the same parameters (for 2026).",
    families := familyYear,
    absent := [{ oecd := .vat, why := "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026." }, { oecd := .payroll, why := "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026." }, { oecd := .wealth, why := "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. PwC individual other taxes: \"There are no net wealth/worth taxes in Macau SAR.\"" }, { oecd := .estate, why := "Lei n.o 13/2025 (Orcamento de 2026, signed 19.12.2025) read; PwC Macau SAR pages reviewed 2 June 2026. PwC individual other taxes: \"There are no inheritance, estate, or gift taxes in Macau SAR.\"" }],
    notes := ["Macao SAR 2026: kernel 2.10.0 dated model; family statuses in CnmoGlobal/Y2026/Model.lean"],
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

def seloTransmissao26 : Family :=
  { name := "4400 Imposto do selo sobre transmissões de bens imóveis", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let exempt := g.entity != .company && p.kind == .home && p.firstHome && !p.nonResident
        let duty := if exempt then moSeloBands v - moSeloBands (min v 6000000) else moSeloBands v
        let due := duty + divR .down (5 * duty) 100 + moSeloEscritura v (exempt && duty == 0)
        if due ≤ 0 then none else
        some (flatCharge .transactions (if exempt then "Imposto do selo, transmissão de imóvel (first 6 000 000 exempt, 2026)" else "Imposto do selo, transmissão de imóvel (1 / 2 / 3 %, plus 5 %)") due
          (event := s!"purchase {i + 1}") (base := v)
          (statute := "Tabela Geral do Imposto do Selo (Lei n.º 17/88/M) artigo 42: 1 % to 2 000 000, 2 % to 4 000 000, 3 % above, plus 5 % of the duty (artigo 15) and 5‰ on the deed (artigo 13); Lei n.º 13/2025 artigo 12: first 6 000 000 exempt for a resident's first exempted dwelling in 2026")) }

#guard ((seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 8000000 }] } []).map (·.due)) == [229000]
#guard ((seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 8000000, firstHome := true }] } []).map (·.due)) == [103000]
#guard ((seloTransmissao26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 5000000, firstHome := true }] } []).map (·.due)) == [12500]

def model : GlobalModel :=
  { CnmoGlobal.model.forYear plan with
    families := (CnmoGlobal.model.forYear plan).families ++ [individualIcrFamily26, seloTransmissao26],
    unsupported := fun args g => (CnmoGlobal.model.forYear plan).unsupported args g ++ individualIcrNotes26 g }

#guard (CnmoGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CnmoGlobal.Y2026

namespace CnmoGlobal
open TaxKernel TaxKernel.Global

/-- Macao SAR with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end CnmoGlobal
