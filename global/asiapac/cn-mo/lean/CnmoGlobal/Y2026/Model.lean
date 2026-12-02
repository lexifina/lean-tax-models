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

def model : GlobalModel :=
  { CnmoGlobal.model.forYear plan with
    families := (CnmoGlobal.model.forYear plan).families ++ [individualIcrFamily26],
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
