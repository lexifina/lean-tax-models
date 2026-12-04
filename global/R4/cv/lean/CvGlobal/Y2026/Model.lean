import CvGlobal.Model
import CvGlobal.Y2026.Corp

/-!
# CV: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)


social-family correction generated.

| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C132) read --year 2026 (cache customs/ |
-/

namespace CvGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((CvGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Retenção na fonte sobre não residentes sem estabelecimento estável", "Imposto sobre o Rendimento das Pessoas Coletivas (IRPC)", "INPS employer contribution (16 %)", "Imposto sobre o Valor Acrescentado (IVA)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .replace ((CvGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Retenção na fonte sobre não residentes sem estabelecimento estável", "Imposto sobre o Rendimento das Pessoas Coletivas (IRPC)", "INPS employer contribution (16 %)", "Imposto sobre o Valor Acrescentado (IVA)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ (if (["Imposto Único sobre o Património (IUP) on onerous transfers of immovable property (3 %, on the acquirer)"].any fun t => ch.tax.startsWith t) then "; 2026: carried forward, 2026 unverified (Y26, 2026-11-26)" else "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C132) read --year 2026 (cache customs/cache/idb/C132_2026, 73 requests) for the 22 HS6 of customs/packs/cv.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C132): 50 ...") } })
  | "5111 Imposto sobre o Valor Acrescentado (IVA)" =>
    .same "PwC Cabo Verde (Last reviewed 29.5.2026) corporate other taxes: VAT standard rate 15 %; electricity and water to private consumers 8 %."
  | "2200 INPS employer contribution (16 %)" =>
    .same "Portaria Conjunta 28/2024 arts. 2(1)(b), 5: employer 16.0% of gross contributory remuneration; effective 17 July 2024 without annual expiry. Ordinary regime; article 2(2) exceptions not computed. Official held PDF and conditions: OE2026 read: no amendment to this contribution."
  | "1200 Imposto sobre o Rendimento das Pessoas Coletivas (IRPC)" =>
    .replace CvGlobal.Y2026.Corp.corpFamilies
  | "4400 Imposto Único sobre o Património (IUP) on onerous transfers of immovable property (3 %, on the acquirer)" =>
    .replace CvGlobal.Y2026.Corp.transferFamilies
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "PwC Cabo Verde (Last reviewed 29.5.2026) individual taxes on personal income: 16.5 % to CVE 960,000, 23.1 % to 1,800,000, 27.5 % above, exemption CVE 220,000 (= sched, minimoExistencia of the 2025 model); employee INPS 8.5 % (corporate other taxes); SB 2026 tax measures listed by PwC touch CIT, cigarettes and property only (property reform: IUP on gains of individuals repealed, outside this PIT).",
    families := familyYear,
    absent := [],
    notes := ["CV 2026: kernel 2.10.0 dated model; family statuses in CvGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => [] ++ droppedNotes args g ++ (CvGlobal.Y2026.Corp.unsupported26 g) }

/-- Código do IRPS (Lei n.º 78/VIII/2014 as republished by Lei n.º 116/IX/2021) art. 17.º (1) (c): gains on the
sale of shares and other securities are category E; art. 41.º: category E «é tributado pelo seu valor bruto, sem
qualquer dedução, mediante taxa liberatória»; art. 42.º (1) (d): the gains are taxable «em função do valor de
alienação ... o valor da respectiva contraprestação»; art. 51.º a): 1 % withheld, final (art. 73.º). A `disposals[]`
record of shares or bonds bears 1 % of its proceeds; a bare household `capitalGains` figure states no sale price and
is not charged. -/
def shareSales26 : Family :=
  { name := "1100 IRPS categoria E: alienação de partes sociais (1 %)", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.disposals.zipIdx.filterMap fun (d, i) =>
        if !(d.kind.isShares || d.kind == .bonds) || d.proceeds ≤ 0 then none else
        some (charge .pit "IRPS categoria E: alienação de partes sociais (1 % do valor de alienação)" d.proceeds id
          (fun v => divR .down v 100) (event := s!"disposal {i + 1}") (level := .central)
          (statute := "Código do IRPS arts. 17.º (1) (c), 41.º, 42.º (1) (d), 51.º a), 73.º")) }

/-- Decreto-Lei n.º 48/2009 (B.O. I Série n.º 44, 23 Nov 2009) arts. 4.º, 17.º, 27.º(1), 30.º;
INPS Obrigações (19.5 %) and February 2026 contribution table (minimum declared monthly base CVE 17,000,
CVE 3,315/month, CVE 39,780/year). Booked under OECD heading 2300 (self-employed social security).
Higher declared monthly base via `adults[].cvInpsMonthlyBase`; `cvRempe: true` excludes the ordinary regime. -/
def seInps26 : Family :=
  { name := "2300 INPS trabalhador por conta própria (19.5 %)", covers := [.sscSelf],
    run := fun _ g _ =>
      if g.entity == .company || (g.household.bool? "cvRempe").getD false then [] else
      let raws := (arrField g.household.raw "adults").toList
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        let m := max 17000 (intField (raws.getD i Lean.Json.null) "cvInpsMonthlyBase")
        let due := 12 * divR .halfUp (1950 * m) BP
        some (flatCharge .sscSelf "INPS trabalhador por conta própria (19.5 %)" due
          (event := s!"adult {i + 1}") (level := .social) (base := 12 * m)
          (statute := "Decreto-Lei n.º 48/2009 arts. 4.º, 17.º, 27.º(1), 30.º; INPS Obrigações (19.5 %) e tabela fevereiro 2026 (base mínima CVE 17.000/mês)")) }

def model : GlobalModel :=
  { CvGlobal.model.forYear plan with families := (CvGlobal.model.forYear plan).families ++ [shareSales26, seInps26] }

#guard (CvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CvGlobal.Y2026

namespace CvGlobal
open TaxKernel TaxKernel.Global

/-- CV with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end CvGlobal
