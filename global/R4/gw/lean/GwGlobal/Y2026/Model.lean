import GwGlobal.Model
import GwGlobal.Y2026.Oge2026
import GwGlobal.Y2026.Ci2026

/-!
# GW: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| 5123 customs import duties | same: WTO IDB applied tariff notified for 2026 (HS 2022, member C624) read --year 2026 (cache customs/ |
-/

namespace GwGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((GwGlobal.model.families.filter fun f => ["5123 customs import duties"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Imposto sobre o Valor Acrescentado (IVA)"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (incomplete)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5123 customs import duties" => .replace ((GwGlobal.model.families.filter (·.name == "5123 customs import duties")).map fun f =>
      { f with run := fun a g p => ((f.run a g p).filter fun ch => !(["Imposto sobre o Valor Acrescentado (IVA)"].any fun t => ch.tax.startsWith t)).map fun ch => { ch with statute := ch.statute ++ "; 2026: WTO IDB applied tariff notified for 2026 (HS 2022, member C624) read --year 2026 (cache customs/cache/idb/C624_2026, 73 requests) for the 22 HS6 of customs/packs/gw.json and compared row by row with the 2025 notification the model uses (research_r/cmp_all_r6.py C624): 50 ..." } })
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
    notes := ["GW 2026: kernel 2.10.0 dated model; family statuses in GwGlobal/Y2026/Model.lean"],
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

#guard ((cpu26.run [] { id := "h", household := { id := "h" }, assets := [{ kind := .home, value := 30000000, annualValue := 1000000 }] } []).map (·.due)) == [60000]

def model : GlobalModel :=
  { GwGlobal.model.forYear plan with
    families := (GwGlobal.model.forYear plan).families ++ [sisa26, cpu26],
    unsupported := fun args g => (GwGlobal.model.forYear plan).unsupported args g ++ cpuNotes26 g }

#guard (GwGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end GwGlobal.Y2026

namespace GwGlobal
open TaxKernel TaxKernel.Global

/-- GW with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end GwGlobal
