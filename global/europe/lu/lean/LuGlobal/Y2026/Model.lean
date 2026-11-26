import LuGlobal.Model
import LuGlobal.Y2026.Excise
import TaxKernel.Global2
import LuGlobal.Y2026.Social
import LuGlobal.Y2026.PitLine
import LuGlobal.Y2026.Capital

/-!
# Luxembourg: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| TVA | unchanged | filter |
| excise | C (changed, not separable) | |
| IRC | unchanged | |
| PIT | C (barème identical per TEDB; indexed social amounts 2026 not read) | |
| others | unknown | |
-/

namespace LuGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed incomplete. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((LuGlobal.model0.families.filter fun f => ["5111 Taxe sur la valeur ajoutée"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => (["Excise duty on"].any fun t => ch.tax.startsWith t) && !(LuGlobal.Y2026.Excise.names26.contains ch.tax)).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: carried forward, 2026 unverified"

set_option linter.unusedVariables false in
def carriedRaw (j : Lean.Json) : Lean.Json :=
  match Lean.Json.parse ((j.compress.replace "\"year\":2026" "\"year\":2025").replace "\"date\":\"2026-" "\"date\":\"2025-") with
  | .ok r => r
  | .error _ => j
def carriedInput (g : CanonGlobal) : CanonGlobal :=
  { g with year := 2025, raw := carriedRaw g.raw, household := { g.household with year := 2025, raw := carriedRaw g.household.raw } }
def carriedExcise : Family :=
  { name := "5121 carried forward entries", covers := [.excise],
    run := fun a g p =>
      ((LuGlobal.model0.families.flatMap fun f => f.run a (carriedInput g) p).filter fun ch => ch.oecd == .excise && ["Excise duty on ethyl alcohol", "Excise duty on gas oil used as heating fuel (non-business use)"].contains ch.tax).map fun ch =>
        { ch with statute := ch.statute ++ "; carried forward, 2026 unverified" } }

def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Impôt sur le revenu des collectivités" =>
    .same "LIR art. 174: IRC 16 % (14 % to 175 000); TEDB CIT LU situation 2026: rate section identical to 2025"
  | "5111 Taxe sur la valeur ajoutée" =>
    .replace (LuGlobal.Y2026.Excise.families ++ [carriedExcise])
  | "2200/3000 employer contributions" => .replace LuGlobal.Y2026.Social.families
  | "1200 Retenue à la source (revenus de capitaux) (8)" =>
    .same "L.I.R. arts. 146, 148, 152 (15 % on dividends): none of the L.I.R.-amending laws of 1.7.2025-22.11.2026 touches them (Legilux SPARQL list and JO PDFs read)"
  | "5200 Taxe sur les véhicules routiers" => .same "loi modifiée du 22.12.2006 arts. 35-46 and RGD du 22.12.2006: Legilux SPARQL jolux:modifies lists no act amending the loi after 15.12.2020 or the RGD after 21.12.2012; the budget laws of 20.12.2024 and 19.12.2025 read, none touches them (research entry 6)"
  | "1100 gains stacked on the 1.x income tax (10; art. 99ter / 100, 14; dated by the sale, one global rate, 17, kernel 2.7.0)" => .replace LuGlobal.Y2026.Capital.families
  | "4400 Droits d'enregistrement et de transcription (immeubles)" =>
    .same "sale of Luxembourg real estate: proportional registration duty incl. transcription 7 % (+3 % city surtax in Luxembourg City) (PwC corporate other taxes 31.7.2026) = 2025 model (7 %)."
  | "4300 Droits de succession (2025)" => .same "AED current2026 tariff; Loi1817 art24 exemption1250 and half-excess ceiling; Loi13juin1984 art10(2e), Loi1aout2001 art25 whole-share surcharge independently read26Nov2026"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "CCSS taux de cotisation 2026 (official table): pension 17 % (insured 8,5 %, self-employed 17 %; 2025: 16 %), soins 5,60 %, espèces 0,50 %, dépendance 1,40 % unchanged; maximum cotisable / SSM / nombre indice 13 518,68 / 2 703,74 / 968,04 from 1.1.2026 and 13 856,63 / 2 771,33 / 992,24 from 1.6.2026; the amending law of CSS art. 238 not read; barème identical (TEDB PIT 2026, secondary) and no L.I.R.-amending law of 1.7.2025-22.11.2026 touches the barème or the credits (screen: only art. 99bis al. 1a, 102 (6), 132 (3)); CIS/CIP/CII, CIM, CISSM amounts and the art. 272 allocation amounts carried from 2025; CI-CO2 216 euros and coefficient 0,0054 from L.I.R. arts. 152ter(2), 154quater(2), 154quinquies(2), official ACD coordinated text 1.1.2026 updated 8.5.2026. 1.x copy LuGlobal/Y2026/Pit (copy check diff=0 for 2022-2025 incl. --euromod, --eurostat)",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"Wealth taxes have been abolished from 1 January 2006 for individuals\" (PwC individual other taxes 3.8.2026)." }],
    notes := ["Luxembourg 2026: kernel 2.10.0 dated model; family statuses in LuGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => LuGlobal.Consumption.unsupported args g ++ droppedNotes args g ++ LuGlobal.Y2026.Social.unsupported args g ++ LuGlobal.Other.vrNotes [] g ++ LuGlobal.Y2026.Capital.unsupported26 args g ++ LuGlobal.Corporate.companyContributionNotes g }

def model : GlobalModel := LuGlobal.Cover.wrapModel 2026 (LuGlobal.model0.forYear plan)

#guard (LuGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end LuGlobal.Y2026

namespace LuGlobal
open TaxKernel TaxKernel.Global

/-- Luxembourg with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end LuGlobal
