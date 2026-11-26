import LtGlobal.Model
import TaxKernel.Global2
import TaxKernel.Global2.MultiYear
import LtGlobal.Y2026.PitLine
import LtGlobal.Y2026.Consumption
import LtGlobal.Y2026.Corporate
import LtGlobal.Y2026.Capital

/-!
# Lithuania: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed (three rates) | Y2026/PitLine.lean |
| PVM | changed 1.1.2026 (12 % hotels/transport, books 5 %; B) | Y2026/Consumption.lean |
| excise | changed (TEDB 1.7.2026) | Y2026/Consumption.lean |
| CIT | 17 % (A/B) | Y2026/Corporate.lean |
| 1100 gains | changed 1.1.2026 (15/20/25/32 % on gains, lower bound) | Y2026/Capital.lean |
| others | unknown | |
-/

namespace LtGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Pridėtinės vertės mokestis" => .replace LtGlobal.Y2026.Consumption.families
  | "1200 Pelno mokestis" => .replace LtGlobal.Y2026.Corporate.families
  | "1200 withholding on payments abroad (6)" =>
    .replace (LtGlobal.Y2026.Corporate.whtFamilies.take 1)
  | "1200 Pelno mokestis prie šaltinio (paslaugos) (8)" =>
    .replace (LtGlobal.Y2026.Corporate.whtFamilies.drop 1)
  | "2200/3000 employer contributions" =>
    .same "Sodra 2026 employer rates unchanged: unemployment 1,31 %, accident 0,14 %, Guarantee Fund 0,16 %, Long-term Employment Fund 0,16 % (sodra.lt 2026 rates page, copy of 2026-11-11; lt 10-13)"
  | "1100 GPM nuo turto pardavimo pajamų" => .replace LtGlobal.Y2026.Capital.families
  | "4300 Paveldimo turto mokestis" =>
    .same "Inheritance tax 5 % up to EUR 150 000 of taxable value, 10 % above; spouse, children, parents, grandparents, grandchildren, siblings exempt; EUR 3 000 untaxed; no gift tax (PwC 1.10.2026) = the 2025 model."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "GPMĮ 6 str. 2026: 20 / 25 / 32 % at 36 and 60 VDU (83 237,40 / 138 729 EUR; TEDB PIT LT 2026 and the 1.x y2026 from PwC/KPMG 2026, secondary); NPD 747, MMA 1 153 (1.x); 1.x line with the year forced to 2026; child benefits and the individual-activity regime 2026 not modelled",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB 2026-07-01 lists the same other direct and other indirect taxes as on 2025-07-01 (taxIds 379, 387, 663, 867, 1521, 1581, 5740, 384, 385, 661, 5519; none added), none of them heading 6000: sti ..." }, { oecd := .transactions, why := "No real-estate transfer tax or stamp duty; only state and notary fees (PwC corporate other taxes 1.10.2026: \"There are no stamp duties applied in Lithuania\")." }, { oecd := .wealth, why := "\"There are no net wealth/worth taxes in Lithuania\" (PwC individual other taxes 1.10.2026)." }],
    notes := ["Lithuania 2026: kernel 2.10.0 dated model; family statuses in LtGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => LtGlobal.Consumption.unsupported args g ++ LtGlobal.Corporate.unsupported args g ++ LtGlobal.Social.unsupported args g ++ LtGlobal.Y2026.Capital.unsupported args g }

def model : GlobalModel := LtGlobal.model.forYear plan

#guard (LtGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end LtGlobal.Y2026

namespace LtGlobal
open TaxKernel TaxKernel.Global

/-- Lithuania with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end LtGlobal
