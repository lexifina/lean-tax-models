import LvGlobal.Model
import TaxKernel.Global2
import LvGlobal.Y2026.PitLine
import LvGlobal.Y2026.Consumption

/-!
# Latvia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed (NTM 550) | Y2026/PitLine.lean, Y2026/Pit/ |
| PVN | unchanged; food 12 % from 1.7.2026 not separated | Y2026/Consumption.lean |
| excise | changed, dated 1.1 / 1.3.2026 | Y2026/Consumption.lean |
| UIN | unchanged | |
| others | unknown | |
-/

namespace LvGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 UIN (sadalītā peļņa)" =>
    .same "UIN likums 3. panta (1) 20 % and 4. panta (9) / 0,8 identical in the likumi.lv versions of 2025-07-01 and 2026-11-22; the law of 03.12.2025 adds from 1. 1. 2026 an optional 15 % rate (3. panta (5), 4.2 pants: distributed profit / 0,85) for companies whose members are only individuals, not applied (no input)"
  | "5111 PVN, 5121 akcīzes nodoklis" => .replace LvGlobal.Y2026.Consumption.families
  | "1200 Uzņēmumu ienākuma nodoklis, ko ietur no nerezidentiem (8)" =>
    .same "UIN likums 5. pants last amended by the law of 07.12.2023 (in force 1. 1. 2024); the law of 03.12.2025 (in force 1. 1. 2026) does not touch it (likumi.lv)"
  | "4100 Nekustamā īpašuma nodoklis (local rate input, framework pass)" =>
    .same "NĪN likums 3. pants frame (0,2-3 % set by the municipality) unchanged, latest version 10.04.2024 (likumi.lv); 3. panta (12) special value for rural land over 3 ha applies to tax years up to 2025 only (not modelled)"
  | "1100 Iedzīvotāju ienākuma nodoklis no kapitāla pieauguma" =>
    .same "likumi.lv IIN law in the version of 2026-11-22 vs 2025-07-01: art. 15 (5) still \"25,5 procentu apmera ... ienakumam no kapitala, tai skaita no kapitala pieauguma\"; the law of 03.12.2025 (in force 1.1.2026) only adds that the rate does not apply to the new art. 15 (5.1) dividends (6 %): capital g ..."
  | "1200 Iedzīvotāju ienākuma nodoklis, ko ietur no nerezidentiem (9)" =>
    .same "IIN likums 3. panta 3. daļa, 9. panta 1. daļa, 15. panta 2., 5., 8. daļa read in the likumi.lv versions of 2025-07-01 and 2026-11-22: the rules applied here unchanged; new 15. panta 5.1 daļa (law of 03.12.2025, from 1. 1. 2026): 6 % on dividends of a company that chose UIN 4.2, not applied (no input)"
  | "2200/3000 employer contributions" =>
    .same "TEDB SSC employers 2026: rate section identical to 2025."
  | "4400 Valsts nodeva (zemesgrāmata)" =>
    .same "PwC 30.6.2026: Land Register state fee on a sale 1.5-2 % of the deal value or the cadastral value, at most EUR 50,000 per property (2 % the general rate; the 1.5 % rate for related-party transfers was not modelled in 2025 either)."
  | "5200 Transportlīdzekļa ekspluatācijas nodoklis (F2)" => .same "TEDB 1102 version of 1.1.2026: the same EUR amounts (text reworded only)"
  | _ => .unknown

/-- UIN 4.2 (law of 03.12.2025, from 1. 1. 2026): optional 15 % CIT (3. panta (5), / 0,85) and 6 % IIN on the dividends (IIN 15. panta 5.1 daļa); the input does not say whether a company chose it. -/
def opt42 (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.dividendsPaid > 0 then
    ["1200 UIN: the optional 15 % rate of 3. panta (5), 4.2 pants (from 1. 1. 2026, companies whose members are only individuals: distributed profit / 0,85, dividends then 6 % IIN, 15. panta 5.1 daļa) is not applied: the general 20 % (/ 0,8) is charged"]
  else []

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "IIN likums current text (in force 1. 1. 2026, likumi.lv read 21. 11. 2026): pārejas noteikumi 197. punkts 2) monthly non-taxable minimum 550 euro (2025: 510), 15. panta 2. daļa 25,5 / 33 % unchanged; 1.x copy LvGlobal/Y2026/Pit; IIN13(1)(1)(a)/(1.2)read:qualifiedminor250euro/monthtooneparent,annualsum; PN197minimum550appliedtobothadultwithholdingbranches. VSAOImaximum/rates,familybenefit,solidaritytaxretained2025values,carriedforward,2026unverified; eligibilityandroundingqualificationsremain",
    families := familyYear,
    absent := [{ oecd := .other, why := "TEDB lists the same other direct and other indirect taxes on 2026-07-01 as on 2025-07-01 (none added or removed; taxIds 4447, 4542, 6825, 406, 412, 416, 789, 1081, 1102), so the 2025 heading-6000 ..." }, { oecd := .wealth, why := "likums 'Par nodokļiem un nodevām' 8. pants (closed list of 16 state taxes) with 2. panta (4) and 3. panta (1) (system = state taxes, state and municipal fees, EU taxes): \"obligātus maksājumus, kuri atbilst šā likuma 1.pantā minētajiem terminiem \"nodoklis\" vai \"pašvaldības nodeva\", bet kuri nav paredzēti šajā likumā, ... piemērošana nav pieļaujama\" (likumi.lv 'Par nodokļiem un nodevām' versions 2025-07-01 and in force 2026-11-22 (lv_nn.html): art. 8 list identical; A, 2026)" },
               { oecd := .estate, why := "likums 'Par nodokļiem un nodevām' 8. pants (closed list of 16 state taxes) with 2. panta (4) and 3. panta (1) (system = state taxes, state and municipal fees, EU taxes): \"obligātus maksājumus, kuri atbilst šā likuma 1.pantā minētajiem terminiem \"nodoklis\" vai \"pašvaldības nodeva\", bet kuri nav paredzēti šajā likumā, ... piemērošana nav pieļaujama\" (likumi.lv 'Par nodokļiem un nodevām' versions 2025-07-01 and in force 2026-11-22 (lv_nn.html): art. 8 list identical; A, 2026)" }],
    notes := ["Latvia 2026: kernel 2.10.0 dated model; family statuses in LvGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => LvGlobal.F2Vehicles9.notes26 g ++ LvGlobal.Y2026.Consumption.unsupported args g ++ LvGlobal.Property.lfw4100P0.unknown g ++ LvGlobal.Corporate.unsupported args g ++ opt42 g }

def model : GlobalModel := LvGlobal.model.forYear plan

#guard (LvGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end LvGlobal.Y2026

namespace LvGlobal
open TaxKernel TaxKernel.Global

/-- Latvia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end LvGlobal
