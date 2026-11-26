import IsGlobal.Model
import TaxKernel.Global2
import IsGlobal.Y2026.PitLine
import IsGlobal.Y2026.Other
import IsGlobal.Y2026.Wealth
import IsGlobal.Y2026.Alcohol

/-!
# IS: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed (Stjórnarráðið 2026 + lagasafn 158a, A; útsvar Rvk, levies, barnabætur 2027 C) | Y2026/PitLine.lean, Y2026/Pit/ |
| capital gains | unchanged (22 %, lagasafn 158a) | same |
| VSK | unchanged | same |
| others | unknown | |
-/

namespace IsGlobal.Y2026
open TaxKernel TaxKernel.Global


/-- Selectedread2026 alcohol charge with the unchanged VAT family. -/
def vatAndAlcohol26 : Family :=
  { IsGlobal.Consumption.families.headD { name := "5111 VAT", covers := [.vat, .excise], run := fun _ _ _ => [] } with
    run := fun a g p =>
      ((IsGlobal.Consumption.families.headD { name := "5111 VAT", covers := [], run := fun _ _ _ => [] }).run a g p).map
        (fun ch => { ch with statute := ch.statute ++ "; VSK24/11 unchanged2026, existingreadauthorityevidence retained" }) ++
      IsGlobal.Y2026.AlcoholRead.charges g }

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Virðisaukaskattur" =>
    .replace [vatAndAlcohol26]
  | "1100 Fjármagnstekjuskattur af söluhagnaði" =>
    .same "lagasafn 158a (in force 2026) lög 90/2003 66. gr. 3. mgr.: 'skal vera 22% af þeim tekjum' (A); the two-year residential exemption not re-read"
  | "5200 Bifreiðagjald (13)" => .replace IsGlobal.Y2026.Other.families
  | "4300 Erfðafjárskattur" => .replace IsGlobal.Y2026.Wealth.families
  | "1200 Tekjuskattur lögaðila" =>
    .same "lög 90/2003 útgáfa 158a (1.10.2026) vs útgáfa 156b (1.9.2025), article diff (is 3): 71. gr. 1. mgr. still 20 % for hlutafélög and einkahlutafélög; only names in the exempt list changed"
  | "1200 Tekjuskattur aðila með takmarkaða skattskyldu (afdráttur) (9)" =>
    .same "lög 90/2003 útgáfa 158a (1.10.2026) vs útgáfa 156b (1.9.2025), article diff (is 4): 70. gr. 3., 6., 7. and 8. tölul. unchanged; the 70. gr. 5. tölul. a rent share (25 %, L. 103/2025, 3. gr.) is outside the modelled payments"
  | "4400 Stimpilgjald (real estate)" =>
    .same "lög 138/2013 útgáfa 157b (20.4.2026): 5. gr. 0,8 % individuals, 1,6 % legal persons, half for a first home; L. 11/2026 changed only an agency name in 4. gr. (is 8)"
  | "5121 Vörugjald og kolefnisgjald á eldsneyti (F1)" => .replace [IsGlobal.F1Excise2.family26]
  | "5200 Kílómetragjald (K3)" => .replace [IsGlobal.K3Km6.family26]
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Stjórnarráðið 'Skattabreytingar á árinu 2026' (23.12.2025): thresholds 5.977.470 / 16.781.397, persónuafsláttur 869.898, rates and average útsvar 14,94 % unchanged; lagasafn 158a lög 90/2003: rent exemption 25 % (66. gr. 3. mgr., L. 103/2025, 2. gr.), spouses' band transfer (66. gr. 1. mgr. 4. tölul.) and 67. gr. A 2. mgr. credit against capital income tax removed (L. 99/2025, 30.-31. gr.); Reykjavík útsvar, levies and barnabætur of the 2027 assessment kept",
    families := familyYear,
    absent := [{ oecd := .wealth, why := "\"There are currently no net wealth/worth taxes in Iceland\" (PwC 22.6.2026)." }],
    notes := ["IS 2026: kernel 2.10.0 dated model; family statuses in IsGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => (if g.consumption.any (fun z => z.good == .beer || z.good == .wine || z.good == .spirits) then ["IS alcohol2026 amounts/Jan1start readSkatturinn411; actualIsland.is Regulation505arts1-4/8/11-12/15 read414: domesticrelease/importclearance, fermented<=15%wine/otheralcohol, certifiedexemptions andVATinclusion. Missingwineclass uncomputed; representativeHSclass/moneyfloor/lateramendmentsqualified"] else []) ++ IsGlobal.K3Km6.notes26 g ++ IsGlobal.F1Excise2.notes26 g ++ ((IsGlobal.Other.unsupported args g).filter fun t => t.startsWith "5200 bifreiðagjald") ++ IsGlobal.Y2026.Other.notes26 g }

def model : GlobalModel := IsGlobal.model.forYear plan

#guard IsGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end IsGlobal.Y2026

namespace IsGlobal
open TaxKernel TaxKernel.Global

/-- IS with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end IsGlobal
