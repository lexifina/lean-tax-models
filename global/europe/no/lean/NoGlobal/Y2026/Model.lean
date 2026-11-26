import NoGlobal.Model
import NoGlobal.Y2026.Engangs
import NoGlobal.Y2026.Vehicles
import NoGlobal.Y2026.Wealth
import NoGlobal.Y2026.Consumption
import NoGlobal.Y2026.PitLine

/-!
# Norway: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT | changed | trinnskatt, fellesskatt 8,25 %, personfradrag, minstefradrag maxima, trygdeavgift 2026; § 6-4, § 6-5 at 2025 values |
| MVA, selskapsskatt, aksjegevinst, AGA, dokumentavgift | unchanged | Stortingsvedtak 2026 |
| 4200 formuesskatt | changed (Y2026/Wealth.lean) | skattevedtak 2026 §§ 2-1, 2-3 |
| kildeskatt, trafikkforsikringsavgift (only group a transcribed), engangsavgift (vrakpant 2026 not read) | unknown | |
-/

namespace NoGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5121 Særavgifter (alkohol, tobakk, veibruksavgift)" => .replace [NoGlobal.Y2026.Consumption.saerF26]
  | "5111 Merverdiavgift" =>
    .same "Stortingsvedtak om merverdiavgift 2026 §§ 2-4: 25 / 15 / 12 pst., as in 2025."
  | "1200 Inntektsskatt for selskaper (skatt til staten)" =>
    .same "Skattevedtak 2026 § 3-3: 'skatt til staten med 22 pst. av inntekten' (read); Skattevedtak 2026 § 3-3: \"svarer skatt til staten med 22 pst. av inntekten\"."
  | "1100 Gevinst på aksjer (oppjustert 1,72 x 22 %)" =>
    .same "Skattevedtak 2026 keeps 22 % on alminnelig inntekt (§ 3-3 companies; fellesskatt for persons 8,25 % within the 22 % total). Oppjusteringsfaktor 1,72 is in skatteloven § 10-31, not re-read for 2026."
  | "3000 Finansskatt på lønn" => .replace []
  | "2200/3000 employer contributions" =>
    .same "Stortingsvedtak om avgifter til folketrygden 2026 § 3: Sone I 14,1 pst."
  | "4400 Dokumentavgift" =>
    .same "Stortingsvedtak om dokumentavgift 2026: 2,5 pst., minst kr 250."
  | "4200 Formuesskatt (stat 0,475/0,575 %, kommune 0,525 %)" => .replace NoGlobal.Y2026.Wealth.families
  | "1200 Kildeskatt (8)" =>
    .same "skattevedtak for 2026 (FOR-2025-12-18-2747) § 3-5 dividends 25 pst., §§ 10-80/10-81 interest and royalties 15 pst., § 3-6 artists 15 pst. (no 4)"
  | "5200 Trafikkforsikringsavgift (11)" =>
    .replace NoGlobal.Y2026.Vehicles.families
  | "5200 Engangsavgift på motorvogner (11)" =>
    .replace NoGlobal.Y2026.Engangs.families
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => pitLine26 args c.raw) "Skattevedtak 2026 (FOR-2025-12-18-2747) §§ 3-1, 3-2, 6-1, 6-3 and trygdeavgift vedtak FOR-2025-12-18-2748 §§ 6-8 (pit, errata); 1.x copy NoGlobal/Y2026/Pit (yp2026); kommune/fylke split of the 13,75 % local share assumed (fylke 2,65 %), § 6-4, § 6-5, barnetrygd, minstefradrag rates at 2025 values, so B",
    families := familyYear,
    absent := [{ oecd := .other, why := "PwC Norway 3.9.2026 / 25.6.2026 list for 2026 the same taxes as before (wealth tax split 0.35 % municipal + 0.65 % state, property tax, 2.5 % document duty, excise items): no tax of heading 6000" }, { oecd := .estate, why := "Arveavgift not levied in 2026: arveavgiftsloven repealed for gifts and inheritances from 1.1.2014 (lov 13. des. 2013 nr. 110); no arveavgift vedtak among the 2026 Stortingsvedtak on Lovdata" }],
    notes := ["Norway 2026: kernel 2.10.0 dated model; family statuses in NoGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => NoGlobal.Consumption.unsupported args g ++ NoGlobal.Capital.unsupported args g ++ NoGlobal.Corporate.unsupported args g ++ NoGlobal.Social.unsupported args g ++ NoGlobal.Property.unsupported args g ++ NoGlobal.Y2026.Wealth.unsupported g ++ (NoGlobal.Y2026.Vehicles.notes26 g) ++ (NoGlobal.Y2026.Engangs.notes26 g) }

def model : GlobalModel := NoGlobal.Cover.wrapModel 2026 (NoGlobal.model0.forYear plan)

#guard (NoGlobal.model0.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end NoGlobal.Y2026

namespace NoGlobal
open TaxKernel TaxKernel.Global

/-- Norway with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end NoGlobal
