import TnGlobal.Model
import TnGlobal.Y2026.Wealth
import TnGlobal.Y2026.Social
import TnGlobal.Y2026.Forfait
import TnGlobal.Y2026.Req79Forfait44Ter

/-!
# Tunisia: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged |
| 4200 wealth tax | changed: real and movable property, 0,5 % / 1 % (LF 2026 art. 88) | `Y2026.Wealth` |
| other families | unknown |
-/

namespace TnGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "4200 impôt sur la fortune immobilière" => .replace TnGlobal.Y2026.wealthFamilies26
  | "5111 TVA" =>
    .same "TVA art. 7 rates (19/13/7 %) and Law 88-62 basket excise rates not touched by LF 2026 (Loi 2025-17 du 12.12.2025, JORT 148), which amends TVA arts. 13 bis, 13 ter, 18 II ter, tableau A I, tableau B n° 18 quinquies and excise only on vehicles/project equipment (arts. 33, 36, 47, 55): modelled basket VAT and excise rates are unchanged"
  | "1200 impôt sur les sociétés" =>
    .same "Code IRPP-IS art. 49 (IS rates, minimum 0,2 %) and art. 52 (retenues à la source) not touched by LF 2026 (Loi 2025-17 du 12.12.2025, JORT 148) (IRPP-IS arts. 12 (5), 26 II, 38 (25), 39 I, 44 ter only); no LFC 2026 known"
  | "1100 IRPP: plus-values" =>
    .same "Code IRPP-IS art. 27 (gains) and the capital-income rules not touched by LF 2026 (Loi 2025-17 du 12.12.2025, JORT 148); no LFC 2026 known"
  | "4100 TIB, TNB" =>
    .same "Code de la fiscalité locale arts. 2, 4 (TIB/TTNB) not touched: LF 2026 (Loi 2025-17 du 12.12.2025, JORT 148) makes no reference to the CFL; reference prices (décret 2017-397) not re-read"
  | "4400 droits de mutation d'immeubles, 4300 donations et successions" =>
    .same "CDET art. 20 (mutations of immovables, donations and successions) not touched by LF 2026 (Loi 2025-17 du 12.12.2025, JORT 148) (CDET arts. 23, 25, 117, 119 and Loi 2012-1 art. 46 only); no LFC 2026 known"
  | "5200 taxe de circulation" =>
    .same "Décret du 31/3/1955 art. 19, décret-loi 60-22 art. 1 and Loi 84-84 art. 34 not touched by LF 2026 (Loi 2025-17 du 12.12.2025, JORT 148) (vehicles appear only in an amnesty, art. 99, and import-age rules)"
  | "2200/3000 CNSS employer, TFP, FOPROLOS" => .replace TnGlobal.Y2026.Social.families26
  | "5123 customs import duty (WTO IDB 2025)" =>
    .same "WTO IDB 2026 notification identical to 2025 on all 22 HS6 subheadings of the customs pack (417 MFN rows)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "LF 2026 (Loi 2025-17, JORT 148) does not amend Code IRPP/IS art. 44 (barème of LF 2025), art. 26 I, art. 28 II, art. 40, or art. 52; art. 56 keeps the 25 % pension deduction for 2026 (30 % from 2027); art. 87(2) & DGI NC 1/2026 extend the 0.5 % individual CSS (5,000 TND wage/pension exemption) through 2026; employee CNSS 9.18 % + 0.5 % fee (Loi 2024-48 arts. 17(2), 84(1)) untouched by LF 2026",
    families := familyYear,
    absent := [],
    extra := [Forfait.family, Req79Forfait44Ter.family],
    notes := ["Tunisia 2026: kernel 2.10.0 dated model; family statuses in TnGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => Forfait.unsupported g ++ Req79Forfait44Ter.unsupported g ++ TnGlobal.Y2026.wealthUnsupported26 g ++ TnGlobal.Y2026.Social.unsupported26 g ++ TnGlobal.consumptionUnsupported g ++ TnGlobal.corporateUnsupported g ++ TnGlobal.capitalUnsupported g ++ TnGlobal.socialUnsupported g ++ TnGlobal.propertyUnsupported g ++ TnGlobal.transfersUnsupported g ++ TnGlobal.vehiclesUnsupported g }

def model : GlobalModel := TnGlobal.model.forYear plan

#guard (TnGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end TnGlobal.Y2026

namespace TnGlobal
open TaxKernel TaxKernel.Global

/-- Tunisia with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end TnGlobal
