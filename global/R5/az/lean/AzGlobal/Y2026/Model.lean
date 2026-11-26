import AzGlobal.Model
import TaxKernel.Global2.MultiYear
import AzGlobal.Y2026.Pit
import AzGlobal.Y2026.Families

/-!
# Azerbaijan: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unknown (incomplete): art. 101.1-1 replaced (3 / 10 / 14 % in 2026), not encoded |
| 1200 profit tax, 4100 property and land tax | unchanged |
| all other families | unknown |
| PIT (1.x) | changed: art. 101.1-1 (Law 297-VIIQD) 3/10/14 % | `Y2026.Pit` |
-/

namespace AzGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 Mənfəət vergisi" =>
    .same "Vergi Məcəlləsi madde-105 and madde-121 identical between the 2025-06-24 and 2026-08-13 versions (azerbaijan-law)"
  | "4100 Əmlak vergisi, torpaq vergisi" =>
    .same "Vergi Məcəlləsi madde-198 identical between the 2025-06-24 and 2026-08-13 versions (azerbaijan-law)"
  | "5111 ƏDV, 5121 aksiz" => .replace AzGlobal.Y2026.Consumption.families26
  | "Income tax on capital income and gains (routed)" => .replace [AzGlobal.Y2026.Capital.capital26]
  | "2200 employer social contributions" => .replace [AzGlobal.Y2026.Social.social26]
  | "5200 yol vergisi (road tax)" => .replace [AzGlobal.Y2026.Vehicles.vehicles26]
  | "4400 Dövlət rüsumu (daşınmaz əmlak)" =>
    .same "azerbaijan-law HEAD 7a8578b47 (e-qanun editions to 2026-08-27): Law 223-IIQ art. 10.1.1 (25 manat), 10.1.2 (280 manat) in qanun/2001/223-IIQ/madde-10.md and art. 26.1.1 (50 manat, filed in madde-25-2.md) carry no amendment note of a 2025 or 2026 act; the 2025-26 amending acts (297, 313, 329, 337, 438, 456, 458, 465, 472-VIIQD) touch other articles."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (Pit.k26.computeWith args c).toJson) Pit.evidence,
    families := familyYear,
    absent := [],
    notes := ["Azerbaijan 2026: kernel 2.10.0 dated model; family statuses in AzGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => AzGlobal.Y2026.Consumption.unsupported26 g ++ AzGlobal.vehiclesUnsupported g ++ AzGlobal.capitalUnsupported g }

def model : GlobalModel := AzGlobal.model.forYear plan

#guard AzGlobal.model.families.all (fun f => !plan.isUnknown f)
#guard model.year == "2026"

end AzGlobal.Y2026

namespace AzGlobal
open TaxKernel TaxKernel.Global

/-- Azerbaijan with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end AzGlobal
