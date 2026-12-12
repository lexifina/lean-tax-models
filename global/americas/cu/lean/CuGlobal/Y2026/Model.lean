import CuGlobal.Model
import CuGlobal.Y2026.PitLine
import TaxKernel.Global2

/-!
# Cuba: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `owners/CU/FIXES.md CU-02 through CU-36; owners/CU/generation/cu_maritime_vessels_2026.json; SOURCES.json`. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/cu_maritime_vessels_2026.json`.

| 2025 family | 2026 |
|---|---|
| PIT | existing separate k26 preserved |
| transfer duty | Ley 181 art.74 / Ley113 arts.203-206, corrected common purchase family |
| remaining families | existing plan classifications preserved |
| idle agricultural/forest land | Ley181arts70-72; common date/category rule, owncu CU-03 |
| whole-home gifts | Ley181art74.1 / Ley113arts196-205; inheritance caveats preserved |
| workforce-utilization base | Ley113art230(f); Ley181art75; company disability-payroll exclusion |
| passenger motorcycles | Ley181art73/AnnexI; independent2026amounts and5%early-payment benefit |
| direct agricultural-production payroll | Ley181art76, specified juridical employers; non-overlapping remuneration subset |
| transport services | Ley181arts58,60-62,67.1(j), actual provider/service/route classification |
| additional household capital income/disposals | Ley113arts41-45/Ley181art45: scoped personal vehicle sales/cash prizes and art18(i) bank savings; remaining items explicitly uncomputed |
| consumption computation status | unread service/transport lines excluded from computed aggregates; full scope notices preserved in both years |
| special-service land vehicles | Ley181art73/AnnexI ClassC exclusions; actual use/operator/owner and full-year scope |
| animal-drawn land vehicles | Ley181art73/AnnexI, independent owner/use/wheel/maximumcapacity table |
| minibuses/buses/passenger trucks | Ley181art73/AnnexI ClassA exactbody/use row, both owner columns |
| lower motor-cargo brackets | Ley181art73/AnnexI: pneumatic tyres, current technical-inspection gross weight, separate 2026 amounts |
| sales/services evidence | Ley181arts58,60-67 independently read; actual communication/product/provider scope CU24-CU25 |
| corporate scope notices | Corporate.unsupported retained on2026; territorial-contribution gap recorded, no new charge |
| corporate and employer evidence | Ley181 arts19.1-3,53.1,75-76 independently read; rates and computation scope unchanged (CU34) |
| inland vessels | Ley113arts189-193; Ley181art73.1/3; actual registration/propulsion/use and full-year ownership; maritime groups uncomputed (CU35) |
| maritime vessels | Ley113art194: actual registry list, length/registeredtonnage/engineHP; Ley181art73.1/3; no inland or land-vehicle tariff substituted (CU36) |
-/

namespace CuGlobal.Y2026
open TaxKernel TaxKernel.Global


set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5112 impuestos sobre las Ventas y los Servicios" =>
    .same "Ley181 (2026) arts58,60-62: ordinary sales/services10%; art64: ETECSA telecommunications5%; arts65-67: specified materials/provider/product exclusions; Ley113 arts132-150,153(b). Actual classified scope and uncomputed classes: owncu CU08,CU11,CU16,CU24-CU25; official annual provisions read independently."
  | "1200 Impuesto sobre Utilidades" =>
    .same "Ley181 (2026) art53.1: general corporate rate35%, subject to the exceptions in Ley113, Ley118 and Decree316; Ley113 arts73,97-99. Special regimes and deduction limitations remain uncomputed as stated in Corporate.unsupported; annual provision read independently."
  | "2200 Contribución a la Seguridad Social" =>
    .same "Ley181 (2026) art19.1-3: general-regime employer contribution14% of Ley113art289 remuneration; 12.5% budget and1.5% retained allocation do not reduce the14% total; legally differentiated regimes excepted. Annual provision read independently."
  | "3000 Impuesto por la Utilización de la Fuerza de Trabajo" =>
    .same "Ley181 (2026) arts75-76: general workforce tax5%, statutory special-regime exceptions and specified direct agricultural-production remuneration exemption; Ley113 arts228-230(f). Supported payroll exclusions and uncomputed classes remain unchanged; annual provisions read independently."
  | "4400 transmisión de bienes" =>
    .same "Ley 181/2025 art. 74.1-2 continues Ley 113 arts. 203-206; ordinary private purchases, statutory reference minimum and vehicle ownership increment (owncu CU-02)."
  | "4300 herencias" =>
    .same "Ley181 (2026) art74.1 continues Ley113 arts196-205(a), whole-home gifts on supplied statutory value; existing inheritance calculation retained with explicit caveats (owncu CU-04)."
  | "4100 tierras agrícolas y forestales ociosas" =>
    .same "Ley181 (2026) arts70-72; Ley113 arts175-181: certified idle area, category, notification-month proration; municipality revenue (owncu CU-03)."
  | "5200 transporte terrestre (motocicletas de pasajeros)" =>
    .same "Ley181 (2026) art73/AnnexI replaces passenger motorcycle amounts; Ley113arts154-157,183-186 and DecreeLaw21SpecialSecond owner groups (owncu CU-07)."
  | "5200 propiedad o posesion de embarcaciones interiores" =>
    .same "Ley113 arts154-157,189-193 in official January2026 consolidation; Ley181 (2026) arts45(h),73.1/3: national fixed inland-vessel tariffs and5%payment benefit through28February; registry, propulsion/use, full-year and art191 conditions (owncu CU35)."
  | "5200 propiedad o posesion de embarcaciones maritimas" =>
    .same "Ley113 arts154-157,189-194 in official January2026 consolidation; Ley181 (2026) arts45(h),73.1/3: maritime registry-list tariff, exact length/tonnage/HP facts and5%payment benefit through28February; full-year andart191scope (owncu CU36)."
  | "1100 capital income and gains stacked on the 1.x model" => .replace [CuGlobal.Capital.capF]
  | "5200 transporte terrestre (servicios especiales)" => .replace [CuGlobal.SpecialVehicles.family]
  | "5200 transporte terrestre (tracción animal)" => .replace [CuGlobal.AnimalVehicles.family]
  | "5200 transporte terrestre (ómnibus y camiones de pasajeros)" => .replace [CuGlobal.LargePassengers.family]
  | "5200 transporte terrestre (carga motorizada)" => .replace [CuGlobal.MotorCargo.family]
  | "6000 Contribución territorial para el desarrollo local" =>
    .same "Ley181 (2026) arts84-85: 1 % (tab corprate, 1 Dec 2026)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun args c => (k26.computeWith args c).toJson) pitEvidence26,
    families := familyYear,
    absent := [{ oecd := .vat, why := "NEEDS25 (reviewer RC1): Gazette 2026 resolutions (MFP Res. 160, 161, 172 of 2026, resumen and text read in Chrome) all use the Impuesto sobre las Ventas (no VAT, no input credit); (builder X4)" }],
    notes := ["Cuba 2026: kernel 2.10.0 dated model; family statuses in CuGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => CuGlobal.Transfers.unsupported args g ++ CuGlobal.Social.workforceUnsupported g ++ CuGlobal.Consumption.unsupported args g ++ CuGlobal.Capital.unsupported args g ++ CuGlobal.Corporate.unsupported args g }

def model : GlobalModel := CuGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (CuGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end CuGlobal.Y2026

namespace CuGlobal
open TaxKernel TaxKernel.Global

/-- Cuba with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end CuGlobal
