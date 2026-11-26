import TaxKernel.Global2

/- DKI Jakarta Perda 1/2024 arts. 33(4)-(6), 34(2), 35 and 36:
PBB-P2 on food and livestock production land has a 0.25% rate.
Pergub 17/2024 art. 2 sets the nonresidential NJOP share at 60% after
the Rp60 million NJOPTKP. Complete official PDF texts read.
https://bapenda.jakarta.go.id/peraturan-perpajakan/unduh/perda-nomor-1-tahun-2024-tentang-pajak-dan-retribusi-daerah
https://bapenda.jakarta.go.id/peraturan-perpajakan/unduh/pergub-nomor-17-tahun-2024-tentang-persentase-njop-yang-digunakan-untuk-perhitungan-pbbp2
Only one stated 2025 household food/livestock land object is covered here.
PBB-P2 classification, January 1 condition, full interest, one annual
NJOPTKP and absence of central-sector/public exemptions or other reliefs
are supplied. Other agricultural uses do not imply this qualification.
Fractional Rupiah payment rounding and later amendment history require
separate verification. Existing whole-unit floor is retained.
-/
namespace IdGlobal.FoodLand
open Lean TaxKernel TaxKernel.Global

def enabled (g : CanonGlobal) : Bool :=
  let p := (g.raw.getObjVal? "property").toOption.getD Json.null
  g.year == 2025 && g.entity == .household && g.assets.length == 1 &&
    g.purchases.isEmpty && g.transfers.isEmpty && g.disposals.isEmpty &&
    strField p "use" == "agricultural" && 0 <= intField p "assessedValue" (-1) &&
    g.assets.all (fun a => a.region == "DKI Jakarta" && a.kind.isRealEstate &&
      a.assessed == intField p "assessedValue" (-1)) &&
    boolField g.raw "idJakartaCompleteFacts" &&
    boolField g.raw "idJakartaNoOtherExemptionsOrReliefs" &&
    boolField g.raw "idJakartaFullInterest" &&
    boolField g.raw "idJakartaFirstObjectForTaxpayer2025" &&
    boolField g.raw "idJakartaAssessmentFixed2025" &&
    boolField g.raw "idJakartaNo2025Relief281" &&
    boolField g.raw "idJakartaPrior2024SpptPositive" &&
    boolField g.raw "idJakartaAllTaxableObjectsStated" &&
    boolField g.raw "idJakartaFoodOrLivestockProductionConfirmed" &&
    boolField g.raw "idJakartaPbbP2ClassificationConfirmed" &&
    boolField g.raw "idJakartaNotCentralSectorOrPublicExempt" &&
    boolField g.raw "idJakartaObjectConditionAt2025Jan1Confirmed" &&
    ["food", "livestock", "food_and_livestock"].contains
      (strField g.raw "idJakartaProductionKind")

def family (f : Family) : Family :=
  { f with run := fun args g prev => (f.run args g prev).map fun c =>
      if c.oecd == .propertyRecurrent then
        let gross := divR .down c.relieved 400
        { c with gross := gross, credit := 0, due := gross, statute := "Perda DKI Jakarta1/2024arts33(4)-(6),34(2),35,36;Pergub17/2024art2; confirmed2025food/livestockPBB-P2land;0.25pct;oneNJOPTKP/nootherreliefs" }
      else c }

def select (dm : DatedModel) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    let w := lineWhen lawDate g
    if w.year == 2025 && w.eventYear == 2025 && enabled { g with year := 2025 } then
      { dm with base := { dm.base with families := dm.base.families.map fun f =>
          if f.name == "4100 PBB-P2 (Jakarta) (Y3)" then family f else f } }
    else dm
end IdGlobal.FoodLand
