import ByGlobal.Sub
import ByGlobal.Pit
import ByGlobal.Consumption
import ByGlobal.Corporate
import ByGlobal.Capital
import ByGlobal.Social
import ByGlobal.Property
import ByGlobal.Wealth
import ByGlobal.Other
import ByGlobal.X1Gains0
import ByGlobal.X1Property11
import ByGlobal.X1Excise2
import ByGlobal.X1Vehicles8
import ByGlobal.Y1Wages12
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Belarus: kernel-2.0 model (2025 base) -/

namespace ByGlobal
open TaxKernel TaxKernel.Global

def isCarJson (kindKey : String) (j : Lean.Json) : Bool :=
  let k := strField j kindKey
  k == "" || k == "car"

/-- Filter out passenger cars (`car`), which are priced by `ByGlobal.Other` / `ByGlobal.Y2026.Other`, before running `ByGlobal.X1Vehicles8`. -/
def nonCarG (g : CanonGlobal) : CanonGlobal :=
  let rawAs := (TaxKernel.K.«assets».arr g.raw).toList
  let keptPairs := g.assets.zipIdx.filter fun (a, i) =>
    a.kind != .vehicle || !isCarJson "vehicleKind" (rawAs.getD i Lean.Json.null)
  let raw1 := if g.assets.isEmpty then g.raw
              else g.raw.setObjVal! TaxKernel.K.«assets».name (Lean.Json.arr (keptPairs.map fun (_, i) => rawAs.getD i Lean.Json.null).toArray)
  let raw2 := if g.entity != .company then raw1 else
    let cj := raw1.getObjValD TaxKernel.K.«company».name
    let vs := (TaxKernel.K.«vehicles».arr cj).toList.filter (fun v => !isCarJson "kind" v)
    raw1.setObjVal! TaxKernel.K.«company».name (cj.setObjVal! TaxKernel.K.«vehicles».name (Lean.Json.arr vs.toArray))
  { g with assets := keptPairs.map (·.1), raw := raw2 }

/-- TC Special Part art. 307-2 item 2: vehicles manufactured no later than 1991 are not an object of the transport tax. -/
def pre1992NonCarRule : VehicleTax :=
  { name := "Транспортный налог (иные транспортные средства)",
    kinds := [.trailer, .caravan, .truck, .bus, .motorcycle, .semiTrailerTractor, .otherVehicle],
    regTo := 1991,
    statute := "НК ст. 307-2 п. 2: транспортные средства, выпущенные не позднее 1991 года, не признаются объектом налогообложения транспортным налогом" }

def x1Taxes25 (co : Bool) : List VehicleTax :=
  pre1992NonCarRule :: (if co then ByGlobal.X1Vehicles8.taxesCo25 else ByGlobal.X1Vehicles8.taxes25)

def x1Vehicles25 : Family :=
  { name := ByGlobal.X1Vehicles8.name, covers := [.useOfGoods],
    run := fun _ g _ =>
      let g' := nonCarG g
      vehicleTaxCharges (x1Taxes25 (g'.entity == .company)) g' (firstOnly := true) }

def x1VehicleNotes25 (g : CanonGlobal) : List String :=
  let g' := nonCarG g
  let ts := x1Taxes25 (g'.entity == .company)
  vehicleTaxUnknown "Транспортный налог (иные транспортные средства)" ts g'
    ++ vehicleTaxUnmatched "Транспортный налог (иные транспортные средства)" ts g'

def model : GlobalModel :=
  { base with
    inputNotes := ByGlobal.subNotes,  -- L057 (reviewer D10): sub-categories outside BySub, reported
    families := base.families ++ Consumption.families ++ Corporate.families ++ Capital.families ++ Social.families ++ Property.families ++ Wealth.families ++ Other.families ++ [ByGlobal.X1Gains0.family25] ++ [ByGlobal.X1Property11.family25] ++ [ByGlobal.X1Excise2.family25] ++ [x1Vehicles25] ++ [ByGlobal.Y1Wages12.family25],
    absent := base.absent ++ Consumption.absent ++ Corporate.absent ++ Capital.absent ++ Social.absent ++ Property.absent ++ Wealth.absent ++ Other.absent ++ [{ oecd := .transactions, why := "4400: not levied in 2025 and 2026: NEEDS25 (reviewer RC1): No ad valorem transfer or stamp tax in the special part of the Tax Code (2026 text and 2025-06-14 copy). State duty on real-estate registration and notarial acts is a fixed amount in base units (art. 286, Prilozhenie 13-22), which the transfers[].price input cannot express; not modelled. Not levied as a price-based tax in both years. (reviewer X1)" }],
    notes := base.notes ++ Consumption.notes ++ Corporate.notes ++ Capital.notes ++ Social.notes ++ Property.notes ++ Wealth.notes ++ Other.notes,
    unsupported := fun args g => base.unsupported args g ++ Consumption.unsupported args g ++ Corporate.unsupported args g ++ Capital.unsupported args g ++ Social.unsupported args g ++ Property.unsupported args g ++ Wealth.unsupported args g ++ Other.unsupported args g ++ ByGlobal.X1Gains0.notes25 g ++ ByGlobal.X1Property11.notes25 g ++ ByGlobal.X1Excise2.notes25 g ++ x1VehicleNotes25 g ++ ByGlobal.Y1Wages12.notes25 g }

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Every 1.x output unchanged (kernel theorem `conservative_pit`). -/
theorem model_pit (args : List String) (c : HouseholdLine) :
    (model.computeGlobal args (CanonGlobal.ofCanon c)).pit = (ByTax.country.computeWith args c).toJson :=
  conservative_pit model ByTax.country (fun _ _ => rfl) (fun _ => rfl) args c

end ByGlobal
