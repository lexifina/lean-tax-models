import TaxKernel.Global2
import R5Common
import GeGlobal.Property
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Georgia 2025: property tax of natural persons on motor cars (Code 8703), shown under 5200

Tax Code of Georgia, official English consolidation on matsne.gov.ge (document 1043717), an archived copy of 21/12/2025
(`law/matsne_1043717_en_full_cap20251221.txt`; art. 201 last amended by Law 6817 of 14/07/2020, art. 202 by Law 6817 of
14/07/2020: the text in force throughout 2025):
* art. 201(1)(c.a): a natural person pays property tax "on a real estate …, yachts (cutters), helicopters, airplanes,
  and motor cars specified under Code 8703 of the National Commodity Nomenclature of Foreign Economic Activities that
  are owned by him/her" (the owner is liable);
* art. 202(5): rate by the family's income of the tax year: up to GEL 100 000 at least 0.05 % and not more than 0.2 %,
  GEL 100 000 and more at least 0.8 % and not more than 1 %, "of the market value of the taxable property at the end of
  the tax year"; (6)-(7) family income;
* art. 202(9): "calculated in proportion to the time he/she owned the property during the tax period";
* art. 206(1)(a): exempt "a natural person's taxable property (except land) if the person's family income received
  during the year preceding the tax year does not exceed GEL 40 000".
Same rate assumptions as the 4100 module (`GeGlobal.Property`): the municipal rate taken at the band maximum, this
year's family income for the exemption. Input: a vehicle asset of `vehicleKind` "car" (Code 8703: passenger cars),
`value` = market value at the end of 2025, `months` held. Motorcycles (8711), goods vehicles (8704) are not taxable
objects of art. 201(1)(c.a) (cited zero: no charge). Enterprises' cars are within their fixed assets (art. 202(1)),
not computed. **Grade B** (statute read; municipal rate and prior-year income assumptions).
-/

namespace GeGlobal
open TaxKernel TaxKernel.Global R5Common

/-- Tax Code art. 201(1)(c.a) & art. 206(1)(ჰ³) (`gg3`, unchanged in 2025 and 2026): natural person taxable
vehicles are motor cars (Code 8703) and helicopters/airplanes (`aircraft`). Yachts/cutters/pleasure boats
(`boat`, HS heading 8903) are exempt under art. 206(1)(ჰ³); motorcycles (8711), trucks (8704) and buses are
outside art. 201(1)(c.a). -/
def taxableVehicleKind (k : String) : Bool :=
  k == "car" || k == "aircraft"

def vehicleLabel (k : String) : String :=
  if k == "aircraft" then "ქონების გადასახადი (aircraft/helicopter)"
  else "ქონების გადასახადი (motor car, Code 8703)"

/-- True when vehicle `v` originates from an explicitly foreign asset or company vehicle record (`foreign: true` or `situs` ≠ `"GE"`). -/
def isForeignVehicle (g : CanonGlobal) (v : Vehicle) : Bool :=
  if v.source.startsWith "asset " then
    match ((v.source.drop 6).toString.toNat?) with
    | some n => if n > 0 then isForeignAsset g (n - 1) else false
    | none => false
  else if v.source.startsWith "company vehicle " then
    match ((v.source.drop 16).toString.toNat?) with
    | some n => if n > 0 then isForeignJson ((TaxKernel.K.«vehicles».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList.getD (n - 1) Lean.Json.null) else false
    | none => false
  else false

/-- art. 202(9): months owned in `year`, preferring `heldFrom`/`heldTo` when given, else `v.months`. -/
def vehicleMonthsFor (year : Nat) (v : Vehicle) : Nat :=
  if v.heldFrom != "" || v.heldTo != "" then
    match v.heldMonths year with
    | .ok (some (a, b)) => if b < a then 0 else min 12 (b - a + 1)
    | _ => v.months
  else v.months

/-- art. 202(5) band maximum on the value, × months owned / 12 (art. 202(9)). -/
def carPropTax (income : Int) (months : Nat) (value : Int) : Int :=
  divR .down (propTax income value * (months : Int)) 12

def vehicles : Family :=
  { name := "5200 ქონების გადასახადი ავტომობილზე (property tax on motor cars)", covers := [.useOfGoods],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let y := familyIncome g
      (g.vehicles.zipIdx.filter fun (v, _) => !isForeignVehicle g v && taxableVehicleKind v.kind && v.value ≥ 0).map fun (v, k) =>
        let m := vehicleMonthsFor g.year v
        charge .useOfGoods (vehicleLabel v.kind) v.value pos (carPropTax y m)
          (event := s!"vehicle {k + 1} ({v.source})")
          (statute := s!"Tax Code art. 201(1)(c.a), 202(5) (maximum {propRateBp y} bp), 202(9) ({m}/12), 206(1)(a) (exempt to GEL 40 000)") }

def vehiclesUnsupported (g : CanonGlobal) : List String :=
  ((g.vehicles.zipIdx.filter fun (v, _) => g.entity == .company && !isFizCo g && !isForeignVehicle g v && v.kind != "boat" && v.value ≤ 0).map fun (_, k) =>
      s!"enterprise property tax on company vehicle {k + 1}: value not given (art. 201(1)(ა), 202(1))")
  ++ ((g.vehicles.zipIdx.filter fun (v, _) => g.entity != .company && !isForeignVehicle g v && taxableVehicleKind v.kind && v.value < 0).map fun (_, k) =>
      s!"5200 property tax on motor cars/aircraft: vehicle {k + 1}: value not given (grade C)")
  ++ (if g.entity != .company && g.vehicles.any (fun v => !isForeignVehicle g v && taxableVehicleKind v.kind) then
      ["property tax on motor cars: municipal rate taken at the art. 202(5) maximum (0.2 % / 1 %); the exemption test uses this year's family income"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard carPropTax 120000 12 50000 == 500
#guard carPropTax 120000 6 30000 == 150
#guard carPropTax 60000 12 50000 == 100
#guard carPropTax 40000 12 50000 == 0
#guard taxableVehicleKind "car" && taxableVehicleKind "aircraft" && !taxableVehicleKind "boat" && !taxableVehicleKind "motorcycle"

end GeGlobal
