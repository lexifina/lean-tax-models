import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Inheritance valuation of self-use residential units with owned land.
NTA No.4667, Inheritance Tax Act art.22 and directive Reiwa5 Ka-Hyo2-74,
effective for acquisitions from 2024-01-01. Areas use integer cm²; money uses
integer JPY. Fractional final yen are discarded, with a declared one-yen tolerance.
Tenancies, leasehold land, debt and subsequent small-land relief need further facts.
Absent/null records retain the existing interface exactly. -/
namespace JpGlobal.ResidentialUnitValuation
open Lean TaxKernel TaxKernel.Global

def present (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | _ => false

def number (j : Json) (k : String) : Except String Int := do
  if !present j k then throw s!"unknown: missing {k}"
  let x ← (j.getObjValD k).getInt?.mapError (fun _ => s!"invalid: {k} must be an integer")
  if x < 0 then throw s!"invalid: negative {k}"
  pure x

def string (j : Json) (k : String) : Except String String := do
  if !present j k then throw s!"unknown: missing {k}"
  (j.getObjValD k).getStr?.mapError (fun _ => s!"invalid: {k} must be text")

def boolean (j : Json) (k : String) : Except String Bool := do
  if !present j k then throw s!"unknown: missing {k}"
  match j.getObjValD k with
  | .bool b => pure b
  | _ => throw s!"invalid: {k} must be Boolean"

def date (j : Json) (k : String) : Except String (Int × Int × Int) := do
  let s ← string j k
  let ps := s.splitOn "-"
  if ps.length != 3 || s.length != 10 || (ps[0]?.getD "").length != 4 || (ps[1]?.getD "").length != 2 || (ps[2]?.getD "").length != 2 then throw s!"invalid: {k} must be an ISO date"
  let y ← match ps[0]?.bind String.toNat? with | some n => pure n | none => throw s!"invalid: {k}"
  let m ← match ps[1]?.bind String.toNat? with | some n => pure n | none => throw s!"invalid: {k}"
  let d ← match ps[2]?.bind String.toNat? with | some n => pure n | none => throw s!"invalid: {k}"
  let leap := y % 400 == 0 || (y % 4 == 0 && y % 100 != 0)
  let days := if m == 2 then (if leap then 29 else 28) else if [4,6,9,11].contains m then 30 else 31
  if y < 1900 || m < 1 || m > 12 || d < 1 || d > days then throw s!"invalid: {k} must be an ISO date"
  pure (y,m,d)

def dateKey (d : Int × Int × Int) : Int := d.1*10000+d.2.1*100+d.2.2

def ceilDiv (n d : Int) : Int := (n+d-1)/d

structure Value where
  building : Int
  land : Int
  divergenceMilli : Int
  buildingFactorPpm : Int
  landFactorPpm : Int
  adjusted : Bool
  deriving Repr

/-- Exact fixed-point order from the official worksheet, including upward
rounding of the magnitude of the negative land-narrowness term. -/
def calculate (age floors floor site unit numerator denominator building road : Int)
    (excluded sole : Bool) : Value :=
  let index := min 1000 (floors*1000/33)
  let landCenti := ceilDiv (site*numerator) (denominator*100)
  let narrowMilli := ceilDiv (landCenti*100000) unit
  let diver := -33*age + index*239/1000 + 18*floor - ceilDiv (narrowMilli*1195) 1000 + 3220
  let factor := if excluded then 1000000 else if diver ≤ 0 then 0
    else if diver < 1000 then diver*1000 else if diver*3 > 5000 then diver*600 else 1000000
  let landFactor := if sole then max 1000000 factor else factor
  { building := building*factor/1000000,
    land := road*site*numerator*landFactor/(10000*denominator*1000000),
    divergenceMilli := diver, buildingFactorPpm := factor,
    landFactorPpm := landFactor, adjusted := !excluded }

def read (t : Json) : Except String Value := do
  let j := t.getObjValD TaxKernel.K.«residentialUnitValuation».name
  match j with | .obj _ => pure () | _ => throw "invalid: residentialUnitValuation must be an object"
  let valued ← date j "valuationDate"
  let built ← date j "constructionDate"
  if valued.1 < 2024 || valued.1 > 2026 then throw "unknown: valuation date outside supported 2024-2026 law window"
  if dateKey built > dateKey valued then throw "invalid: construction date after valuation date"
  let use ← string j "use"
  if use != "residential" && use != "nonResidential" then throw "unknown: use requires residential or nonResidential"
  let registered ← boolean j "condominiumRegistered"
  let floors ← number j "aboveGroundFloors"
  let floor ← number j "lowestUnitFloor"
  let count ← number j "residentialUnitCount"
  let family ← boolean j "allUnitsOwnerOrFamilyOccupied"
  let inventory ← boolean j "inventory"
  let sole ← boolean j "allBuildingAndLandSolelyOwned"
  let tenure ← string j "landTenure"
  let occupancy ← string j "occupancy"
  let site ← number j "siteAreaCm2"
  let unit ← number j "unitAreaCm2"
  let numerator ← number j "shareNumerator"
  let denominator ← number j "shareDenominator"
  let building ← number j "buildingFixedAssetValue"
  let road ← number j "landValuePerM2"
  if floors == 0 || count == 0 || unit == 0 || site == 0 || numerator == 0 || denominator == 0 || numerator > denominator || floor > floors then
    throw "invalid: building dimensions or land share"
  if tenure != "ownership" || occupancy != "selfUse" then throw "unknown: tenancy or land tenure requires further valuation rules"
  if TaxKernel.K.«homeLandValue».int t != 0 then throw "unknown: small-land relief must be determined after unit valuation"
  if TaxKernel.K.«debt».int t != 0 then throw "unknown: debt requires estate accounting facts"
  let age := valued.1-built.1 + (if valued.2.1*100+valued.2.2 > built.2.1*100+built.2.2 then 1 else 0)
  if use == "nonResidential" || !registered || floors ≤ 2 || (count ≤ 3 && family) || inventory then
    throw "not applicable: unit adjustment excluded; base valuation requires the applicable property rule"
  pure (calculate age floors floor site unit numerator denominator building road false sole)

def total? (t : Json) : Option Int :=
  match read t with | .ok v => some (v.building+v.land) | _ => none

def diagnostics (g : CanonGlobal) : List String :=
  (TaxKernel.K.«transfers».arr g.raw).toList.zipIdx.filterMap fun (j,i) =>
    if !present j "residentialUnitValuation" then none
    else if TaxKernel.K.«kind».str j != "inheritance" then
      some s!"4300 grade C: transfer {i+1} residential unit valuation currently requires inheritance routing"
    else match read j with
      | .ok _ => none
      | .error e => some s!"4300 grade C: transfer {i+1} residential unit valuation {e}; existing amount remains provisional"

end JpGlobal.ResidentialUnitValuation
