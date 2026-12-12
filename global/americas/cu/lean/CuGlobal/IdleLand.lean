import CuGlobal.Pit
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Cuba, certified idle agricultural/forest land. National rates, municipal revenue.
Ley113art154: "bienes gravados ubicados en el territorio nacional"; explicit foreign land uncomputed.
Ley113 arts175-180: base is idle area in the Agriculture Ministry's certificate;
liability starts at notification, not from a generic land holding.
Art181: annual, first payment proportional to remaining months,
"descontando el mes de la notificación".
2025: Ley174 arts86-88;2026: Ley181 arts70-72, read separately:
"Primera 900.00 por hectáreas; Segunda 675.00 por hectáreas;
Tercera 450.00 por hectáreas; Cuarta 225.00 por hectáreas".
Sources, versions, hashes and full conditions: owners/CU/FIXES.md CU-03.
Raw asset facts: cuIdleLandNotificationDate (actual Ministry notice, ISO date),
cuIdleLandCategory (certificate category), cuIdleAreaM2 (certified idle extent).
A later cuCultivationCertifiedDate is uncomputed pending cessation accounting.
-/
namespace CuGlobal.IdleLand
open TaxKernel TaxKernel.Global AmerCommon Lean

def name : String := "Impuesto por la Ociosidad de Tierras Agrícolas y Forestales"
def familyName : String := "4100 tierras agrícolas y forestales ociosas"

def rate (category : Int) : Int :=
  match category with
  | 1 => 900 | 2 => 675 | 3 => 450 | 4 => 225 | _ => 0

def notice (j : Json) : Option (Nat × Nat × Nat) :=
  isoYmd? (TaxKernel.K.«cuIdleLandNotificationDate».str j)

def issue (j : Json) : Option String :=
  if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") then
    some "foreign land location outside the domestic scope (Ley113 art154)"
  else if !(TaxKernel.K.«cuCultivationCertifiedDate».str j).isEmpty then
    some "subsequent cultivation certification: cessation/part-period accounting not modelled (Ley113 art176)"
  else if (notice j).isNone || (notice j).any (fun d => d.1 == 0) then
    some "Ministry idle-land notification date absent/invalid; certified agricultural/forest scope not established"
  else if rate (TaxKernel.K.«cuIdleLandCategory».int j) == 0 then
    some "certificate land category absent/unsupported; no other category substituted"
  else if TaxKernel.K.«cuIdleAreaM2».int j <= 0 then
    some "positive certified idle area (cuIdleAreaM2) not supplied; whole plot area not substituted"
  else none

def monthsDue (year : Nat) (j : Json) : Int :=
  match notice j with
  | none => 0
  | some (y, m, _) => if y > year then 0 else if y < year then 12 else (12 - m : Nat)

def amount (g : CanonGlobal) (j : Json) : Int :=
  divR .down (pos (TaxKernel.K.«cuIdleAreaM2».int j) * rate (TaxKernel.K.«cuIdleLandCategory».int j) * monthsDue g.year j) (10000 * 12)

def statute (g : CanonGlobal) : String :=
  "Ley113 arts175-181; " ++ (if g.year == 2026 then "Ley181 (2026) arts70-72" else "Ley174 (2025) arts86-88")

def charges (g : CanonGlobal) : List Charge :=
  g.assets.zipIdx.flatMap fun (a, i) =>
    let j := assetJson g i
    if a.kind != .land || (issue j).isSome then []
    else [charge .propertyRecurrent name (TaxKernel.K.«cuIdleAreaM2».int j) id (fun _ => amount g j)
      (event := s!"asset {i + 1}") (level := .local) (statute := statute g)]

def unsupported (g : CanonGlobal) : List String :=
  (g.assets.zipIdx.flatMap fun (a, i) =>
    if a.kind != .land then []
    else match issue (assetJson g i) with
      | none => []
      | some why => [s!"4100 idle-land asset {i + 1}: {why}; not computed"])
  ++ when (g.assets.any fun a => a.kind == .home || a.kind == .realEstate)
    "4100 recurrent home/other real-estate rules not modelled by the certified idle-land family"

def family : Family :=
  { name := familyName, covers := [.propertyRecurrent], run := fun _ g _ => charges g }

end CuGlobal.IdleLand
