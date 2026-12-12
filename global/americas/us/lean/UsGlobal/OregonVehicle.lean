import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Oregon vehicle registration fee, 2025 and 2026

Sources:
* Oregon DMV Title and Registration Handbook, revision 12/01/25 (2025 schedule):
  `global/owners/US/sources/or_dmv_title_registration_handbook_2025_12.pdf.gz`
  SHA256 (held gzip): see FIXES.md. Chapter M: Fees, effective 12/01/25.
  "REGISTRATION FEE CHART BASED ON MPG AND VEHICLE TYPE ... Passenger 0-19 MPG [2yr] $126 ...
   Passenger 20-39 MPG $136 ... Passenger 40 MPG+ not in OReGO $156 ... Passenger, 40 MPG+ in OReGO $86 ...
   Passenger, Electric not in OReGO $316 ... Passenger, Electric in OReGO $86"
  "Moped $88 [2yr] ... Motorcycle $88 [2yr]"
* Oregon DMV Title and Registration Handbook, revision 07/01/26 (2026 schedule):
  `global/owners/US/sources/or_dmv_title_registration_handbook_2026_09.pdf.gz`
  SHA256 (held gzip): see FIXES.md. Chapter M: Fees, effective 07/01/26.
  "Registration Fee Chart Based on MPG and Vehicle Type ... Passenger 0-19 MPG 2 Year $126 ...
   Passenger 20-39 MPG $136 ... Passenger 40 MPG+ not in OReGO $216 ...
   Passenger, 40 MPG+ in OReGO $86 ... Passenger, Electric not in OReGO $376 ...
   Passenger, Electric in OReGO $86"
  "Moped $88 [2yr] ... Motorcycle $88 [2yr]"
  ORS 803.420(1): passenger vehicle registration (cited in handbook Chapter K, page K4).

Conditions modelled:
* Region "OR", kind "vehicle", `usOrRegistrationRenewal` true,
  `usOrRegistrationYears` 2 (two-year ordinary renewal): modelled.
* Passenger (`vehicleKind` "car"): fee from MPG band and OReGO status.
  `fuel` "electric" (any MPG): electric schedule.
  `fuel` "hybrid" or "petrol" or "diesel": MPG band from `usOrCombinedMpg`.
  `usOrOregoEnrolled` true and MPG >= 40: OReGO reduced fee.
* Motorcycle (`vehicleKind` "motorcycle") and Moped (`vehicleKind` "moped"): $88 (2yr).
* County registration fees, one-year/four-year periods, rental/leasing surcharge,
  plate fees, and other vehicle types are not modelled (not inputs).
* The 2025 schedule applies to the 2025 year key; the 2026 schedule applies to 2026.
-/

namespace UsGlobal.OregonVehicle
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

/-- Two-year ordinary passenger registration fee for Oregon 2025. -/
def passengerFee2025 (mpg : Int) (electric orego : Bool) : Option Int :=
  if electric then some (if orego then 86 else 316)
  else if orego && mpg >= 40 then some 86
  else if mpg >= 40 then some 156
  else if mpg >= 20 then some 136
  else if mpg >= 0  then some 126
  else none

/-- Two-year ordinary passenger registration fee for Oregon 2026. -/
def passengerFee2026 (mpg : Int) (electric orego : Bool) : Option Int :=
  if electric then some (if orego then 86 else 376)
  else if orego && mpg >= 40 then some 86
  else if mpg >= 40 then some 216
  else if mpg >= 20 then some 136
  else if mpg >= 0  then some 126
  else none

def charge1 (g : CanonGlobal) (a : Json) (i : Nat) : Option Charge :=
  if TaxKernel.K.«kind».str a != "vehicle" || TaxKernel.K.«region».str a != "OR"
      || !TaxKernel.K.«usOrRegistrationRenewal».bool a
      || TaxKernel.K.«usOrRegistrationYears».int a != 2 then none
  else
  let vk := TaxKernel.K.«vehicleKind».str a
  let fuel := TaxKernel.K.«fuel».str a
  let electric := fuel == "electric"
  let mpg := TaxKernel.K.«usOrCombinedMpg».int a
  let orego := TaxKernel.K.«usOrOregoEnrolled».bool a
  let fee? :=
    if vk == "car" then
      if g.year == 2025 then passengerFee2025 mpg electric orego
      else if g.year == 2026 then passengerFee2026 mpg electric orego
      else none
    else if vk == "motorcycle" || vk == "moped" then
      if g.year == 2025 || g.year == 2026 then some 88 else none
    else none
  fee?.map fun fee =>
    flatCharge .useOfGoods "Oregon registration fee" fee
      (event := s!"asset {i + 1}") (level := .state)
      (statute := "ORS 803.420(1); Oregon DMV Title and Registration Handbook Chapter M (rev. 12/01/25 for 2025, 07/01/26 for 2026); two-year ordinary registration renewal fee, passenger MPG/OReGO schedule or motorcycle/moped $88")

def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  (match g.raw.getObjValD TaxKernel.K.«assets».name with | .arr a => a.toList | _ => []).zipIdx.filterMap fun (a, i) =>
    charge1 g a i

-- 2025 boundary guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard passengerFee2025 0 false false == some 126
#guard passengerFee2025 19 false false == some 126
#guard passengerFee2025 20 false false == some 136
#guard passengerFee2025 39 false false == some 136
#guard passengerFee2025 40 false false == some 156
#guard passengerFee2025 40 false true == some 86
#guard passengerFee2025 100 true false == some 316
#guard passengerFee2025 100 true true == some 86
-- 2026 boundary guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard passengerFee2026 0 false false == some 126
#guard passengerFee2026 19 false false == some 126
#guard passengerFee2026 20 false false == some 136
#guard passengerFee2026 39 false false == some 136
#guard passengerFee2026 40 false false == some 216
#guard passengerFee2026 40 false true == some 86
#guard passengerFee2026 100 true false == some 376
#guard passengerFee2026 100 true true == some 86

end UsGlobal.OregonVehicle
