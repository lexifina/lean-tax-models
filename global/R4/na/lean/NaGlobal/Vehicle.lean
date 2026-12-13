import R4Common
import TaxKernel.Global2
import NaGlobal.FamilyIds

/-! # Namibia 2025: annual motor vehicle licence fees (5200). 2025 fix (2026-11-22, found by the 2026 work, FIXES_2025.md na)

The released 2025 model had no family (grade C: no fee notice found). Read: Government Gazette 8074, General Notice 191 of
2023 (`y2026/workB/fetch/na/g8074.pdf`, sha256 in `R4/na/law/SHA256SUMS`): under the Road Fund Administration Act 18 of 1999
s. 18 (1) (c) the Road Fund Administration "amends, with effect from 1 May 2023, General Notice No. 70 of 30 March 2007"
by substituting Annexure B: 1. (a) motorcycles, tricycles and quadra-cycles N$348; (b) motor cars and other self-propelled
vehicles by tare 0-750 kg 528, 751-1000 744, 1001-1250 804, 1251-1500 852, 1501-2000 996, 2001-3000 1,656. No amending
notice before the RFA table of 1.8.2026 was found (research na.json entry 8): this table for all of 2025 (B). The vehicle's
`massKg` is read as its tare; trailers, caravans and vehicles above 3 000 kg are not modelled (listed). Same table and
names as `Y2026/Vehicle.lean` (`feesA`). -/

namespace NaGlobal.Vehicle25
open TaxKernel TaxKernel.Global

def st : String := "Road Fund Administration Act 18 of 1999 s. 18 (1) (c); GN 70 of 2007 Annexure B as amended by GN 191 of 2023 (from 1.5.2023): "

def moto (fee : Int) : VehicleTax :=
  { name := "Annual motor vehicle licence fee (motorcycle)", kinds := [.motorcycle], fixed := fee, proRata := false,
    statute := st ++ s!"motorcycles N${fee}" }
def car (lo hi fee : Int) : VehicleTax :=
  { name := s!"Annual motor vehicle licence fee (car, tare {lo + 1}-{hi} kg)", kinds := [.car], when := [(.massKg, lo, hi)],
    fixed := fee, proRata := false, statute := st ++ s!"cars {lo + 1}-{hi} kg tare N${fee}" }

def fees : List VehicleTax :=
  [moto 348, car (-1) 750 528, car 750 1000 744, car 1000 1250 804, car 1250 1500 852, car 1500 2000 996, car 2000 3000 1656]

def family : Family :=
  { name := "5200 annual motor vehicle licence fees", id := some NaGlobal.FamilyIds.fam5200VehicleLicenceFees, covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges fees g (firstOnly := true) }

def notes (g : CanonGlobal) : List String :=
  if g.vehicles.isEmpty then [] else
  vehicleTaxUnknown "licence fee" fees g ++ vehicleTaxUnmatched "licence fee" fees g
  ++ ["5200 licence fees: massKg read as tare; trailers, caravans and buses/trucks not modelled"]

def feeOf (v : Vehicle) : List Int := ((fees.filter (·.computes 2025 v)).take 1).map (·.fixed)
def cv (kg : Int) : Vehicle := { kind := "car", massKg := kg }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard feeOf (cv 1300) == [852]
#guard feeOf (cv 750) == [528] && feeOf (cv 751) == [744]
#guard feeOf (cv 1250) == [804] && feeOf (cv 1251) == [852]
#guard feeOf (cv 3000) == [1656] && feeOf (cv 3001) == []
#guard feeOf { kind := "motorcycle" } == [348]

end NaGlobal.Vehicle25
