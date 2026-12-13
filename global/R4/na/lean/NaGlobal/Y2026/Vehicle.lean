import NaGlobal.Model
import TaxKernel.Global2.MultiYear
import NaGlobal.FamilyIds

/-! # Namibia 2026: annual motor vehicle licence fees (5200, new in the 2026 model). Builder 3, sixth session.
The 2025 model has no family for these fees (grade C; FIXES_2025 row). Research (`y2026/research/na.json` entry 8):
* 1.1-31.7.2026: General Notice 70 of 2007 Annexure B as amended by GN 191 of 2023 (Gazette 8074, from 1.5.2023; Road Fund
  Administration Act 18 of 1999 s. 18 (1) (c)): motorcycles N$348; cars by tare 0-750 kg 528, 751-1000 744, 1001-1250 804,
  1251-1500 852, 1501-2000 996, 2001-3000 1,656 (gazette A; no amending notice found to July 2026: B).
* From 1.8.2026: the Road Fund Administration's table "Annual Registration & License Fees (Effective 1 August 2026)":
  motorcycles 372; cars 576 / 816 / 876 / 936 / 1,092 / 1,812, 3001-4000 kg 3,324 (official agency page, gazette notice
  not read: B).
The fee is dated by the line's event date (renewal). The vehicle's `massKg` is read as its tare. Trailers, caravans and
heavier vehicles are not modelled (listed). -/

namespace NaGlobal.Y2026
open TaxKernel TaxKernel.Global

def stA : String := "Road Fund Administration Act 18 of 1999 s. 18 (1) (c); GN 70 of 2007 Annexure B as amended by GN 191 of 2023 (from 1.5.2023): "
def stB : String := "Road Fund Administration Act 18 of 1999 s. 18 (1) (c); RFA annual licence fee table effective 1.8.2026: "

def moto (fee : Int) (st : String) : VehicleTax :=
  { name := "Annual motor vehicle licence fee (motorcycle)", kinds := [.motorcycle], fixed := fee, proRata := false,
    statute := st ++ s!"motorcycles N${fee}" }
def car (lo hi fee : Int) (st : String) : VehicleTax :=
  { name := s!"Annual motor vehicle licence fee (car, tare {lo + 1}-{hi} kg)", kinds := [.car], when := [(.massKg, lo, hi)],
    fixed := fee, proRata := false, statute := st ++ s!"cars {lo + 1}-{hi} kg tare N${fee}" }

def feesA : List VehicleTax :=
  [moto 348 stA, car (-1) 750 528 stA, car 750 1000 744 stA, car 1000 1250 804 stA, car 1250 1500 852 stA,
   car 1500 2000 996 stA, car 2000 3000 1656 stA]
def feesB : List VehicleTax :=
  [moto 372 stB, car (-1) 750 576 stB, car 750 1000 816 stB, car 1000 1250 876 stB, car 1250 1500 936 stB,
   car 1500 2000 1092 stB, car 2000 3000 1812 stB, car 3000 4000 3324 stB]

def famA : Family :=
  { name := "5200 annual motor vehicle licence fees", id := some NaGlobal.FamilyIds.fam5200VehicleLicenceFees, covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges feesA g (firstOnly := true) }
def famB : Family :=
  { name := "5200 annual motor vehicle licence fees", id := some NaGlobal.FamilyIds.fam5200VehicleLicenceFees, covers := [.useOfGoods], run := fun _ g _ => vehicleTaxCharges feesB g (firstOnly := true) }

def vehicleFamilies26 : List Family :=
  [(Family.dated "5200 annual motor vehicle licence fees" [.useOfGoods] (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), famA), ((TaxKernel.Global.CalDay.ymd 2026 8 1), famB)])).withFamilyId NaGlobal.FamilyIds.fam5200VehicleLicenceFees]

def vehicleUnsupported26 (g : CanonGlobal) : List String :=
  if g.vehicles.isEmpty then [] else
  let ts := if eventDate g < "2026-08-01" then feesA else feesB
  vehicleTaxUnknown "licence fee" ts g ++ vehicleTaxUnmatched "licence fee" ts g
  ++ ["5200 licence fees: massKg read as tare; trailers, caravans and buses/trucks not modelled"]

/-- The table row a vehicle falls in (the fee of the first matching row; `[]` none). -/
def feeOf (ts : List VehicleTax) (v : Vehicle) : List Int := ((ts.filter (·.computes 2026 v)).take 1).map (·.fixed)
def cv (kg : Int) : Vehicle := { kind := "car", massKg := kg }
-- a 1,300 kg car: N$852 to 31.7.2026, N$936 from 1.8.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard feeOf feesA (cv 1300) == [852] && feeOf feesB (cv 1300) == [936]
-- the 1,250 kg edge: the 1001-1250 band in both tables; 1,251 kg the next
#guard feeOf feesA (cv 1250) == [804] && feeOf feesA (cv 1251) == [852]
#guard feeOf feesB (cv 1250) == [876] && feeOf feesB (cv 1251) == [936]
-- 3,500 kg: only the August 2026 table has a band
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard feeOf feesA (cv 3500) == [] && feeOf feesB (cv 3500) == [3324]
#guard feeOf feesA { kind := "motorcycle" } == [348] && feeOf feesB { kind := "motorcycle" } == [372]

end NaGlobal.Y2026
