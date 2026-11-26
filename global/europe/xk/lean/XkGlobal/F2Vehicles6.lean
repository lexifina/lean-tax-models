import TaxKernel.Global2

/-!
# XK 6: Taksa rrugore dhe ekologjike e automjeteve (5200), generated (2026-11-23)

Kind `table_by_class`, input `vehicles`. Ligji 04/L-117 read in kosovo-law; laws of 2025-01..2026-11-10 screened, none amends it.
2025: Ligji 04/L-117: road tax EUR 40 / 90 and ecological tax EUR 10 / 30 a year by gross weight (under 3.5 t / 3.5 t and above); motorcycles, agricultural tractors and listed machines exempt
2026: unchanged in 2026: no law of 2025-26 amends 04/L-117 (kosovo-law laws.csv screened to 10.11.2026; PwC Kosovo 7.8.2026)
Parameters:


An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace XkGlobal.F2Vehicles6
open TaxKernel TaxKernel.Global

def name : String := "5200 Taksa rrugore dhe ekologjike e automjeteve (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def taxes25 : List VehicleTax :=
  [{ name := "Taksa rrugore dhe ekologjike e automjeteve (exempt)", kinds := ["motorcycle", "tractor"], statute := "Ligji 04/L-117 për taksën rrugore dhe ekologjike të automjeteve neni 8, Shtojca A (motorcycles and agricultural tractors exempt)" },
   { name := "Taksa rrugore dhe ekologjike e automjeteve", «when» := [(.massKg, -1, 3499)], fixed := 50, statute := "Ligji 04/L-117 për taksën rrugore dhe ekologjike të automjeteve neni 3 Shtojca B (road tax, under 3.5 t: EUR 40) + neni 4 Shtojca C (ecological tax, under 3.5 t: EUR 10)" },
   { name := "Taksa rrugore dhe ekologjike e automjeteve", «when» := [(.massKg, 3499, -1)], fixed := 120, statute := "Ligji 04/L-117 për taksën rrugore dhe ekologjike të automjeteve neni 3 Shtojca B (road tax, 3.5 t and above: EUR 90) + neni 4 Shtojca C (ecological tax: EUR 30)" }]

def taxes26 : List VehicleTax :=
  [{ name := "Taksa rrugore dhe ekologjike e automjeteve (exempt)", kinds := ["motorcycle", "tractor"], statute := "Ligji 04/L-117 për taksën rrugore dhe ekologjike të automjeteve neni 8, Shtojca A (motorcycles and agricultural tractors exempt)" },
   { name := "Taksa rrugore dhe ekologjike e automjeteve", «when» := [(.massKg, -1, 3499)], fixed := 50, statute := "Ligji 04/L-117 për taksën rrugore dhe ekologjike të automjeteve neni 3 Shtojca B (road tax, under 3.5 t: EUR 40) + neni 4 Shtojca C (ecological tax, under 3.5 t: EUR 10)" },
   { name := "Taksa rrugore dhe ekologjike e automjeteve", «when» := [(.massKg, 3499, -1)], fixed := 120, statute := "Ligji 04/L-117 për taksën rrugore dhe ekologjike të automjeteve neni 3 Shtojca B (road tax, 3.5 t and above: EUR 90) + neni 4 Shtojca C (ecological tax: EUR 30)" }]

def family25 : Family := { vehicleTaxFamily "Taksa rrugore dhe ekologjike e automjeteve" taxes25 true with name := name }
def family26 : Family := { vehicleTaxFamily "Taksa rrugore dhe ekologjike e automjeteve" taxes26 true with name := name }
/-- Vehicles a selected tax cannot compute (an attribute not given) and vehicles no tax selects: listed, never charged. -/
def notes25 (g : CanonGlobal) : List String := vehicleTaxUnknown "Taksa rrugore dhe ekologjike e automjeteve" taxes25 g ++ vehicleTaxUnmatched "Taksa rrugore dhe ekologjike e automjeteve" taxes25 g
def notes26 (g : CanonGlobal) : List String := vehicleTaxUnknown "Taksa rrugore dhe ekologjike e automjeteve" taxes26 g ++ vehicleTaxUnmatched "Taksa rrugore dhe ekologjike e automjeteve" taxes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == [50]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"truck\",\"massKg\":12000,\"firstRegYear\":2015,\"fuel\":\"diesel\"}]}") == [120]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"motorcycle\",\"engineCcm\":600,\"firstRegYear\":2020}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == [50]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"truck\",\"massKg\":12000,\"firstRegYear\":2015,\"fuel\":\"diesel\"}]}") == [120]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"motorcycle\",\"engineCcm\":600,\"firstRegYear\":2020}]}") == [0]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end XkGlobal.F2Vehicles6
