import TaxKernel.Global2

/-!
# LI 5: Motorfahrzeugsteuer (5200), generated (2026-11-23)

Kind `table_by_class`, input `vehicles`. (R22): Motorfahrzeugsteuergesetz LR 641.51, version in force since 1.10.2019 (LGBl. 2019/222), current on the Lilex list of 4.11.2026.
2025: Motorfahrzeugsteuergesetz (LR 641.51) Art. 12 Abs. 1: passenger cars CHF 114.10 up to 1,000 kg total weight, CHF 29.65 per 100 kg from 1,001 to 2,000 kg, CHF 34.25 per 100 kg from 2,001 kg; electric, solar, hybrid and natural-gas vehicles exempt (Art. 4); read at liechtenstein-law HEAD
2026: unchanged in 2026: the version in force since 1.10.2019 (LGBl. 2019/222) is the current one on the Lilex in-force list of 4.11.2026, so no 2025-26 amendment
Parameters:


An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace LiGlobal.X1Vehicles5
open TaxKernel TaxKernel.Global

def name : String := "5200 Motorfahrzeugsteuer (X1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def taxes25 : List VehicleTax :=
  [{ name := "Motorfahrzeugsteuer (befreit)", kinds := ["car"], fuels := [.electric, .hybrid, .pluginHybrid, .cng, .hydrogen], statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51) Art. 4 Bst. d, e: electric, solar, hybrid and natural-gas vehicles exempt" },
   { name := "Motorfahrzeugsteuer", kinds := ["car"], fuels := [.petrol, .diesel, .lpg, .other], «when» := [(.massKg, -1, 1000)], fixed := 114, statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51) Art. 12 Abs. 1 Bst. a: CHF 114.10 a year up to 1,000 kg total weight (whole francs, rounded down)" },
   { name := "Motorfahrzeugsteuer", kinds := ["car"], fuels := [.petrol, .diesel, .lpg, .other], «when» := [(.massKg, 1000, 2000)], parts := [(.massKg, { step := 100, steps := [(0, 2965)], den := 10000 })], statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51) Art. 12 Abs. 1 Bst. b: CHF 29.65 per 100 kg of total weight, 1,001 to 2,000 kg, rounded up to 100 kg (whole francs, rounded down)" },
   { name := "Motorfahrzeugsteuer", kinds := ["car"], fuels := [.petrol, .diesel, .lpg, .other], «when» := [(.massKg, 2000, -1)], parts := [(.massKg, { step := 100, steps := [(0, 3425)], den := 10000 })], statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51) Art. 12 Abs. 1 Bst. c: CHF 34.25 per 100 kg of total weight from 2,001 kg, rounded up to 100 kg (whole francs, rounded down)" }]

def taxes26 : List VehicleTax :=
  [{ name := "Motorfahrzeugsteuer (befreit)", kinds := ["car"], fuels := [.electric, .hybrid, .pluginHybrid, .cng, .hydrogen], statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51) Art. 4 Bst. d, e: electric, solar, hybrid and natural-gas vehicles exempt" },
   { name := "Motorfahrzeugsteuer", kinds := ["car"], fuels := [.petrol, .diesel, .lpg, .other], «when» := [(.massKg, -1, 1000)], fixed := 114, statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51) Art. 12 Abs. 1 Bst. a: CHF 114.10 a year up to 1,000 kg total weight (whole francs, rounded down)" },
   { name := "Motorfahrzeugsteuer", kinds := ["car"], fuels := [.petrol, .diesel, .lpg, .other], «when» := [(.massKg, 1000, 2000)], parts := [(.massKg, { step := 100, steps := [(0, 2965)], den := 10000 })], statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51) Art. 12 Abs. 1 Bst. b: CHF 29.65 per 100 kg of total weight, 1,001 to 2,000 kg, rounded up to 100 kg (whole francs, rounded down)" },
   { name := "Motorfahrzeugsteuer", kinds := ["car"], fuels := [.petrol, .diesel, .lpg, .other], «when» := [(.massKg, 2000, -1)], parts := [(.massKg, { step := 100, steps := [(0, 3425)], den := 10000 })], statute := "Gesetz über die Motorfahrzeugsteuer (LR 641.51) Art. 12 Abs. 1 Bst. c: CHF 34.25 per 100 kg of total weight from 2,001 kg, rounded up to 100 kg (whole francs, rounded down)" }]

def family25 : Family := { vehicleTaxFamily "Motorfahrzeugsteuer" taxes25 true with name := name }
def family26 : Family := { vehicleTaxFamily "Motorfahrzeugsteuer" taxes26 true with name := name }
/-- Vehicles a selected tax cannot compute (an attribute not given) and vehicles no tax selects: listed, never charged. -/
def notes25 (g : CanonGlobal) : List String := vehicleTaxUnknown "Motorfahrzeugsteuer" taxes25 g ++ vehicleTaxUnmatched "Motorfahrzeugsteuer" taxes25 g
def notes26 (g : CanonGlobal) : List String := vehicleTaxUnknown "Motorfahrzeugsteuer" taxes26 g ++ vehicleTaxUnmatched "Motorfahrzeugsteuer" taxes26 g

#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":900,\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == [114]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2018,\"fuel\":\"diesel\"}]}") == [444]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":2500,\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == [856]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2022,\"fuel\":\"electric\"}]}") == [0]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2018}]}") == []
#guard (notes25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2018}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == []
#guard (notes25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"motorcycle\",\"engineCcm\":600,\"firstRegYear\":2020,\"fuel\":\"petrol\"}]}") == []
#guard (notes25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"motorcycle\",\"engineCcm\":600,\"firstRegYear\":2020,\"fuel\":\"petrol\"}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":900,\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == [114]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2018,\"fuel\":\"diesel\"}]}") == [444]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":2500,\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == [856]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2022,\"fuel\":\"electric\"}]}") == [0]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2018}]}") == []
#guard (notes26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"massKg\":1500,\"firstRegYear\":2018}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}") == []
#guard (notes26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"firstRegYear\":2018,\"fuel\":\"petrol\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"motorcycle\",\"engineCcm\":600,\"firstRegYear\":2020,\"fuel\":\"petrol\"}]}") == []
#guard (notes26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"motorcycle\",\"engineCcm\":600,\"firstRegYear\":2020,\"fuel\":\"petrol\"}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end LiGlobal.X1Vehicles5
