import TaxKernel.Global2

/-!
# MD 6: Taxa pentru folosirea drumurilor (5200), generated (2026-11-23)

Kind `table_by_class`, input `vehicles`. Codul fiscal consolidated text of 20.11.2026, titlul IX anexa nr. 1.
2025: Codul fiscal titlul IX anexa 1: cars by engine capacity 0.60 / 0.90 / 1.2 / 1.5 / 1.8 lei per cm3 (up to 2000 / 3000 / 4000 / 5000 / above), motorcycles 300 / 600 lei (up to / above 500 cm3), electric mopeds and motorcycles 300 / 600 lei
2026: from 1.1.2026 fully electric cars by total mass, 0.60 / 0.90 / 1.20 / 1.50 / 1.80 lei per kg (up to 1500 / 2500 / 3500 / 4500 kg / above; pct. 2^1, Legea 212/2023); the rest unchanged
Parameters:


An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MdGlobal.F2Vehicles6
open TaxKernel TaxKernel.Global

def name : String := "5200 Taxa pentru folosirea drumurilor (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def taxes25 : List VehicleTax :=
  [{ name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, -1, 2000)], parts := [(.engineCcm, { steps := [(0, 3)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 0-2000: lei 0.60 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 2000, 3000)], parts := [(.engineCcm, { steps := [(0, 9)], den := 10 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 2001-3000: lei 0.90 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 3000, 4000)], parts := [(.engineCcm, { steps := [(0, 6)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 3001-4000: lei 1.2 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 4000, 5000)], parts := [(.engineCcm, { steps := [(0, 3)], den := 2 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 4001-5000: lei 1.5 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 5000, -1)], parts := [(.engineCcm, { steps := [(0, 9)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 5001-above: lei 1.8 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.electric], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2: a fully electric car has no engine capacity (pct. 2^1 applies only from 1.1.2026)" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["moped"], fuels := [.electric], fixed := 300, statute := "Codul fiscal titlul IX anexa nr. 1 pct. 1^1: electric moped 300 lei" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["motorcycle"], fuels := [.electric], fixed := 600, statute := "Codul fiscal titlul IX anexa nr. 1 pct. 1^1: electric motorcycle 600 lei" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["motorcycle"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, -1, 500)], fixed := 300, statute := "Codul fiscal titlul IX anexa nr. 1 pct. 1: motorcycle up to 500 cm3, 300 lei" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["motorcycle"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 500, -1)], fixed := 600, statute := "Codul fiscal titlul IX anexa nr. 1 pct. 1: motorcycle above 500 cm3, 600 lei" }]

def taxes26 : List VehicleTax :=
  [{ name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, -1, 2000)], parts := [(.engineCcm, { steps := [(0, 3)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 0-2000: lei 0.60 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 2000, 3000)], parts := [(.engineCcm, { steps := [(0, 9)], den := 10 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 2001-3000: lei 0.90 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 3000, 4000)], parts := [(.engineCcm, { steps := [(0, 6)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 3001-4000: lei 1.2 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 4000, 5000)], parts := [(.engineCcm, { steps := [(0, 3)], den := 2 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 4001-5000: lei 1.5 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 5000, -1)], parts := [(.engineCcm, { steps := [(0, 9)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2 (autoturisme, capacitatea cilindrică): engineCcm 5001-above: lei 1.8 per cm3" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.electric], «when» := [(.massKg, -1, 1500)], parts := [(.massKg, { steps := [(0, 3)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2^1 (autoturisme complet electrice, masa totală; Legea 212/2023, from 1.1.2026): massKg 0-1500: lei 0.60 per kg" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.electric], «when» := [(.massKg, 1500, 2500)], parts := [(.massKg, { steps := [(0, 9)], den := 10 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2^1 (autoturisme complet electrice, masa totală; Legea 212/2023, from 1.1.2026): massKg 1501-2500: lei 0.90 per kg" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.electric], «when» := [(.massKg, 2500, 3500)], parts := [(.massKg, { steps := [(0, 6)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2^1 (autoturisme complet electrice, masa totală; Legea 212/2023, from 1.1.2026): massKg 2501-3500: lei 1.20 per kg" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.electric], «when» := [(.massKg, 3500, 4500)], parts := [(.massKg, { steps := [(0, 3)], den := 2 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2^1 (autoturisme complet electrice, masa totală; Legea 212/2023, from 1.1.2026): massKg 3501-4500: lei 1.50 per kg" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["car"], fuels := [.electric], «when» := [(.massKg, 4500, -1)], parts := [(.massKg, { steps := [(0, 9)], den := 5 })], statute := "Codul fiscal titlul IX anexa nr. 1 pct. 2^1 (autoturisme complet electrice, masa totală; Legea 212/2023, from 1.1.2026): massKg 4501-above: lei 1.80 per kg" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["moped"], fuels := [.electric], fixed := 300, statute := "Codul fiscal titlul IX anexa nr. 1 pct. 1^1: electric moped 300 lei" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["motorcycle"], fuels := [.electric], fixed := 600, statute := "Codul fiscal titlul IX anexa nr. 1 pct. 1^1: electric motorcycle 600 lei" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["motorcycle"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, -1, 500)], fixed := 300, statute := "Codul fiscal titlul IX anexa nr. 1 pct. 1: motorcycle up to 500 cm3, 300 lei" },
   { name := "Taxa pentru folosirea drumurilor", kinds := ["motorcycle"], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other], «when» := [(.engineCcm, 500, -1)], fixed := 600, statute := "Codul fiscal titlul IX anexa nr. 1 pct. 1: motorcycle above 500 cm3, 600 lei" }]

def family25 : Family := { vehicleTaxFamily "Taxa pentru folosirea drumurilor" taxes25 true with name := name }
def family26 : Family := { vehicleTaxFamily "Taxa pentru folosirea drumurilor" taxes26 true with name := name }
/-- Vehicles a selected tax cannot compute (an attribute not given) and vehicles no tax selects: listed, never charged. -/
def notes25 (g : CanonGlobal) : List String := vehicleTaxUnknown "Taxa pentru folosirea drumurilor" taxes25 g ++ vehicleTaxUnmatched "Taxa pentru folosirea drumurilor" taxes25 g
def notes26 (g : CanonGlobal) : List String := vehicleTaxUnknown "Taxa pentru folosirea drumurilor" taxes26 g ++ vehicleTaxUnmatched "Taxa pentru folosirea drumurilor" taxes26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"fuel\":\"petrol\",\"engineCcm\":1600,\"firstRegYear\":2015}]}") == [960]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"fuel\":\"diesel\",\"engineCcm\":2500,\"firstRegYear\":2012}]}") == [2250]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"fuel\":\"electric\",\"massKg\":2100,\"firstRegYear\":2023}]}") == [0]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"motorcycle\",\"fuel\":\"petrol\",\"engineCcm\":650,\"firstRegYear\":2018}]}") == [600]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"moped\",\"fuel\":\"electric\",\"firstRegYear\":2022}]}") == [300]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"engineCcm\":1600,\"firstRegYear\":2015}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"engineCcm\":1600,\"firstRegYear\":2015}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"fuel\":\"petrol\",\"engineCcm\":1600,\"firstRegYear\":2015}]}") == [960]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"fuel\":\"diesel\",\"engineCcm\":2500,\"firstRegYear\":2012}]}") == [2250]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"fuel\":\"electric\",\"massKg\":2100,\"firstRegYear\":2023}]}") == [1890]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"motorcycle\",\"fuel\":\"petrol\",\"engineCcm\":650,\"firstRegYear\":2018}]}") == [600]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"moped\",\"fuel\":\"electric\",\"firstRegYear\":2022}]}") == [300]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"engineCcm\":1600,\"firstRegYear\":2015}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"engineCcm\":1600,\"firstRegYear\":2015}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end MdGlobal.F2Vehicles6
