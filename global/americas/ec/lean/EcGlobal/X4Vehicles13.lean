import TaxKernel.Global2

/-!
# EC 13: Impuesto a la propiedad de vehiculos motorizados (5200), generated (2026-11-23)

Kind `table_by_class`, input `vehicles`. SRI Impuestos vehiculares page, read 23.11.2026.
2025: SRI official page: property tax on motor vehicles on the SRI-registered appraisal, table [from, to, fixed USD, % of the excess] 0-4,000: 0.5 %; 4,000-8,000: USD 20 + 1 %; 8,000-12,000: USD 60 + 2 %; 12,000-16,000: USD 140 + 3 %; 16,000-20,000: USD 260 + 4 %; 20,000-24,000: USD 420 + 5 %; above 24,000: USD 620 + 6 %; the legal base was last reformed on 14.7.2025
2026: unchanged in 2026: the same SRI table for the 2026 fiscal year; the legal base was last reformed on 14.7.2025, before it
Parameters:


An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace EcGlobal.X4Vehicles13
open TaxKernel TaxKernel.Global

def name : String := "5200 Impuesto a la propiedad de vehiculos motorizados (X4)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def taxes25 : List VehicleTax :=
  [{ name := "Impuesto a la propiedad de vehiculos motorizados", parts := [(.value, { steps := [(0, 5), (4000, 10), (8000, 20), (12000, 30), (16000, 40), (20000, 50), (24000, 60)], den := 1000 })], statute := "Ley de Reforma Tributaria 2001 (S.R.O. 325), tarifa del impuesto a la propiedad de vehiculos motorizados (SRI, Impuestos vehiculares): 0.5 % to USD 4,000, 1 % to 8,000, 2 % to 12,000, 3 % to 16,000, 4 % to 20,000, 5 % to 24,000, 6 % above (fixed USD 0 / 20 / 60 / 140 / 260 / 420 / 620 + % of the excess)" }]

def taxes26 : List VehicleTax :=
  [{ name := "Impuesto a la propiedad de vehiculos motorizados", parts := [(.value, { steps := [(0, 5), (4000, 10), (8000, 20), (12000, 30), (16000, 40), (20000, 50), (24000, 60)], den := 1000 })], statute := "Ley de Reforma Tributaria 2001 (S.R.O. 325), tarifa del impuesto a la propiedad de vehiculos motorizados (SRI, Impuestos vehiculares): 0.5 % to USD 4,000, 1 % to 8,000, 2 % to 12,000, 3 % to 16,000, 4 % to 20,000, 5 % to 24,000, 6 % above (fixed USD 0 / 20 / 60 / 140 / 260 / 420 / 620 + % of the excess)" }]

def family25 : Family := { vehicleTaxFamily "Impuesto a la propiedad de vehiculos motorizados" taxes25 true with name := name }
def family26 : Family := { vehicleTaxFamily "Impuesto a la propiedad de vehiculos motorizados" taxes26 true with name := name }
/-- Vehicles a selected tax cannot compute (an attribute not given) and vehicles no tax selects: listed, never charged. -/
def notes25 (g : CanonGlobal) : List String := vehicleTaxUnknown "Impuesto a la propiedad de vehiculos motorizados" taxes25 g ++ vehicleTaxUnmatched "Impuesto a la propiedad de vehiculos motorizados" taxes25 g
def notes26 (g : CanonGlobal) : List String := vehicleTaxUnknown "Impuesto a la propiedad de vehiculos motorizados" taxes26 g ++ vehicleTaxUnmatched "Impuesto a la propiedad de vehiculos motorizados" taxes26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":3000,\"vehicleKind\":\"car\",\"fuel\":\"petrol\",\"firstRegYear\":2020}]}") == [15]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"fuel\":\"diesel\",\"firstRegYear\":2018}]}") == [100]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"fuel\":\"petrol\",\"firstRegYear\":2024}]}") == [980]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":4000,\"vehicleKind\":\"motorcycle\",\"firstRegYear\":2021}]}") == [20]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":3000,\"vehicleKind\":\"car\",\"fuel\":\"petrol\",\"firstRegYear\":2020}]}") == [15]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":10000,\"vehicleKind\":\"car\",\"fuel\":\"diesel\",\"firstRegYear\":2018}]}") == [100]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":30000,\"vehicleKind\":\"car\",\"fuel\":\"petrol\",\"firstRegYear\":2024}]}") == [980]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"assets\":[{\"kind\":\"vehicle\",\"value\":4000,\"vehicleKind\":\"motorcycle\",\"firstRegYear\":2021}]}") == [20]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end EcGlobal.X4Vehicles13
