import TaxKernel.Global2

/-!
# BY 11: Налог на недвижимость (4100), generated (2026-11-23)

Kind `flat_on_base`, input `property`. (2026-11-23): Tax Code ch. 25 in the 2026 text (pravo.by) and the 2025-06-14 copy.
2025: Tax Code ch. 25: art. 230 rates unchanged (individuals 0.1 % of the calculated value; organisations 1 %; councils may double); the base for individuals is the calculated value per m2 of Prilozhenie 28-323 times area. Prilozhenie 323 (added by Law 127-Z from 1.1.2026) updates the value per m2 (Minsk house 816 -> 871, apartment 1020 -> 1089, garage 374 -> 399, dacha 623 -> 665, other 1983 -> 2116) and for individuals multiplies it by 1, 2, 3 above area thresholds (house 200/300 m2, apartment 150/250 m2, dacha 200/400 m2); joint owners pay with a factor 0.5 each. Reference municipality: Minsk city (Minsk value row).
2026: Tax Code ch. 25: art. 230 rates unchanged (individuals 0.1 % of the calculated value; organisations 1 %; councils may double); the base for individuals is the calculated value per m2 of Prilozhenie 28-323 times area. Prilozhenie 323 (added by Law 127-Z from 1.1.2026) updates the value per m2 (Minsk house 816 -> 871, apartment 1020 -> 1089, garage 374 -> 399, dacha 623 -> 665, other 1983 -> 2116) and for individuals multiplies it by 1, 2, 3 above area thresholds (house 200/300 m2, apartment 150/250 m2, dacha 200/400 m2); joint owners pay with a factor 0.5 each. Reference municipality: Minsk city (Minsk value row).
Parameters:
* real estate tax individuals rate on calculated value: 0.1 (2025) -> 0.1 (2026); Tax Code art. 230 item 1.2
* real estate tax organisations rate: 1 (2025) -> 1 (2026); Tax Code art. 230 item 1.1

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace ByGlobal.X1Property11
open TaxKernel TaxKernel.Global

def name : String := "4100 Налог на недвижимость (X1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  [{ tax := "Налог на недвижимость (физические лица)", base := .assessedValue, rate := { bands := [{ rateNum := 1 }], rateDen := 1000 }, entity := some .household, statute := "Налоговый кодекс Республики Беларусь, Особенная часть, ст. 229, 230 art. 230 item 1.2: 0.1 % of the calculated value (individuals)" },
   { tax := "Налог на недвижимость (организации)", base := .assessedValue, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, entity := some .company, statute := "Налоговый кодекс Республики Беларусь, Особенная часть, ст. 229, 230 art. 230 item 1.1: 1 % of the calculated value of buildings and structures (organisations)" }]
def levies26 : List PropertyLevy :=
  [{ tax := "Налог на недвижимость (физические лица)", base := .assessedValue, rate := { bands := [{ rateNum := 1 }], rateDen := 1000 }, entity := some .household, statute := "Налоговый кодекс Республики Беларусь, Особенная часть, ст. 229, 230 art. 230 item 1.2: 0.1 % of the calculated value (individuals)" },
   { tax := "Налог на недвижимость (организации)", base := .assessedValue, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, entity := some .company, statute := "Налоговый кодекс Республики Беларусь, Особенная часть, ст. 229, 230 art. 230 item 1.1: 1 % of the calculated value of buildings and structures (organisations)" }]
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000}}") == [1000]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"entity\":\"company\",\"company\":{},\"property\":{\"assessedValue\":1000000}}") == [10000]
#guard dues family25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":1000000}}") == [1000]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{},\"property\":{\"assessedValue\":1000000}}") == [10000]
#guard dues family26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"x1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"x1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end ByGlobal.X1Property11
