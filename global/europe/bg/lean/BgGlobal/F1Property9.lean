import TaxKernel.Global2

/-!
# BG 9: Данък при придобиване на имущество (София) (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`. TEDB tax 739 (Sofia ordinance) on 1.1.2025 and 1.1.2026; PwC Bulgaria 2.8.2026.
2025: Sofia: onerous acquisition of real estate 3,0 % of the assessed value (ЗМДТ чл. 44-47, Sofia ordinance; TEDB tax 739 on 1.1.2025; PwC 2.8.2026: 0,1-3 % set by each municipality)
2026: Sofia 3,0 % unchanged: TEDB tax 739 identical on 1.1.2026
Parameters:
* Sofia tax on onerous acquisition of real estate: 3 (2025) -> 3 (2026); ЗМДТ чл. 44-47; Наредба на СОС (TEDB 739)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BgGlobal.F1Property9
open TaxKernel TaxKernel.Global

def name : String := "4400 Данък при придобиване на имущество (София) (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  []
def levies26 : List PropertyLevy :=
  []
def transfers25 : List TransferLevy :=
  [{ tax := "Данък при придобиване на имущество (3,0 %)", base := .fact .assessedValue, rate := { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "ЗМДТ чл. 44-47; Наредба на Столичния общински съвет (TEDB tax 739, the same on 1.1.2025 and 1.1.2026): 3,0 % of the assessed value, the acquirer pays" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Данък при придобиване на имущество (3,0 %)", base := .fact .assessedValue, rate := { bands := [{ rateNum := 3 }], rateDen := 100 }, statute := "ЗМДТ чл. 44-47; Наредба на Столичния общински съвет (TEDB tax 739, the same on 1.1.2025 and 1.1.2026): 3,0 % of the assessed value, the acquirer pays" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":800000,\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == [24000]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"assessedValue\":800000,\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == [24000]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end BgGlobal.F1Property9
