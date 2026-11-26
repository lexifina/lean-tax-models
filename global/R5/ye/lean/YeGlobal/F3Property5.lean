import TaxKernel.Global2

/-!
# YE 5: Transfer and registration taxes on immovable property (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`.
2025: Deloitte Yemen Highlights 2025 and 2026 (both updated January), Other taxes, same wording: there is no transfer tax and no stamp duty; a 1 % tax is imposed on the income from the sale of land, constructed property and land prepared for construction (read as 1 % of the sale price, paid by the seller).
2026: Deloitte Yemen Highlights 2025 and 2026 (both updated January), Other taxes, same wording: there is no transfer tax and no stamp duty; a 1 % tax is imposed on the income from the sale of land, constructed property and land prepared for construction (read as 1 % of the sale price, paid by the seller).
Parameters:
* tax on the sale of land and buildings (sale price): 1 (2025) -> 1 (2026); Real estate tax law (Deloitte: Real property tax)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace YeGlobal.F3Property5
open TaxKernel TaxKernel.Global

def name : String := "4400 Transfer and registration taxes on immovable property (F3)"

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
  [{ tax := "Transfer and registration taxes on immovable property", side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Real estate tax law (Deloitte: Real property tax)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Transfer and registration taxes on immovable property", side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Real estate tax law (Deloitte: Real property tax)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [10000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [10000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end YeGlobal.F3Property5
