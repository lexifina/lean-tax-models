import TaxKernel.Global2

/-!
# VC 16: Stamp duty and transfer taxes on real property (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`.
2025: Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026;'s screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: transfer tax on the sale of immovable property 5 % for both the buyer and the seller. The Aliens Land Holding licence is outside this source.
2026: Deloitte Highlights 2026 (updated January 2026; the 2025 edition is not published for this country) gives the law at the start of 2026;'s screen of the budget statements (2026, and FY2025/26 where listed) found no measure on it, so the 2025 value is read as the same: transfer tax on the sale of immovable property 5 % for both the buyer and the seller. The Aliens Land Holding licence is outside this source.
Parameters:
* transfer tax on the sale of immovable property: buyer and seller each (buyer): 5 (2025) -> 5 (2026); Stamp Act (transfer tax)
* transfer tax on the sale of immovable property: buyer and seller each (seller): 5 (2025) -> 5 (2026); Stamp Act (transfer tax)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace VcGlobal.F2Property16
open TaxKernel TaxKernel.Global

def name : String := "4400 Stamp duty and transfer taxes on real property (F2)"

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
  [{ tax := "Stamp duty and transfer taxes on real property", rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Stamp Act (transfer tax)" },
   { tax := "Stamp duty and transfer taxes on real property", side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Stamp Act (transfer tax)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Stamp duty and transfer taxes on real property", rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Stamp Act (transfer tax)" },
   { tax := "Stamp duty and transfer taxes on real property", side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Stamp Act (transfer tax)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == [50000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [50000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == [50000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [50000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end VcGlobal.F2Property16
