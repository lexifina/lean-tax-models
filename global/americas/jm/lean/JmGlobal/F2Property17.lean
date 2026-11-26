import TaxKernel.Global2

/-!
# JM 17: Transfer tax on land and buildings (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`.
2025: PwC WWTS Jamaica individual other taxes reviewed 2025 (archived copy) and 29.9.2026 and Deloitte Highlights 2025 and 2026: transfer tax 2 % of the consideration (or market value) borne by the transferor, with a refund where it exceeds 37.5 % of the gain; stamp duty JMD 100 per document below JMD 500,000 and JMD 5,000 per document at or above it. Same in both years.
2026: PwC WWTS Jamaica individual other taxes reviewed 2025 (archived copy) and 29.9.2026 and Deloitte Highlights 2025 and 2026: transfer tax 2 % of the consideration (or market value) borne by the transferor, with a refund where it exceeds 37.5 % of the gain; stamp duty JMD 100 per document below JMD 500,000 and JMD 5,000 per document at or above it. Same in both years.
Parameters:
* transfer tax on land and buildings (transferor): 2 (2025) -> 2 (2026); Transfer Tax Act
* stamp duty per transfer document: None (2025) -> None (2026); Stamp Duty Act
* stamp duty per transfer document: None (2025) -> None (2026); Stamp Duty Act

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace JmGlobal.F2Property17
open TaxKernel TaxKernel.Global

def name : String := "4400 Transfer tax on land and buildings (F2)"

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
  [{ tax := "Transfer tax on land and buildings", side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 50 }, statute := "Transfer Tax Act (2 % borne by the transferor)" },
   { tax := "Stamp duty on the transfer document", unpriced := some "the stamp duty of JMD 100 / JMD 5,000 per document: who pays it is not in the research", statute := "Stamp Duty Act" },
   { tax := "Stamp duty on the transfer document", side := .seller, unpriced := some "the stamp duty of JMD 100 / JMD 5,000 per document: who pays it is not in the research", statute := "Stamp Duty Act" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Transfer tax on land and buildings", side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 50 }, statute := "Transfer Tax Act (2 % borne by the transferor)" },
   { tax := "Stamp duty on the transfer document", unpriced := some "the stamp duty of JMD 100 / JMD 5,000 per document: who pays it is not in the research", statute := "Stamp Duty Act" },
   { tax := "Stamp duty on the transfer document", side := .seller, unpriced := some "the stamp duty of JMD 100 / JMD 5,000 per document: who pays it is not in the research", statute := "Stamp Duty Act" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [20000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [20000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [20000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [20000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end JmGlobal.F2Property17
