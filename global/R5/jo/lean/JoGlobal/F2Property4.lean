import TaxKernel.Global2

/-!
# JO 4: ضريبة الأبنية والأراضي داخل مناطق البلديات (Law 11/1954) (4100), generated (2026-11-23)

Kind `flat_on_base`, input `property`.
2025: Buildings tax within municipal areas (Law 11/1954): Deloitte Jordan Highlights 2025 and 2026 (both updated January), same wording: 15 % of the estimated annual rental value. PwC 5.7.2026 adds that the municipality assesses it by location and size and, for buildings, by annual rental value. 2025 and 2026 equal. The land tax on vacant land and the art. 14 exemptions are outside these sources and not in the params.
2026: Buildings tax within municipal areas (Law 11/1954): Deloitte Jordan Highlights 2025 and 2026 (both updated January), same wording: 15 % of the estimated annual rental value. PwC 5.7.2026 adds that the municipality assesses it by location and size and, for buildings, by annual rental value. 2025 and 2026 equal. The land tax on vacant land and the art. 14 exemptions are outside these sources and not in the params.
Parameters:
* buildings tax on the estimated annual rental value: 15 (2025) -> 15 (2026); Law 11/1954 on buildings and land tax within municipal areas

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace JoGlobal.F2Property4
open TaxKernel TaxKernel.Global

def name : String := "4100 ضريبة الأبنية والأراضي داخل مناطق البلديات (Law 11/1954) (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  [{ tax := "ضريبة الأبنية والأراضي داخل مناطق البلديات (Law 11/1954)", base := .rentalValue, rate := { bands := [{ rateNum := 3 }], rateDen := 20 }, statute := "Law 11/1954 on buildings and land tax within municipal areas" }]
def levies26 : List PropertyLevy :=
  [{ tax := "ضريبة الأبنية والأراضي داخل مناطق البلديات (Law 11/1954)", base := .rentalValue, rate := { bands := [{ rateNum := 3 }], rateDen := 20 }, statute := "Law 11/1954 on buildings and land tax within municipal areas" }]
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000}}") == [150000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000}}") == [150000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end JoGlobal.F2Property4
