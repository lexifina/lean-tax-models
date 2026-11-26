import TaxKernel.Global2

/-!
# YE 4: ضريبة العقارات (Real property tax) (4100), generated (2026-11-23)

Kind `flat_on_base`, input `property`. Deloitte Yemen Highlights 2025 and 2026.
2025: Deloitte Yemen Highlights 2025 and 2026 (both updated January), Other taxes, same wording: an annual real property tax equal to one month's rent is imposed on the rental value of real property, i.e. one twelfth of the annual rental value.
2026: Deloitte Yemen Highlights 2025 and 2026 (both updated January), Other taxes, same wording: an annual real property tax equal to one month's rent is imposed on the rental value of real property, i.e. one twelfth of the annual rental value.
Parameters:
* annual real property tax on the rental value: 100 (2025) -> 100 (2026); Real estate tax law (Deloitte)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace YeGlobal.F3Property4
open TaxKernel TaxKernel.Global

def name : String := "4100 ضريبة العقارات (Real property tax) (F3)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  [{ tax := "ضريبة العقارات (Real property tax)", base := .rentalValue, ratioNum := 1, ratioDen := 12, rate := { bands := [{ rateNum := 1 }], rateDen := 1 }, statute := "Real estate tax law: one month of the rent (1/12 of the annual rental value) a year (Deloitte Yemen 2025 and 2026)" }]
def levies26 : List PropertyLevy :=
  [{ tax := "ضريبة العقارات (Real property tax)", base := .rentalValue, ratioNum := 1, ratioDen := 12, rate := { bands := [{ rateNum := 1 }], rateDen := 1 }, statute := "Real estate tax law: one month of the rent (1/12 of the annual rental value) a year (Deloitte Yemen 2025 and 2026)" }]
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000}}") == [83333]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000}}") == [83333]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end YeGlobal.F3Property4
