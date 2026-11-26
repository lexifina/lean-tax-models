import TaxKernel.Global2

/-!
# TT 8: Property tax (residential) (4100), generated (2026-11-23)

Kind `flat_on_base`, input `property`. RESEARCH_ERRATA R21 tt 8 (the ledger row to keep).
2025: 2025 parameters from PwC WWTS Trinidad and Tobago corporate other taxes reviewed 24.9.2025 (copy of 16.12.2025): the Property Tax Act taxes the annual taxable value (the annual rental value assessed by the Commissioner of Valuations less 10 % for voids; where no rental value is available, capital cost x 3.5 % for residential property); rates residential 2 %, agricultural 1 %, commercial 5 %, industrial plant and machinery in a building 6 %, outside a building 3 %, but only the residential tax had been implemented. The Act is repealed from 1.1.2026 (Finance Act 2025 ss. 17, 23(1), read by R6), so nothing is due in 2026. for the 2025 rates.
2026: Property Tax Act repealed from 1.1.2026 (Finance Act 2025 ss. 17, 23(1), read): nothing due in 2026
Parameters:
* residential property tax on the annual taxable value (ARV less 10 % voids): 2 (2025) -> None (2026, from 2026-01-01); Property Tax Act Chap. 76:04; repealed by Finance Act 2025 ss. 17, 23(1)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace TtGlobal.F2Property8
open TaxKernel TaxKernel.Global

def name : String := "4100 Property tax (residential) (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def levies25 : List PropertyLevy :=
  [{ tax := "Property tax (residential)", base := .rentalValue, ratioNum := 9, ratioDen := 10, conds := [.use [.residential]], rate := { bands := [{ rateNum := 1 }], rateDen := 50 }, statute := "Property Tax Act Chap. 76:04 (residential 2 % of the annual rental value less 10 % for voids)" }]
def levies26 : List PropertyLevy :=
  []
def transfers25 : List TransferLevy :=
  []
def transfers26 : List TransferLevy :=
  []

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"rentalValue\":1000000,\"use\":\"residential\"}}") == [18000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length == 0

end TtGlobal.F2Property8
