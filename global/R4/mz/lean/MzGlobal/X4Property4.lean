import TaxKernel.Global2

/-!
# MZ 4: Imposto sobre a Sisa (property transfer tax) (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`. PwC WWTS Mozambique other taxes, reviewed 11.8.2026.
2025: PwC WWTS Mozambique (reviewed 11.8.2026): property transfer tax SISA 2 % of the selling price of the building (10 % when the beneficiary lives in a privileged-tax country), land excluded (state-owned); in areas outside municipalities it is collected by the national tax authority. Stamp duty Code: ad valorem 0.03-50 % on the document amount or fixed MZN 0.50-5,000, borne by the person with the economic interest, on real-estate acquisition and lease, share transfers, credit and guarantees (general table not read). The guide names no 2026 change. first-home or new-build reliefs not stated.
2026: unchanged in 2026: PwC WWTS Mozambique (reviewed 11.8.2026) names no 2026 change to the SISA rate or to the stamp duty table
Parameters:
* SISA property transfer tax on buildings: 2 (2025) -> 2 (2026); Codigo do SISA
* SISA property transfer tax on buildings (privileged regime): 10 (2025) -> 10 (2026); Codigo do SISA

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MzGlobal.X4Property4
open TaxKernel TaxKernel.Global

def name : String := "4400 Imposto sobre a Sisa (property transfer tax) (X4)"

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
  [{ tax := "Imposto sobre a Sisa (property transfer tax)", conds := [.buyerType ["individual", "company", "resident", "nonResident"]], rate := { bands := [{ rateNum := 1 }], rateDen := 50 }, statute := "Codigo do SISA: 2 % of the selling price of the building (PwC Mozambique, reviewed 11.8.2026)" },
   { tax := "Imposto sobre a Sisa (property transfer tax) (privileged-tax regime buyer)", conds := [.buyerType ["privilegedRegime"]], rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Codigo do SISA: 10 % when the beneficiary lives in a privileged-tax regime country (PwC Mozambique, reviewed 11.8.2026)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Imposto sobre a Sisa (property transfer tax)", conds := [.buyerType ["individual", "company", "resident", "nonResident"]], rate := { bands := [{ rateNum := 1 }], rateDen := 50 }, statute := "Codigo do SISA: 2 % of the selling price of the building (PwC Mozambique, reviewed 11.8.2026)" },
   { tax := "Imposto sobre a Sisa (property transfer tax) (privileged-tax regime buyer)", conds := [.buyerType ["privilegedRegime"]], rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Codigo do SISA: 10 % when the beneficiary lives in a privileged-tax regime country (PwC Mozambique, reviewed 11.8.2026)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"buyerType\":\"individual\"}]}}") == [20000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"buyerType\":\"privilegedRegime\"}]}}") == [100000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"buyerType\":\"individual\"}]}}") == [20000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"buyerType\":\"privilegedRegime\"}]}}") == [100000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end MzGlobal.X4Property4
