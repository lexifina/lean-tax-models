import TaxKernel.Global2

/-!
# BB 16: Property transfer tax and stamp duty on the sale of real property (4400), generated (2026-11-23)

Kind `flat_on_base`, input `property`. (2026-11-23 RW2).
2025: RW2: the seller (vendor) pays the property transfer tax and the stamp duty (Withers, reviewed 1.2.2022: "Transfer taxes and stamp duty are paid by the seller"; Property Transfer Tax Act Cap. 84A taxes the transferor). Rates 2.5 % over BBD 150,000 with a building; stamp duty 1 %. No 2026 measure (Budget 2026 lists screened). Model: transfers[].price with payer = seller; buyer owes nothing under these two taxes. (secondary, 2022).
2026: RW2: the seller (vendor) pays the property transfer tax and the stamp duty (Withers, reviewed 1.2.2022: "Transfer taxes and stamp duty are paid by the seller"; Property Transfer Tax Act Cap. 84A taxes the transferor). Rates 2.5 % over BBD 150,000 with a building; stamp duty 1 %. No 2026 measure (Budget 2026 lists screened). Model: transfers[].price with payer = seller; buyer owes nothing under these two taxes. (secondary, 2022).
Parameters:
* property transfer tax on land with a building (above BBD 150,000): [[150000, '0'], [-1, '2.5']] (2025) -> [[150000, '0'], [-1, '2.5']] (2026); Property Transfer Tax Act Cap. 84A
* property transfer tax on land with no building: 2.5 (2025) -> 2.5 (2026); Property Transfer Tax Act Cap. 84A
* stamp duty on the sale of real estate: 1 (2025) -> 1 (2026); Stamp Duty Act Cap. 91

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace BbGlobal.Y2Property16
open TaxKernel TaxKernel.Global

def name : String := "4400 Property transfer tax and stamp duty on the sale of real property (Y2)"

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
  [{ tax := "Property transfer tax (land with a building)", conds := [.prop (.use [.residential, .commercial, .industrial, .agricultural])], side := .seller, rate := { bands := [{ upTo := 150000 }, { rateNum := 1 }], rateDen := 40 }, statute := "Property Transfer Tax Act Cap. 84A (seller: 2.5 % of the consideration above BBD 150,000, land with a building)" },
   { tax := "Property transfer tax (land with no building)", conds := [.prop (.use [.vacant])], side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 40 }, statute := "Property Transfer Tax Act Cap. 84A (seller: 2.5 % of the consideration, land with no building)" },
   { tax := "Stamp duty on the sale of real estate", side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Stamp Duty Act Cap. 91 (seller: BBD 10 per BBD 1,000 or part thereof, 1 %)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Property transfer tax (land with a building)", conds := [.prop (.use [.residential, .commercial, .industrial, .agricultural])], side := .seller, rate := { bands := [{ upTo := 150000 }, { rateNum := 1 }], rateDen := 40 }, statute := "Property Transfer Tax Act Cap. 84A (seller: 2.5 % of the consideration above BBD 150,000, land with a building)" },
   { tax := "Property transfer tax (land with no building)", conds := [.prop (.use [.vacant])], side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 40 }, statute := "Property Transfer Tax Act Cap. 84A (seller: 2.5 % of the consideration, land with no building)" },
   { tax := "Stamp duty on the sale of real estate", side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 100 }, statute := "Stamp Duty Act Cap. 91 (seller: BBD 10 per BBD 1,000 or part thereof, 1 %)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"use\":\"residential\",\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [21250, 10000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"use\":\"vacant\",\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [25000, 10000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [10000]
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"use\":\"residential\",\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [21250, 10000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"use\":\"vacant\",\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [25000, 10000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [10000]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end BbGlobal.Y2Property16
