import TaxKernel.Global2

/-!
# GD 16: Property transfer tax (4400), generated (2026-11-23)

Kind `table_by_class`, input `property`.
2025: Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: property transfer tax paid by the seller, 5 % on a transfer to a resident and 15 % to a non-resident, on values above XCD 20,000 (XCD 150,000 for a transfer by deed); non-resident purchasers also need an alien landholding licence at 10 % of the value.
2026: Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: property transfer tax paid by the seller, 5 % on a transfer to a resident and 15 % to a non-resident, on values above XCD 20,000 (XCD 150,000 for a transfer by deed); non-resident purchasers also need an alien landholding licence at 10 % of the value.
Parameters:
* property transfer tax (seller): transfer to a resident: 5 (2025) -> 5 (2026); Property Transfer Tax Act
* property transfer tax (seller): transfer to a non-resident: 15 (2025) -> 15 (2026); Property Transfer Tax Act
* property transfer tax threshold: None (2025) -> None (2026); Property Transfer Tax Act
* alien landholding licence: non-resident purchaser: 10 (2025) -> 10 (2026); Aliens Landholding Regulation Act

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace GdGlobal.F2Property16
open TaxKernel TaxKernel.Global

def name : String := "4400 Property transfer tax (F2)"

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
  [{ tax := "Property transfer tax (to a resident)", conds := [.priceAbove 150000, .buyerType ["individual", "company", "resident"]], side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Property Transfer Tax Act (seller, transfer to a resident 5 %, value above XCD 20,000 / 150,000 by deed)" },
   { tax := "Property transfer tax (to a non-resident)", conds := [.priceAbove 150000, .buyerType ["nonResident"]], side := .seller, rate := { bands := [{ rateNum := 3 }], rateDen := 20 }, statute := "Property Transfer Tax Act (seller, transfer to a non-resident 15 %)" },
   { tax := "Property transfer tax", conds := [.priceAbove 20000, .priceAtMost 150000], side := .seller, unpriced := some "a transfer by deed is taxed only above XCD 150,000: whether the transfer is by deed is not an input", statute := "Property Transfer Tax Act (threshold XCD 20,000; XCD 150,000 by deed)" },
   { tax := "Alien landholding licence", conds := [.buyerType ["nonResident"]], rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Aliens Landholding Regulation Act (licence 10 % of the value)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Property transfer tax (to a resident)", conds := [.priceAbove 150000, .buyerType ["individual", "company", "resident"]], side := .seller, rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Property Transfer Tax Act (seller, transfer to a resident 5 %, value above XCD 20,000 / 150,000 by deed)" },
   { tax := "Property transfer tax (to a non-resident)", conds := [.priceAbove 150000, .buyerType ["nonResident"]], side := .seller, rate := { bands := [{ rateNum := 3 }], rateDen := 20 }, statute := "Property Transfer Tax Act (seller, transfer to a non-resident 15 %)" },
   { tax := "Property transfer tax", conds := [.priceAbove 20000, .priceAtMost 150000], side := .seller, unpriced := some "a transfer by deed is taxed only above XCD 150,000: whether the transfer is by deed is not an input", statute := "Property Transfer Tax Act (threshold XCD 20,000; XCD 150,000 by deed)" },
   { tax := "Alien landholding licence", conds := [.buyerType ["nonResident"]], rate := { bands := [{ rateNum := 1 }], rateDen := 10 }, statute := "Aliens Landholding Regulation Act (licence 10 % of the value)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1150000,\"date\":\"2025-06-01\",\"buyerType\":\"individual\",\"role\":\"seller\"}]}}") == [57500]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1150000,\"date\":\"2025-06-01\",\"buyerType\":\"nonResident\",\"role\":\"seller\"}]}}") == [172500]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":150000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"buyerType\":\"nonResident\"}]}}") == [100000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1150000,\"date\":\"2026-06-01\",\"buyerType\":\"individual\",\"role\":\"seller\"}]}}") == [57500]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1150000,\"date\":\"2026-06-01\",\"buyerType\":\"nonResident\",\"role\":\"seller\"}]}}") == [172500]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":150000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"buyerType\":\"nonResident\"}]}}") == [100000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end GdGlobal.F2Property16
