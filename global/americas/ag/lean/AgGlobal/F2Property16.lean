import TaxKernel.Global2

/-!
# AG 16: Stamp tax on the sale of real property (4400), generated (2026-11-23)

Kind `table_by_class`, input `property`.
2025: Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: stamp tax on the sale of real property 7.5 % for the seller and 2.5 % for the purchaser on the value; a non-resident purchaser also needs an alien landholding licence at 5 % of the value; non-resident sellers pay a further 5 % stamp tax on the appreciation.
2026: Deloitte Highlights 2025 (updated January 2025) and 2026 (updated January 2026) print the same text: stamp tax on the sale of real property 7.5 % for the seller and 2.5 % for the purchaser on the value; a non-resident purchaser also needs an alien landholding licence at 5 % of the value; non-resident sellers pay a further 5 % stamp tax on the appreciation.
Parameters:
* stamp tax on the sale of real property: seller: 7.5 (2025) -> 7.5 (2026); Stamp Act Cap. 410
* stamp tax on the sale of real property: purchaser: 2.5 (2025) -> 2.5 (2026); Stamp Act Cap. 410
* alien landholding licence: non-resident purchaser: 5 (2025) -> 5 (2026); Non-Citizens Landholding Regulation Act
* stamp tax on the appreciation: non-resident seller: None (2025) -> None (2026); Stamp Act Cap. 410

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace AgGlobal.F2Property16
open TaxKernel TaxKernel.Global

def name : String := "4400 Stamp tax on the sale of real property (F2)"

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
  [{ tax := "Stamp tax on the sale of real property (seller)", side := .seller, rate := { bands := [{ rateNum := 3 }], rateDen := 40 }, statute := "Stamp Act Cap. 410 (seller 7.5 %)" },
   { tax := "Stamp tax on the sale of real property (purchaser)", rate := { bands := [{ rateNum := 1 }], rateDen := 40 }, statute := "Stamp Act Cap. 410 (purchaser 2.5 %)" },
   { tax := "Alien landholding licence", conds := [.buyerType ["nonResident"]], rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Non-Citizens Landholding Regulation Act (licence 5 % of the value)" },
   { tax := "Stamp tax on the appreciation (non-resident seller)", side := .seller, unpriced := some "a non-resident seller's 5 % on the appreciation: the gain and the seller's residence are not inputs", statute := "Stamp Act Cap. 410 (non-resident seller 5 % of the appreciation)" }]
def transfers26 : List TransferLevy :=
  [{ tax := "Stamp tax on the sale of real property (seller)", side := .seller, rate := { bands := [{ rateNum := 3 }], rateDen := 40 }, statute := "Stamp Act Cap. 410 (seller 7.5 %)" },
   { tax := "Stamp tax on the sale of real property (purchaser)", rate := { bands := [{ rateNum := 1 }], rateDen := 40 }, statute := "Stamp Act Cap. 410 (purchaser 2.5 %)" },
   { tax := "Alien landholding licence", conds := [.buyerType ["nonResident"]], rate := { bands := [{ rateNum := 1 }], rateDen := 20 }, statute := "Non-Citizens Landholding Regulation Act (licence 5 % of the value)" },
   { tax := "Stamp tax on the appreciation (non-resident seller)", side := .seller, unpriced := some "a non-resident seller's 5 % on the appreciation: the gain and the seller's residence are not inputs", statute := "Stamp Act Cap. 410 (non-resident seller 5 % of the appreciation)" }]

def family25 : Family := propertyLevyFamily name levies25 transfers25
def family26 : Family := propertyLevyFamily name levies26 transfers26
def notes25 (g : CanonGlobal) : List String := propertyLevyNotes levies25 transfers25 g
def notes26 (g : CanonGlobal) : List String := propertyLevyNotes levies26 transfers26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [75000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}}") == [25000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"buyerType\":\"nonResident\"}]}}") == [25000, 50000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\",\"role\":\"seller\"}]}}") == [75000]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [75000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\"}]}}") == [25000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"buyerType\":\"nonResident\"}]}}") == [25000, 50000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"property\":{\"transfers\":[{\"price\":1000000,\"date\":\"2026-06-01\",\"role\":\"seller\"}]}}") == [75000]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}")).length ≥ 1

end AgGlobal.F2Property16
