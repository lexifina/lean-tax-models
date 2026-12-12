import TaxKernel.Global2

/-! # MU: stamp duty on the deed of a transfer of property (Stamp Duty Act 1990), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research MU 7, reviewer R13; grade B). MRA consolidated Stamp Duty Act 1990 (fetched
23.11.2026; Schedule last amended by Act 10 of 2017; neither the Finance Act 2025 (Act 18 of 2025) nor the Finance Act
2026 (Act 14 of 2026) amends it, reviewer R13): s. 3 (1) a flat duty per document, at registration or transcription;
Schedule item 5, a document witnessing the transfer of property, Rs 700; item 6, its copy for transcription, Rs 1,000;
s. 3 (3): 50 % more when presented late. Grade B: the Schedule may be amended by regulations (s. 7 (2)); none is listed
after 2017. The same duty in 2025 and 2026.

Input (`"property"`, API.md §4e.17): `transfers[]` (the duty does not depend on the price; a transfer is read from its
`price`). Booked to the buyer, who registers the deed. Loan deeds (items 7, 8) are not an input; the late surcharge is
not applied. The registration duty and the land transfer tax stay in their own families. -/

namespace MuGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 stamp duty on the transfer of property (Stamp Duty Act 1990)"

def levies : List PropertyLevy := []

def transfers : List TransferLevy :=
  [{ tax := "Stamp duty (deed of a transfer of property and its copy for transcription)",
     rate := { bands := [{ fixed := 1700 }], whole := true },
     statute := "Stamp Duty Act 1990 s. 3 (1), Schedule items 5 (Rs 700, the document witnessing the transfer) and 6 (Rs 1,000, its copy for transcription) (MRA consolidated text, Schedule as amended to Act 10 of 2017; not amended by the Finance Acts 2025 and 2026); booked to the buyer" }]

def family : Family := propertyLevyFamily name levies transfers

def notes (g : CanonGlobal) : List String := propertyLevyNotes levies transfers g

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- Rs 700 + Rs 1,000 a transfer, whatever the price; two transfers: twice
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"transfers\":[{\"price\":5000000,\"date\":\"2025-02-01\"}]}") == [1700]
#guard dues (hh 2026 "{\"transfers\":[{\"price\":100},{\"price\":9000000}]}") == [1700, 1700]
#guard dues (hh 2025 "{\"transfers\":[{\"price\":5000000,\"role\":\"seller\"}]}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end MuGlobal.RealProperty
