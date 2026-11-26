import TaxKernel.Global2

/-! # HN: impuesto de tradición de inmuebles (1,5 % of the transfer value), kernel 2.15.0 property facts

2026-11-23 (research HN 17). Source (secondary): Deloitte Honduras Highlights 2025 and 2026
(both read, the same text): "The transfer of immovable property for consideration is subject to a transfer tax
equal to 1.5% of the transfer value."; no stamp duty. The statute's text was not read: the same rule in 2025 and 2026.

Input (`"property"`, API.md §4e.17): `transfers[]` (`price`). Who bears it was not read: booked to the buyer; a sale
(`"role": "seller"`) is listed, not computed. Exemptions not read. -/

namespace HnGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto de tradición de inmuebles"

def levies : List PropertyLevy := []

def statute : String := "impuesto de tradición de inmuebles: 1,5 % of the transfer value of immovable property transferred for consideration (Deloitte Honduras Highlights 2025 and 2026; statute not read; booked to the buyer)"

def transfers : List TransferLevy :=
  [{ tax := "Impuesto de tradición de inmuebles (1,5 %)", rate := { bands := [{ rateNum := 15 }], rateDen := 1000 }, statute := statute },
   { tax := "Impuesto de tradición de inmuebles (1,5 %)", side := .seller,
     unpriced := some "who bears the tax was not read: booked to the buyer", statute := statute }]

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
-- 1,5 % of 1 000 000 = 15 000 in both years; rounded down (1,5 % of 333 333 = 4 999,995 -> 4 999)
#guard dues (hh 2025 "{\"transfers\":[{\"price\":1000000,\"date\":\"2025-06-01\"}]}") == [15000]
#guard dues (hh 2026 "{\"transfers\":[{\"price\":1000000}]}") == [15000]
#guard dues (hh 2026 "{\"transfers\":[{\"price\":333333}]}") == [4999]
-- a sale: not computed, listed; no property input: nothing, listed
#guard dues (hh 2025 "{\"transfers\":[{\"price\":1000000,\"role\":\"seller\"}]}") == []
#guard (notes (hh 2025 "{\"transfers\":[{\"price\":1000000,\"role\":\"seller\"}]}")).length == 1
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end HnGlobal.RealProperty
