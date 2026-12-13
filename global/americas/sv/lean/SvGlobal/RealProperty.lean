import TaxKernel.Global2

/-! # SV: national real-estate transfer tax, kernel 2.15.0 property facts

The held historical consolidation of D.L. 552 (through D.L. 230 of 14 December 2000), art. 2, names the acquirer;
art. 3 uses “el valor real o comercial”. D.L. 534 art. 1 interprets art. 4 as applying the rate to the excess.
The held undated DGII F-09 shows the USD formula. The effective 2025 and 2026 versions are not independently verified.

The existing approximation uses `property.transfers[].price` and a whole-dollar threshold. Truncating the threshold
can affect the reported whole-dollar due; the source review does not change the approximation. Statutory valuation
and exemptions are not evaluated. See `owners/SV/PROPERTY_TRANSFER_PROVENANCE_REVIEW.md` for source versions. -/

namespace SvGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto sobre transferencia de bienes raíces"

def levies : List PropertyLevy := []

def transfers : List TransferLevy :=
  [{ tax := "Impuesto sobre Transferencia de Bienes Raíces (3 %)", exempt := 28571,
     rate := { bands := [{ rateNum := 3 }], rateDen := 100 },
     statute := "National real-estate transfer tax: acquirer and marginal method in D.L. 552 arts. 2–4 and D.L. 534 art. 1 (historical consolidation); USD formula on undated DGII F-09. Uses reported price and a whole-dollar threshold; statutory valuation, exemptions and effective-year continuity not verified." }]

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
-- 3 % of (100 000 - 28 571) = 2 142,87 -> 2 142; at most 28 571: computed, nothing due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"transfers\":[{\"price\":100000,\"date\":\"2025-09-01\"}]}") == [2142]
#guard dues (hh 2026 "{\"transfers\":[{\"price\":100000}]}") == [2142]
#guard dues (hh 2026 "{\"transfers\":[{\"price\":20000}]}") == [0]
#guard dues (hh 2025 "{\"transfers\":[{\"price\":100000,\"role\":\"seller\"}]}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

-- provenance: statute (D.L. 552 arts. 2-4 / D.L. 534 art. 1, as cited in `transfers`: 3 % on the part above US$ 28,571):
-- price 128,571: 3 % x 100,000 = 3,000; price 28,572: 3 % x 1 = 0.03 -> 0 (whole dollars)
#guard dues (hh 2026 "{\"transfers\":[{\"price\":128571}]}") == [3000]

end SvGlobal.RealProperty
