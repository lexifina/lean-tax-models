import TaxKernel.Global2

/-! # NI: Impuesto sobre Bienes Inmuebles (IBI, Decreto 3-95), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research NI 8, reviewer R12; grade B). Source (secondary): PwC Worldwide Tax Summaries,
Nicaragua, Corporate - Other taxes, reviewed 4.8.2026, no significant developments in the past year
(y2026/research/src/ni/r10/pwc_corporate_other-taxes.txt): "The real estate municipal tax is an annual tax that is
levied at a rate of 1% on 80% of cadastral value, as recorded by the government. If the cadastral value is not
available, the cost or fiscal appraisal value may be used." Decreto 3-95 was not read; nicaragua-law has no 2025-26
commit on it (reviewer R12): the same rule in 2025 and 2026.

Input (`"property"`, API.md §4e.17): `cadastralValue` (give the cost or fiscal appraisal there when the property has no
cadastral value). The IBI exemptions are not read, listed. -/

namespace NiGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100 impuesto sobre bienes inmuebles (IBI, Decreto 3-95)"

def ibi : PropertyLevy :=
  { tax := "Impuesto sobre Bienes Inmuebles (IBI, Decreto 3-95)", base := .cadastralValue, ratioNum := 80, ratioDen := 100,
    rate := { bands := [{ rateNum := 1 }], rateDen := 100 },
    statute := "Decreto 3-95 (IBI, municipal): 1 % a year on 80 % of the cadastral value (or the cost or fiscal appraisal when there is none) (PwC WWTS Nicaragua, reviewed 4.8.2026; law text not read)" }

def levies : List PropertyLevy := [ibi]
def transfers : List TransferLevy := []

def family : Family := propertyLevyFamily name levies transfers

def notes (g : CanonGlobal) : List String :=
  propertyLevyNotes levies transfers g ++
  (if (ibi.charges g).isEmpty then [] else ["IBI (NI): the Decreto 3-95 exemptions are not read and not applied (an upper bound)"])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 1 % of 80 % of 1 000 000; 0 is computed (nothing due); absent: listed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"cadastralValue\":1000000}") == [8000]
#guard dues (hh 2026 "{\"cadastralValue\":1000000}") == [8000]
#guard dues (hh 2025 "{\"cadastralValue\":0}") == [0]
#guard dues (hh 2025 "{\"marketValue\":1000000}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end NiGlobal.RealProperty
