import TaxKernel.Global2

/-! # SV: impuesto sobre transferencia de bienes raíces (3 % above USD 28 571,43), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research SV 21). Source (secondary): PwC Worldwide Tax Summaries,
El Salvador, Corporate - Other taxes, reviewed 27.9.2026:
"A 3% tax is applied to transfers of real estate property. This tax is applied to the amount by which the value of the
real estate exceeds USD 28,571.43." Ley de Impuesto sobre Transferencia de Bienes Raíces art. 4 not read; the 2026
developments (D.L. 544/2026, 568/2026) do not touch it: the same rule in 2025 and 2026.

Input (`"property"`, API.md §4e.17): `transfers[]` (`price`). Whole dollars: the exempt USD 28 571,43 is taken as 28 571
(the tax is at most 0,01 higher). Borne by the buyer. Exemptions (ISTA/FINATA beneficiaries) not read. -/

namespace SvGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto sobre transferencia de bienes raíces"

def levies : List PropertyLevy := []

def transfers : List TransferLevy :=
  [{ tax := "Impuesto sobre Transferencia de Bienes Raíces (3 %)", exempt := 28571,
     rate := { bands := [{ rateNum := 3 }], rateDen := 100 },
     statute := "Ley de Impuesto sobre Transferencia de Bienes Raíces art. 4: 3 % of the value above USD 28 571,43 (taken as 28 571), borne by the buyer (PwC WWTS El Salvador, reviewed 27.9.2026; law text not read; the ISTA/FINATA exemptions not applied)" }]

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
#guard dues (hh 2025 "{\"transfers\":[{\"price\":100000,\"date\":\"2025-09-01\"}]}") == [2142]
#guard dues (hh 2026 "{\"transfers\":[{\"price\":100000}]}") == [2142]
#guard dues (hh 2026 "{\"transfers\":[{\"price\":20000}]}") == [0]
#guard dues (hh 2025 "{\"transfers\":[{\"price\":100000,\"role\":\"seller\"}]}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end SvGlobal.RealProperty
