import TaxKernel.Global2

/-! # CR: impuesto sobre bienes inmuebles (Ley 7509) and impuesto sobre traspasos (Ley 6999), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research CR 7 and CR 18). Source (secondary): PwC Worldwide Tax
Summaries, Costa Rica, Corporate - Other taxes, reviewed 30.6.2026:
"The annual property tax to be applied throughout the Costa Rican territory is 0.25% of the appraised value, registered
in the respective municipality"; "Real estate transfer tax is calculated as 1.5% of the selling price of the real estate
or its property tax value, whichever is higher." Ley 7509 and Ley 6999 themselves were not read; costa-rica-law has no
2025-26 commit on either, so the same rules apply in 2025 and 2026.

Inputs (`"property"`, API.md §4e.17): `assessedValue` (the value registered with the municipality) and `transfers[]`
(`price`; the higher of the price and `assessedValue` is taxed). Not applied, listed: the Ley 7509 exemptions; the
transfer tax is booked to the buyer (the taxpayer clause of Ley 6999 not read). -/

namespace CrGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100/4400 bienes inmuebles y traspasos (Leyes 7509, 6999)"

def ibi : PropertyLevy :=
  { tax := "Impuesto sobre bienes inmuebles (Ley 7509)", base := .assessedValue,
    rate := { bands := [{ rateNum := 25 }], rateDen := 10000 },
    statute := "Ley 7509 (impuesto sobre bienes inmuebles, municipal): 0,25 % a year of the value registered with the municipality (PwC WWTS Costa Rica, reviewed 30.6.2026; law text not read)" }

def levies : List PropertyLevy := [ibi]

def trTax : String := "Impuesto sobre traspasos de bienes inmuebles (Ley 6999)"

def transfers : List TransferLevy :=
  [{ tax := trTax, base := .priceOr [.assessedValue], rate := { bands := [{ rateNum := 15 }], rateDen := 1000 },
     statute := "Ley 6999: 1,5 % of the selling price or the property tax value, whichever is higher (PwC WWTS Costa Rica, reviewed 30.6.2026; law text not read); booked to the buyer" },
   { tax := trTax, side := .seller,
     unpriced := some "who bears the tax (Ley 6999's taxpayer clause) is not read: the model books it to the buyer" }]

def family : Family := propertyLevyFamily name levies transfers

def notes (g : CanonGlobal) : List String :=
  propertyLevyNotes levies transfers g ++
  (if (ibi.charges g).isEmpty then [] else
    ["Impuesto sobre bienes inmuebles (CR): the Ley 7509 exemptions (among them the owner's only dwelling up to a base-salary threshold) are not read and not applied (an upper bound)"])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 0,25 % of 40 000 000; 1,5 % of the higher of price 50 000 000 and value 40 000 000 (or 60 000 000)
#guard dues (hh 2025 "{\"assessedValue\":40000000}") == [100000]
#guard dues (hh 2025 "{\"assessedValue\":40000000,\"transfers\":[{\"price\":50000000,\"date\":\"2025-06-01\"}]}") == [100000, 750000]
#guard dues (hh 2026 "{\"assessedValue\":60000000,\"transfers\":[{\"price\":50000000}]}") == [150000, 900000]
-- a sale: nothing booked, the seller case listed; no "property": nothing booked, two levies listed
#guard dues (hh 2025 "{\"assessedValue\":40000000,\"transfers\":[{\"price\":50000000,\"role\":\"seller\"}]}") == [100000]
#guard (notes (hh 2025 "{\"transfers\":[{\"price\":50000000,\"role\":\"seller\"}]}")).length == 2
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 2
-- a transfer without the registered value is not computed
#guard dues (hh 2025 "{\"transfers\":[{\"price\":50000000}]}") == []

end CrGlobal.RealProperty
