import TaxKernel.Global2

/-! # PA: impuesto de transferencia de bienes inmuebles (2 %), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research PA 18, reviewer R12; grade B). Source (secondary): PwC Worldwide Tax Summaries,
Panama, Corporate - Other taxes, reviewed 4.8.2026 (Law 526/2026 applies from fiscal year 2027 only)
(y2026/research/src/pa/r10/pwc_corporate_other-taxes.txt): "In case of transfer of real estate property, a 2% real
estate transfer tax plus a 3% income tax advance payment must be remitted (calculated over the gross transaction amount
or the cadastral value, whichever is greater)"; "When transferring new housing real estate, the real estate transfer tax
(2%) does not apply if the transfer occurs within the next two years after an Occupancy Permit is issued." The Código
Fiscal articles were not read: the same rule in 2025 and 2026.

Inputs (`"property"`, API.md §4e.17): `transfers[]` (`price`, `newBuild`: a new building transferred within two years of
its occupancy permit, `role`), `cadastralValue`, `use` (only new housing is exempt). Borne by the transferor, who remits
it with the 3 % income-tax advance (heading 1100, not part of this family). -/

namespace PaGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto de transferencia de bienes inmuebles (2 %)"

def trTax : String := "Impuesto de transferencia de bienes inmuebles (2 %)"
def trSrc : String := "2 % of the gross transaction amount or the cadastral value, whichever is greater, remitted by the transferor with the 3 % income-tax advance; new housing within two years of its occupancy permit exempt (PwC WWTS Panama, reviewed 4.8.2026; Código Fiscal not read)"

def levies : List PropertyLevy := []

def transfers : List TransferLevy :=
  [{ tax := trTax, side := .seller, base := .priceOr [.cadastralValue], conds := [.newBuild false],
     rate := { bands := [{ rateNum := 2 }], rateDen := 100 }, statute := trSrc },
   { tax := trTax, side := .seller, base := .priceOr [.cadastralValue],
     conds := [.newBuild true, .prop (.use [.commercial, .industrial, .agricultural, .vacant])],
     rate := { bands := [{ rateNum := 2 }], rateDen := 100 }, statute := trSrc ++ "; a new building other than housing" }]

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
-- a sale at 200 000, cadastral value 150 000 (or 250 000): 2 % of the greater
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"cadastralValue\":150000,\"transfers\":[{\"price\":200000,\"newBuild\":false,\"role\":\"seller\",\"date\":\"2025-08-01\"}]}") == [4000]
#guard dues (hh 2026 "{\"cadastralValue\":250000,\"transfers\":[{\"price\":200000,\"newBuild\":false,\"role\":\"seller\"}]}") == [5000]
-- new housing: exempt; a new commercial building: taxed; a purchase: the transferor's tax, nothing here
#guard dues (hh 2025 "{\"cadastralValue\":150000,\"use\":\"residential\",\"transfers\":[{\"price\":200000,\"newBuild\":true,\"role\":\"seller\"}]}") == []
#guard dues (hh 2025 "{\"cadastralValue\":150000,\"use\":\"commercial\",\"transfers\":[{\"price\":200000,\"newBuild\":true,\"role\":\"seller\"}]}") == [4000]
#guard dues (hh 2025 "{\"cadastralValue\":150000,\"transfers\":[{\"price\":200000,\"newBuild\":false}]}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end PaGlobal.RealProperty
