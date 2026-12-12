import TaxKernel.Global2

/-! # UY: Impuesto a las Trasmisiones Patrimoniales (ITP, 2 % each party), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research UY 17, reviewer R12; grade B). Source (secondary): PwC Worldwide Tax Summaries,
Uruguay, Corporate - Other taxes, reviewed 2.9.2026; the Budget Law 20.446 tax chapter does not touch the ITP
(y2026/research/src/uy/r10/pwc_corporate_other-taxes.txt): "Both parties to the transfer contract are subject to this
tax at a rate of 2% on the property's tax value (according to a National Register, a value generally lower than market
value). When the property is transferred without payment, the beneficiary pays tax at a rate of 4% ... direct heirs or
legatees ... 3%." T.O. Título 16 was not read: the same rule in 2025 and 2026.

Input (`"property"`, API.md §4e.17): `cadastralValue` (the property's tax value), `transfers[]` (`role`; the price is not
the base). A transfer without payment (4 % / 3 %) is not an input: every transfer is read as a sale. -/

namespace UyGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 impuesto a las trasmisiones patrimoniales (ITP)"

def itpTax : String := "Impuesto a las Trasmisiones Patrimoniales (ITP)"
def itpSrc : String := "T.O. Título 16 (ITP): 2 % of the property's tax value (valor real, national register) on each party to an onerous transfer (PwC WWTS Uruguay, reviewed 2.9.2026; text not read)"

def levies : List PropertyLevy := []

def transfers : List TransferLevy :=
  [{ tax := itpTax, base := .fact .cadastralValue, rate := { bands := [{ rateNum := 2 }], rateDen := 100 },
     statute := itpSrc ++ "; the buyer's 2 %" },
   { tax := itpTax, side := .seller, base := .fact .cadastralValue, rate := { bands := [{ rateNum := 2 }], rateDen := 100 },
     statute := itpSrc ++ "; the seller's 2 %" }]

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
-- 2 % of a tax value of 3 000 000 for the buyer and for the seller; no tax value: not computed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"cadastralValue\":3000000,\"transfers\":[{\"price\":5000000,\"date\":\"2025-10-01\"}]}") == [60000]
#guard dues (hh 2026 "{\"cadastralValue\":3000000,\"transfers\":[{\"price\":5000000,\"role\":\"seller\"}]}") == [60000]
#guard dues (hh 2025 "{\"transfers\":[{\"price\":5000000}]}") == []
#guard (notes (hh 2025 "{\"transfers\":[{\"price\":5000000}]}")).length == 1
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end UyGlobal.RealProperty
