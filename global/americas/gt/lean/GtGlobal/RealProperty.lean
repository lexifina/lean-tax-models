import TaxKernel.Global2

/-! # GT: Impuesto Único sobre Inmuebles (IUSI, Decreto 15-98) and the stamp tax on real-estate transfers (Decreto
37-92), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research GT 10 and GT 20, reviewer R12; grade B). Source (secondary): PwC Worldwide Tax
Summaries, Guatemala, Corporate - Other taxes, reviewed 9.6.2026, no significant developments in the past year
(y2026/research/src/gt/r10/pwc_corporate_other-taxes.txt):
* "Real estate taxes are assessed annually at GTQ 2 per thousand on declared property values from GTQ 2,000 to GTQ
  20,000, at GTQ 6 per thousand on values from GTQ 20,000 to GTQ 70,000, and at GTQ 9 per thousand on values in excess
  of GTQ 70,000 (e.g. property valued at GTQ 1 million will pay real estate taxes of GTQ 9,000)": the rate of the band
  applies to the whole value (the example), up to 2 000 none;
* "VAT is payable on the first sale of real estate, and subsequent sales are taxed under the stamp tax regime"; "The
  normal tax rate is 3% and is calculated on the face value of the documents or on the gross value of the related
  transaction".
Decretos 15-98 and 37-92 were not read: the same rules in 2025 and 2026 (no change reported).

Inputs (`"property"`, API.md §4e.17): `assessedValue` (the declared value), `transfers[]` (`price`, `newBuild`: a first
sale of a new building bears VAT, not the stamp tax). Not applied, listed: the IUSI exemptions; who bears the stamp tax
(booked to the buyer). -/

namespace GtGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100/4400 IUSI y timbres en traspasos (Decretos 15-98, 37-92)"

def iusi : PropertyLevy :=
  { tax := "Impuesto Único sobre Inmuebles (IUSI, Decreto 15-98)", base := .assessedValue,
    rate := { bands := [{ upTo := 2000 }, { upTo := 20000, rateNum := 2 }, { upTo := 70000, rateNum := 6 }, { rateNum := 9 }],
              rateDen := 1000, whole := true },
    statute := "Decreto 15-98 (IUSI): on the declared value, up to GTQ 2 000 none, to 20 000 2 per mil, to 70 000 6 per mil, above 9 per mil, the band's rate on the whole value (PwC WWTS Guatemala, reviewed 9.6.2026, its example GTQ 1 000 000 -> 9 000; law text not read)" }

def levies : List PropertyLevy := [iusi]

def stTax : String := "Impuesto de timbres fiscales on real-estate transfers (Decreto 37-92)"

def transfers : List TransferLevy :=
  [{ tax := stTax, conds := [.newBuild false], rate := { bands := [{ rateNum := 3 }], rateDen := 100 },
     statute := "Decreto 37-92: 3 % of the transaction value of a sale of real estate other than the first sale (which bears VAT) (PwC WWTS Guatemala, reviewed 9.6.2026; law text not read); booked to the buyer" },
   { tax := stTax, side := .seller, conds := [.newBuild false],
     unpriced := some "who bears the stamp tax (Decreto 37-92) is not read: the model books it to the buyer" }]

def family : Family := propertyLevyFamily name levies transfers

def notes (g : CanonGlobal) : List String :=
  propertyLevyNotes levies transfers g ++
  (if (iusi.charges g).isEmpty then [] else
    ["IUSI (GT): the Decreto 15-98 exemptions are not read and not applied (an upper bound)"])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
def iusiOn (v : Int) : Int := iusi.rate.due v
-- the PwC example (GTQ 1 000 000 -> 9 000) and each band edge, the rate on the whole value
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [iusiOn 1000000, iusiOn 2000, iusiOn 2001, iusiOn 20000, iusiOn 20001, iusiOn 70000, iusiOn 70001] == [9000, 0, 4, 40, 120, 420, 630]
#guard dues (hh 2025 "{\"assessedValue\":1000000}") == [9000]
#guard dues (hh 2026 "{\"assessedValue\":1000000}") == [9000]
-- 3 % of a resale at 500 000; a first sale of a new building: no stamp tax; newBuild not given: not computed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"transfers\":[{\"price\":500000,\"newBuild\":false,\"date\":\"2025-03-01\"}]}") == [15000]
#guard dues (hh 2025 "{\"transfers\":[{\"price\":500000,\"newBuild\":true}]}") == []
#guard dues (hh 2025 "{\"transfers\":[{\"price\":500000}]}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 2

end GtGlobal.RealProperty
