import TaxKernel.Global2

/-! # AR: Impuesto de Sellos (CABA) on real-estate transfers, kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research AR 20, reviewer R1; grade B: the Ley Tarifaria rates are official texts, the Código
Fiscal articles they refer to were not read).
* 2025: Ley 6.806 (Ley Tarifaria 2025) Anexo art. 35 (americas/ar/law/ley6806_tarifaria_2025_anexo.txt): "Se fija en el
  3,50% la alícuota a que se refieren los artículos 323, 324, 325 y 332 del Código Fiscal"; art. 38: $205.332.000, the
  valuation of Código Fiscal art. 363 inc. 1).
* 2026: Ley 6.927 Anexo art. 34 (y2026/research/src/ar/r1/ley6927_feerr_anx.txt, Boletín Oficial CABA): 3,50 % for
  Código Fiscal arts. 330-332; "Cuando el precio ... la Valuación Fiscal Homogénea o el valor inmobiliario de
  referencia, el que fuere mayor, sea igual o inferior al importe de pesos doscientos veintiséis millones cien mil
  ($226.100.000), se fija la alícuota del 2,70%"; art. 37: $226.100.000, the valuation of Código Fiscal art. 370 inc. 1).

Inputs (`"property"`, API.md §4e.17): `transfers[]` (`price`, `date`, `firstHome`, `role`), `assessedValue` (the
Valuación Fiscal Homogénea), `zone` (the model's reference jurisdiction is CABA: a line without `"zone"` is taken as
CABA; another zone takes another province's stamp tax, not modelled). The tax is charged on the higher of the price and
the VFH (the valor inmobiliario de referencia is not an input), one rate on the whole amount. Not computed, listed: a
first home (the Código Fiscal exemption of the vivienda única up to the valuation of LT art. 38 / art. 37, its
conditions not read); the seller (the parties' shares not read: booked to the buyer). -/

namespace ArGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4400 Impuesto de Sellos (CABA) on real-estate transfers"

def stTax : String := "Impuesto de Sellos (CABA) on real-estate transfers"

def levies : List PropertyLevy := []

def transfers : List TransferLevy :=
  [{ tax := stTax, base := .priceOr [.assessedValue], conds := [.prop (.zone ["CABA"]), .firstHome false],
     defaultZone := some "CABA", validTo := some ⟨2026, 1, 1, by decide⟩, level := .state,
     rate := { bands := [{ rateNum := 35 }], rateDen := 1000 },
     statute := "Ley 6.806 (Ley Tarifaria 2025) Anexo art. 35: 3,50 % (Código Fiscal arts. 323-325, 332, not read) on the higher of the price and the Valuación Fiscal Homogénea; booked to the buyer" },
   { tax := stTax, base := .priceOr [.assessedValue], conds := [.prop (.zone ["CABA"]), .firstHome false],
     defaultZone := some "CABA", validFrom := some ⟨2026, 1, 1, by decide⟩, level := .state,
     rate := { bands := [{ upTo := 226100000, rateNum := 27 }, { rateNum := 35 }], rateDen := 1000, whole := true },
     statute := "Ley 6.927 (Ley Tarifaria 2026) Anexo art. 34: 3,50 %, 2,70 % when the higher of the price, the Valuación Fiscal Homogénea and the valor inmobiliario de referencia (not an input) is at most $226.100.000 (Código Fiscal arts. 330-332, not read); booked to the buyer" },
   { tax := stTax, conds := [.prop (.zone ["CABA"]), .firstHome true], defaultZone := some "CABA", level := .state,
     unpriced := some "a first home: the Código Fiscal exemption of the vivienda única, familiar y de ocupación permanente (valuation up to $205.332.000 in 2025, Ley 6.806 Anexo art. 38; $226.100.000 in 2026, Ley 6.927 Anexo art. 37) is not read" },
   { tax := stTax, side := .seller, conds := [.prop (.zone ["CABA"])], defaultZone := some "CABA", level := .state,
     unpriced := some "the seller's share (the Código Fiscal rule on the parties to a deed) is not read: the model books the tax to the buyer" }]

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
-- 2025: 3,5 % of the higher of price 100 000 000 and VFH 80 000 000 (or 120 000 000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"assessedValue\":80000000,\"transfers\":[{\"price\":100000000,\"firstHome\":false,\"date\":\"2025-05-01\"}]}") == [3500000]
#guard dues (hh 2025 "{\"assessedValue\":120000000,\"transfers\":[{\"price\":100000000,\"firstHome\":false}]}") == [4200000]
-- 2026: 2,7 % up to $226.100.000 (the edge included), 3,5 % of the whole above
#guard dues (hh 2026 "{\"assessedValue\":150000000,\"transfers\":[{\"price\":200000000,\"firstHome\":false,\"date\":\"2026-05-01\"}]}") == [5400000]
#guard dues (hh 2026 "{\"assessedValue\":150000000,\"transfers\":[{\"price\":226100000,\"firstHome\":false}]}") == [6104700]
#guard dues (hh 2026 "{\"assessedValue\":150000000,\"transfers\":[{\"price\":300000000,\"firstHome\":false}]}") == [10500000]
-- the same purchase in 2025 at 3,5 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"assessedValue\":150000000,\"transfers\":[{\"price\":200000000,\"firstHome\":false}]}") == [7000000]
-- the "zone" declared CABA by default, said in the statute; another zone: no CABA stamp tax
#guard ((family.run [] (hh 2025 "{\"assessedValue\":1,\"transfers\":[{\"price\":100,\"firstHome\":false}]}") []).map (·.statute)).all
  (fun s => s.endsWith "taken as CABA")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"zone\":\"Cordoba\",\"assessedValue\":1,\"transfers\":[{\"price\":100,\"firstHome\":false}]}") == []
#guard (notes (hh 2025 "{\"zone\":\"Cordoba\",\"assessedValue\":1,\"transfers\":[{\"price\":100,\"firstHome\":false}]}")).length == 0
-- a first home, a sale: listed, not computed
#guard dues (hh 2026 "{\"assessedValue\":1,\"transfers\":[{\"price\":100,\"firstHome\":true}]}") == []
#guard (notes (hh 2026 "{\"assessedValue\":1,\"transfers\":[{\"price\":100,\"firstHome\":true},{\"price\":100,\"role\":\"seller\"}]}")).length == 2
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end ArGlobal.RealProperty
