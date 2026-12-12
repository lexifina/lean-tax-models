import TaxKernel.Global2

/-! # MD: impozitul pe bunurile imobiliare (Codul fiscal art. 280), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research MD 9, reviewer R15; grade A for the rate built). Codul fiscal, consolidated text of
20.11.2026 (Ministry of Finance link), screened article by article by reviewer R15 for the amendments in force 2025-2027:
art. 280 alin. (1): dwellings (apartments, houses, their land, garages) at least 0,05 % of the taxable base (the
estimated value), the rate set yearly by the local council; agricultural land with buildings at least 0,1 %; other
real property 0,3 % of the taxable base. The 2026 amendments change only procedure (alin. (4) from 1.1.2026; alin. (1^2)
from 31.10.2026: the minimum rates apply where the council made no valid decision): the same rates in 2025 and 2026.

Inputs (`"property"`, API.md §4e.17): `assessedValue` (the estimated value, valoarea estimată), `use`. Built: commercial
and industrial property, 0,3 %. Listed, not computed: dwellings and agricultural land (the council's rate; Chișinău's
2025 and 2026 decisions not read) and vacant land (its class not read). -/

namespace MdGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100 impozitul pe bunurile imobiliare (Codul fiscal art. 280)"

def ibTax : String := "Impozitul pe bunurile imobiliare"

def levies : List PropertyLevy :=
  [{ tax := ibTax, base := .assessedValue, conds := [.use [.commercial, .industrial]],
     rate := { bands := [{ rateNum := 3 }], rateDen := 1000 },
     statute := "Codul fiscal art. 280 alin. (1) lit. b) (consolidated text of 20.11.2026; unchanged in 2025-2026): real property other than dwellings and agricultural land, 0,3 % of the estimated value" },
   { tax := ibTax, conds := [.use [.residential]],
     unpriced := some "dwellings: the rate is set yearly by the local council (at least 0,05 % of the estimated value, Codul fiscal art. 280 alin. (1) lit. a)); Chișinău's 2025 and 2026 decisions are not read" },
   { tax := ibTax, conds := [.use [.agricultural, .vacant]],
     unpriced := some "agricultural land (at least 0,1 %, the local council's rate) and land without buildings (its class under art. 280 not read) are not modelled" }]

def transfers : List TransferLevy := []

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
-- 0,3 % of 2 000 000 (commercial, industrial), both years; a dwelling: listed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"assessedValue\":2000000,\"use\":\"commercial\"}") == [6000]
#guard dues (hh 2026 "{\"assessedValue\":2000000,\"use\":\"industrial\"}") == [6000]
#guard dues (hh 2025 "{\"assessedValue\":2000000,\"use\":\"residential\"}") == []
#guard (notes (hh 2025 "{\"assessedValue\":2000000,\"use\":\"residential\"}")).length == 1
#guard dues (hh 2025 "{\"assessedValue\":2000000}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end MdGlobal.RealProperty
