import TaxKernel.Global2

/-! # MD: impozitul pe bunurile imobiliare (Codul fiscal art. 280), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research MD 9, reviewer R15; grade A for the rate built). Codul fiscal, consolidated text of
20.11.2026 (Ministry of Finance link), screened article by article by reviewer R15 for the amendments in force 2025-2027:
art. 280 alin. (1): dwellings (apartments, houses, their land, garages) at least 0,05 % of the taxable base (the
estimated value), the rate set yearly by the local council; agricultural land with buildings at least 0,1 %; other
real property 0,3 % of the taxable base. The 2026 amendments change only procedure (alin. (4) from 1.1.2026; alin. (1^2)
from 31.10.2026: the minimum rates apply where the council made no valid decision): the same rates in 2025 and 2026.

Dwellings in Chișinău, the reference municipality (read by Anikor in a browser, the documents are scans, lexifina/global-law#35
for 2025 and 04.12.2026 for 2026): "Pentru bunurile imobiliare cu destinație locativă (apartamente și case de locuit
individuale, terenuri aferente acestor bunuri)": "0,185 % din baza impozabilă a bunurilor imobiliare", in all three:
* 2025: Dispoziția Primarului General nr. 588-d din 27.12.2024 (provisional budget for 2025), anexa nr. 6 pct. 1
* 2026: Dispoziția nr. 435-d din 29.12.2025 (provisional budget for 2026), anexa nr. 6 pct. 1
* 2026: Decizia Consiliului Municipal Chișinău nr. 4/3 din 13.07.2026 (budget for 2026, second reading), pct. 8 and
  anexa nr. 6 pct. 1
The same annexes: garages 0,185 %, agricultural land with buildings 0,1 %, other real property 0,3 %. Not applied: the
exemption of the first 500 000 lei of the home where the owner is domiciled, for pensioners and the other persons the
annex names. For 2027 the council set 0,08 % (Decizia nr. 9/2 din 19.11.2026, anexa nr. 2).

Inputs (`"property"`, API.md §4e.17): `assessedValue` (the estimated value, valoarea estimată), `use`, `zone`. Built:
commercial and industrial property, 0,3 %, and dwellings in Chișinău (the zone taken when the line gives none),
0,185 %. Listed, not computed: agricultural land and vacant land (its class not read). A dwelling in another zone is
not charged but listed: its council's rate is not read. -/

namespace MdGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100 impozitul pe bunurile imobiliare (Codul fiscal art. 280)"

def ibTax : String := "Impozitul pe bunurile imobiliare"

def levies : List PropertyLevy :=
  [{ tax := ibTax, base := .assessedValue, conds := [.use [.commercial, .industrial]],
     rate := { bands := [{ rateNum := 3 }], rateDen := 1000 },
     statute := "Codul fiscal art. 280 alin. (1) lit. b) (consolidated text of 20.11.2026; unchanged in 2025-2026): real property other than dwellings and agricultural land, 0,3 % of the estimated value" },
   { tax := ibTax, base := .assessedValue, conds := [.use [.residential], .zone ["Chișinău", "Chisinau"]], defaultZone := some "Chișinău",
     rate := { bands := [{ rateNum := 185 }], rateDen := 100000 },
     statute := "Codul fiscal art. 280 alin. (1) lit. a) (the local council's rate, at least 0,05 %). Chișinău, the model's reference municipality: 0,185 % of the estimated value of dwellings, 2025: Dispoziția Primarului General nr. 588-d din 27.12.2024 anexa nr. 6 pct. 1, 2026: Dispoziția nr. 435-d din 29.12.2025 anexa nr. 6 pct. 1 and Decizia Consiliului Municipal Chișinău nr. 4/3 din 13.07.2026 anexa nr. 6 pct. 1 (scans read by Anikor). The exemption of the first 500 000 lei for pensioners and the other persons the annex names is not applied" },
   { tax := ibTax, conds := [.use [.agricultural, .vacant]],
     unpriced := some "agricultural land (at least 0,1 %, the local council's rate) and land without buildings (its class under art. 280 not read) are not modelled" }]

def transfers : List TransferLevy := []

def family : Family := propertyLevyFamily name levies transfers

def chisinau : List String := ["Chișinău", "Chisinau"]

/-- A dwelling in a zone other than Chișinău: the kernel's zone condition drops it, so it is listed here, never
charged 0 (global-law#51). -/
def otherZoneNotes (g : CanonGlobal) : List String :=
  match readPropUse g.raw, readPropZone g.raw with
  | .text "residential", .text z =>
      if chisinau.contains z then []
      else [s!"4100 {ibTax}: not computed: a dwelling in {z}: the local council's rate (at least 0,05 % of the estimated value, Codul fiscal art. 280 alin. (1) lit. a)) is read for Chișinău only (grade C)"]
  | _, _ => []

def notes (g : CanonGlobal) : List String := propertyLevyNotes levies transfers g ++ otherZoneNotes g

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 0,3 % of 2 000 000 (commercial, industrial), both years. A dwelling in Chișinău (the default zone): 0,185 %
-- provenance: statute (Codul fiscal art. 280 alin. (1) lit. b): 0,3 % x 2 000 000 = 6000. Chișinău anexa nr. 6 pct. 1 (Dispoziția nr. 588-d din 27.12.2024, Dispoziția nr. 435-d din 29.12.2025, Decizia nr. 4/3 din 13.07.2026): "0,185 % din baza impozabilă" x 2 000 000 = 3700)
#guard dues (hh 2025 "{\"assessedValue\":2000000,\"use\":\"commercial\"}") == [6000]
#guard dues (hh 2026 "{\"assessedValue\":2000000,\"use\":\"industrial\"}") == [6000]
#guard dues (hh 2025 "{\"assessedValue\":2000000,\"use\":\"residential\"}") == [3700]
#guard dues (hh 2026 "{\"assessedValue\":2000000,\"use\":\"residential\"}") == [3700]
#guard dues (hh 2026 "{\"assessedValue\":2000000,\"use\":\"residential\",\"zone\":\"Chișinău\"}") == [3700]
#guard dues (hh 2026 "{\"assessedValue\":2000000,\"use\":\"residential\",\"zone\":\"Bălți\"}") == []
-- a dwelling outside Chișinău is listed, never charged 0; a dwelling in Chișinău or another use elsewhere is not
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (otherZoneNotes (hh 2026 "{\"assessedValue\":2000000,\"use\":\"residential\",\"zone\":\"Bălți\"}")).length == 1
#guard (otherZoneNotes (hh 2026 "{\"assessedValue\":2000000,\"use\":\"residential\",\"zone\":\"Chișinău\"}")).length == 0
#guard (otherZoneNotes (hh 2026 "{\"assessedValue\":2000000,\"use\":\"residential\"}")).length == 0
#guard (otherZoneNotes (hh 2026 "{\"assessedValue\":2000000,\"use\":\"commercial\",\"zone\":\"Bălți\"}")).length == 0
#guard dues (hh 2025 "{\"assessedValue\":2000000}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end MdGlobal.RealProperty
