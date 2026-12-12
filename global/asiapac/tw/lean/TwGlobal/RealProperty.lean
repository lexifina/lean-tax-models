import TaxKernel.Global2

/-! # TW: 地價稅 (land value tax), the owner-occupied residential rate (土地稅法 art. 17), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research TW 9, reviewer R14; grade A for the rate built). 土地稅法 (Land Tax Act) as in
lexifina/taiwan-law HEAD fe86aeb (law/1977/G0340096, latest version 中華民國114年1月24日公布, no amendment after
24.1.2025, so the same text in 2025 and 2026), read 2026-11-23:
* art. 17 (1): "合於左列規定之自用住宅用地，其地價稅按千分之二計徵：一、都市土地面積未超過三公畝部分。二、非都市土地面積未超過七公畝部分。"
  (owner-occupied residential land: 2 per mil on the part of urban land up to 3 ares, non-urban land up to 7 ares);
  art. 17 (3): one site for the owner, the spouse and dependent minors;
* art. 16: basic rate 10 per mil up to the municipality's progressive start value (累進起點地價, the average value of
  7 ares of land there), 15 / 25 / 35 / 45 / 55 per mil on the excess at below 5, 5-10, 10-15, 15-20 and 20 or more times.

Inputs (`"property"`, API.md §4e.17): `assessedValue` (the declared land value, 申報地價), `landArea` (m²), `use`,
`ownerOccupied` (自用住宅用地, the household's registered home), `zone` (`"urban"` 都市土地 or `"non-urban"`). Built: the
2 per mil on owner-occupied residential land within the area limit. Listed, not computed: the general rates of art. 16
(the start value is local data, not an input) for any other land, and the part of an owner-occupied site above the
limit (taxed at the general rates). -/

namespace TwGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100 地價稅 (land value tax)"

def lvTax : String := "地價稅 (land value tax)"
def art17 : String := "土地稅法 art. 17 (1) (taiwan-law fe86aeb, version of 24.1.2025, in force 2025 and 2026): owner-occupied residential land (自用住宅用地) 2 per mil of the declared land value"
def general : String := "the general rates of 土地稅法 art. 16 (10 per mil up to the municipality's progressive start value, 15-55 per mil on the excess) are not modelled: the start value (the average value of 7 ares of land in the municipality) is local data, not an input"
def rate2 : PropRate := { bands := [{ rateNum := 2 }], rateDen := 1000 }

def levies : List PropertyLevy :=
  [{ tax := lvTax, base := .assessedValue, conds := [.ownerOccupied true, .use [.residential], .zone ["urban"], .atMost .landArea 300],
     rate := rate2, statute := art17 ++ ", urban land up to 3 ares" },
   { tax := lvTax, base := .assessedValue, conds := [.ownerOccupied true, .use [.residential], .zone ["non-urban"], .atMost .landArea 700],
     rate := rate2, statute := art17 ++ ", non-urban land up to 7 ares" },
   { tax := lvTax, conds := [.ownerOccupied true, .use [.residential], .zone ["urban"], .above .landArea 300],
     unpriced := some ("an owner-occupied urban site above 3 ares: the part above is taxed at the general rates; " ++ general) },
   { tax := lvTax, conds := [.ownerOccupied true, .use [.residential], .zone ["non-urban"], .above .landArea 700],
     unpriced := some ("an owner-occupied non-urban site above 7 ares: the part above is taxed at the general rates; " ++ general) },
   { tax := lvTax, conds := [.ownerOccupied false], unpriced := some general },
   { tax := lvTax, conds := [.ownerOccupied true, .use [.commercial, .industrial, .agricultural, .vacant]], unpriced := some general }]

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
def home (zone : String) (area : Nat) (own : Bool := true) : String :=
  "{\"assessedValue\":5000000,\"use\":\"residential\",\"zone\":\"" ++ zone ++ "\",\"landArea\":" ++ toString area ++
  ",\"ownerOccupied\":" ++ (if own then "true" else "false") ++ "}"
-- 2 per mil of 5 000 000 on an own home: urban 250 m2 and 300 m2, non-urban 600 m2 and 700 m2, both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 (home "urban" 250)) == [10000]
#guard dues (hh 2026 (home "urban" 300)) == [10000]
#guard dues (hh 2025 (home "non-urban" 700)) == [10000]
#guard dues (hh 2026 (home "non-urban" 600)) == [10000]
-- above the limit, let land, other uses: listed, never charged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 (home "urban" 301)) == []
#guard (notes (hh 2025 (home "urban" 301))).length == 1
#guard dues (hh 2025 (home "non-urban" 701)) == []
#guard dues (hh 2025 (home "urban" 250 false)) == []
#guard (notes (hh 2025 (home "urban" 250 false))) == ["4100 地價稅 (land value tax): not computed: " ++ general]
#guard dues (hh 2025 "{\"assessedValue\":5000000,\"use\":\"commercial\",\"ownerOccupied\":true}") == []
#guard (notes (hh 2025 "{\"assessedValue\":5000000,\"use\":\"commercial\",\"ownerOccupied\":true}")).length == 1
-- an own home without a zone: not computed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"assessedValue\":5000000,\"use\":\"residential\",\"landArea\":200,\"ownerOccupied\":true}") == []
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 1

end TwGlobal.RealProperty
