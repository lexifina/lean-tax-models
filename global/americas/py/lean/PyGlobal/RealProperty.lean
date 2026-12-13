import TaxKernel.Global2

/-! # PY municipal property tax: ordinary rate and the sole-property exception

Primary review 2026-11-26, years 2025 and 2026.
Ley 125/1991 (promulgated 1992-01-09), art.61, official DNIT scan p.20:
"La tasa impositiva del impuesto será del 1% (uno por ciento). Para los inmuebles rurales,
menores de 5 hectáreas la tasa impositiva será del 0.50% (cero punto cincuenta por ciento),
siempre que sea única propiedad destinada a la actividad agropecuaria."
The whole-square-metre boundary below is 49,999: strictly less than five hectares (50,000 m2).
https://www.dnit.gov.py/documents/47797/47809/P+-+Ley+N%C2%BA+125-91.pdf/63cf3ff2-2b45-5920-cfc0-e562ff41ced9?t=1681419762494
SHA256 bbabff8e040d11fb60b2c82b2cd41f77d2e59fdf8b6f44a2d7ab534419d1bb4b.

Ley 5513/2015 (2015-10-23), art.1, amends arts.60/62/66/70/74, not art.61.
Art.60: "La base imponible constituirá la valuación fiscal de los inmuebles establecida
por el Servicio Nacional de Catastro". Art.74: "sumando el total de inmuebles en cada región,
que posea él y su cónyuge, la sociedad conyugal ... y los hijos ... bajo patria potestad".
https://www.catastro.gov.py/public/d98b4c_ley%205513-15.pdf
SHA256 c3925b05504b6f2c11d83b8c9814a298e1da22503e18529b8c86ede5aafbd9b0.
The regional aggregate, ownership duration and exempt-owner facts are not reconstructed.

Year-specific fiscal valuation sources: Decreto3165/2024 (2024-12-26), art.1, for2025;
Decreto5181/2025 (2025-12-23), art.1, for2026. Both retain Ley125 and Ley5513 in their legal basis.
https://www.catastro.gov.py/public/ce3554_DECRETO3165.pdf
SHA256 df2c82c5b5f33a5bbf86e09fb5b88de4c03f76c6f4557e2d1eafb763fcff5a14.
https://www.catastro.gov.py/public/0dc857_DECRETO5181.pdf
SHA256 184441debcb569dee33b9fa34e23a27e3eaff5bb468397cbdcb364ed439230b4.
Input cadastralValue must be that year's fiscal value; annual valuations are not calculated here.
National statute, municipal levy in Paraguay; no Asuncion tariff is applied to another municipality.

The general rate applies without a new input. Boolean property.soleAgriculturalProperty=true
states the exception's legal ownership condition. A count of economic farms is not substituted
for the number of legally distinct agricultural properties. Missing/false is the ordinary rate;
the missing exception is stated in notes. The existing family name is a year-dispatch key.
Detailed quotes, conditions, limits and evidence: owners/PY/PROPERTY_REVIEW.md. -/

namespace PyGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100 impuesto inmobiliario (Ley 125/91, Ley 6380/19)"

def iiTax : String := "Impuesto inmobiliario"
def iiSrc : String := "Ley125/1991 art61: ordinary1%; rural agricultural property below5ha: 0.50% only when it is the sole agricultural property; Ley5513/2015 art1 (art60): supplied fiscal value for the relevant year; municipal levy, Paraguay; 2025 Decreto3165/2024, 2026 Decreto5181/2025"
def one : PropRate := { bands := [{ rateNum := 1 }], rateDen := 100 }

def levies (soleAgriculturalProperty : Bool := false) : List PropertyLevy :=
  [{ tax := iiTax, base := .cadastralValue, conds := [.use [.residential, .commercial, .industrial, .vacant]], rate := one, statute := iiSrc },
   { tax := iiTax, base := .cadastralValue, conds := [.use [.agricultural], .above .landArea 49999], rate := one, statute := iiSrc },
   { tax := iiTax, base := .cadastralValue, conds := [.use [.agricultural], .atMost .landArea 49999, .zone ["urban"]], rate := one, statute := iiSrc },
   { tax := iiTax, base := .cadastralValue, conds := [.use [.agricultural], .atMost .landArea 49999, .zone ["rural"]],
     rate := if soleAgriculturalProperty then { bands := [{ rateNum := 5 }], rateDen := 1000 } else one, statute := iiSrc },
   { tax := "Impuesto adicional a los inmuebles baldíos y semibaldíos", conds := [.use [.vacant], .zone ["urban"]],
     unpriced := some "Ley125 arts68-70, art70 amended by Ley5513/2015 art1: urban vacant-land supplement; ownership duration, exclusions and semi-vacant status not modelled" },
   { tax := "Impuesto adicional a los inmuebles rurales", conds := [.zone ["rural"]],
     unpriced := some "Ley125 art74 as replaced by Ley5513/2015 art1: regional rural-property supplement; region and combined owner, spouse and minor-child acreage not modelled" }]

def transfers : List TransferLevy := []

def soleProperty (g : CanonGlobal) : Bool :=
  readProp g.raw "soleAgriculturalProperty" readBoolVal == .flag true

def family : Family :=
  { (propertyLevyFamily name (levies false) transfers) with
    run := fun args g prior => (propertyLevyFamily name (levies (soleProperty g)) transfers).run args g prior }

def notes (g : CanonGlobal) : List String :=
  propertyLevyNotes (levies (soleProperty g)) transfers g ++
    (if readPropUse g.raw == .text "agricultural" && readPropZone g.raw == .text "rural" &&
        (match readPropNum g.raw .landArea with | .num a => decide (a < 50000) | _ => false) &&
        !soleProperty g then
      ["Impuesto inmobiliario: sole agricultural property condition for the reduced rate not established; ordinary1% applies to the supplied fiscal value; state property.soleAgriculturalProperty=true only when Ley125 art61's ownership condition holds"]
     else [])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 1 % of 100 000 000; sole rural agricultural property under 5 ha 0,5 %; 5 ha and more, or urban: 1 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"cadastralValue\":100000000,\"use\":\"residential\",\"landArea\":600}") == [1000000]
#guard dues (hh 2025 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":40000,\"zone\":\"rural\",\"soleAgriculturalProperty\":true}") == [250000]
#guard dues (hh 2025 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":40000,\"zone\":\"rural\"}") == [500000]
#guard dues (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":50000,\"zone\":\"rural\"}") == [500000]
#guard dues (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":40000,\"zone\":\"urban\"}") == [500000]
-- agricultural under 5 ha without a zone: not computed; vacant land: 1 % and the surcharge listed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":40000}") == []
-- provenance: statute (Ley 125/1991 art. 61: 1 %; rural "menores de 5 hectáreas" 0,50 % if sole agricultural property:
-- 49 999 m2 -> 50 000 000 x 0,5 % = 250 000; 50 000 m2 (= 5 ha, not less) -> x 1 % = 500 000; urban 49 999 m2 -> 1 % = 500 000)
#guard dues (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":49999,\"zone\":\"rural\",\"soleAgriculturalProperty\":true}") == [250000]
#guard dues (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":50000,\"zone\":\"rural\",\"soleAgriculturalProperty\":true}") == [500000]
#guard dues (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":49999,\"zone\":\"urban\"}") == [500000]
-- provenance: statute (Ley 125/1991 art. 61: ordinary 1 %; the reduced rate concerns only rural land "menores de 5 hectáreas";
-- urban agricultural land of exactly 5 ha (50 000 m2) is taxed once at 1 %: 50 000 000 x 1 % = 500 000, a single charge)
#guard dues (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":50000,\"zone\":\"urban\"}") == [500000]
-- provenance: statute (Ley 125/1991 art. 61: the sole-property note concerns only rural land under 5 ha: 49 999 m2 -> 2 notes, 50 000 m2 -> 1)
#guard (notes (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":49999,\"zone\":\"rural\"}")).length == 2
#guard (notes (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":50000,\"zone\":\"rural\"}")).length == 1
#guard dues (hh 2025 "{\"cadastralValue\":10000000,\"use\":\"vacant\",\"landArea\":400,\"zone\":\"urban\"}") == [100000]
#guard (notes (hh 2025 "{\"cadastralValue\":10000000,\"use\":\"vacant\",\"landArea\":400,\"zone\":\"urban\"}")).length == 1
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 3

end PyGlobal.RealProperty
