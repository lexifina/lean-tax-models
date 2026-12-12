import TaxKernel.Global2

/-! # CR: impuesto sobre bienes inmuebles (Ley 7509) and impuesto sobre traspasos (Ley 6999), kernel 2.15.0 property facts

Sources (official SINALEVI texts read 2026-11-26, grade A; both `Vigente` for 2025 and 2026):
* **Ley 7509, Ley de Impuesto sobre Bienes Inmuebles** (SINALEVI ficha 26598, v11/148757, `cr/law/ley7509_ibi_sinalevi_v148757.txt`):
  - **art. 23**: "En todo el país, el porcentaje del impuesto será de un cuarto por ciento (0,25%) y se aplicará sobre
    el valor del inmueble registrado por la Administración Tributaria."
  - **art. 4 e)**: "Los inmuebles que constituyan bien único de los sujetos pasivos (personas físicas) y tengan un valor
    máximo equivalente a cuarenta y cinco salarios base; no obstante, el impuesto deberá pagarse sobre el exceso de esa
    suma." (Not modelled: the input contract has no sole-property flag; noted as upper bound.)
* **Ley 6999, Ley del Impuesto sobre Traspasos de Bienes Inmuebles** (SINALEVI ficha 13266, v3/89981,
  `cr/law/ley6999_traspasos_sinalevi_v89981.txt`):
  - **art. 6º**: "Son contribuyentes del impuesto, por partes iguales, los trasmitentes y los adquirentes en los
    negocios indicados en los artículos primero y segundo del capítulo I de esta ley, quienes para dicho efecto serán
    responsables solidarios." (Each party bears 0,75 %, half of the 1,5 % tariff.)
  - **art. 7**: "...se calculará sobre el valor real de la transacción, que deberá ser acorde con el valor usual de
    mercado y nunca podrá ser menor al mayor valor registrado por cualquiera de los métodos de actualización de valores
    de la Ley del Impuesto sobre Bienes Inmuebles."
  - **art. 8º**: "La tarifa del impuesto será del uno y medio por ciento (1,5 %)."
  - **art. 5º**: minor-value and vivienda-popular exemptions not applied (upper bound). -/

namespace CrGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100/4400 bienes inmuebles y traspasos (Leyes 7509, 6999)"

def ibi : PropertyLevy :=
  { tax := "Impuesto sobre bienes inmuebles (Ley 7509)", base := .assessedValue,
    rate := { bands := [{ rateNum := 25 }], rateDen := 10000 },
    statute := "Ley 7509 art. 23 (SINALEVI v148757): 0,25 % anual sobre el valor del inmueble registrado por la municipalidad" }

def levies : List PropertyLevy := [ibi]

def trTax : String := "Impuesto sobre traspasos de bienes inmuebles (Ley 6999)"

def transfers : List TransferLevy :=
  [{ tax := trTax, side := .buyer, base := .priceOr [.assessedValue],
     rate := { bands := [{ rateNum := 75 }], rateDen := 10000 },
     statute := "Ley 6999 arts. 6, 7 y 8 (SINALEVI v89981): tarifa 1,5 % sobre el mayor entre el valor real de transacción y el valor registrado, contribuyentes por partes iguales transmitente y adquirente (0,75 % adquirente)" },
   { tax := trTax, side := .seller, base := .priceOr [.assessedValue],
     rate := { bands := [{ rateNum := 75 }], rateDen := 10000 },
     statute := "Ley 6999 arts. 6, 7 y 8 (SINALEVI v89981): tarifa 1,5 % sobre el mayor entre el valor real de transacción y el valor registrado, contribuyentes por partes iguales transmitente y adquirente (0,75 % transmitente)" }]

def family : Family := propertyLevyFamily name levies transfers

def notes (g : CanonGlobal) : List String :=
  propertyLevyNotes levies transfers g ++
  (if (ibi.charges g).isEmpty then [] else
    ["Impuesto sobre bienes inmuebles (CR): Ley 7509 art. 4 e) bien único exemption for natural persons up to 45 salarios base not applied (no sole-property input flag; upper bound)",
     "Impuesto Solidario para el Fortalecimiento de Programas de Vivienda (CR, Ley 8683 arts. 1, 5, 6 a, SINALEVI v148964): applies only to residential properties whose construction value exceeds CRC 145M (2025) / CRC 143M (2026, DE 45358-H); not applied because residential use and separate construction value are not in the input contract"])

def t (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def hh (y : Nat) (prop : String) : CanonGlobal :=
  t ("{\"id\":\"h\",\"year\":" ++ toString y ++ ",\"household\":{\"id\":\"h\",\"adults\":[{\"age\":40}]}" ++
     (if prop == "" then "" else ",\"property\":" ++ prop) ++ "}")
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)
-- 0,25 % of 40 000 000 = 100 000; Ley 6999 art. 6 & 8: 0,75 % each side (buyer 375 000, seller 375 000 on 50M; 450 000 on 60M)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"assessedValue\":40000000}") == [100000]
#guard dues (hh 2025 "{\"assessedValue\":40000000,\"transfers\":[{\"price\":50000000,\"date\":\"2025-06-01\"}]}") == [100000, 375000]
#guard dues (hh 2026 "{\"assessedValue\":60000000,\"transfers\":[{\"price\":50000000}]}") == [150000, 450000]
-- seller pays 0,75 % (Ley 6999 art. 6: por partes iguales)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"assessedValue\":40000000,\"transfers\":[{\"price\":50000000,\"role\":\"seller\"}]}") == [100000, 375000]
#guard dues (hh 2026 "{\"assessedValue\":40000000,\"transfers\":[{\"price\":50000000,\"role\":\"seller\"}]}") == [100000, 375000]
-- no "property": nothing booked, two levies listed
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 2
-- a transfer without the registered value is not computed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues (hh 2025 "{\"transfers\":[{\"price\":50000000}]}") == []

end CrGlobal.RealProperty
