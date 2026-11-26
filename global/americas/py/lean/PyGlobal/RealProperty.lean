import TaxKernel.Global2

/-! # PY: impuesto inmobiliario (Ley 125/91 as amended by Ley 6380/19), kernel 2.15.0 property facts

Kernel maintainer K2b, 2026-11-23 (research PY 9). Source (secondary): PwC Worldwide Tax Summaries,
Paraguay, Corporate - Other taxes, reviewed 19.10.2026, significant developments e-invoicing only
"Real estate tax is levied annually at 1% of the fiscal value
of the property ... A tax rate of 0.5% applies if the area of rural property is smaller than five hectares and is used
for agricultural or cattle ranching. In certain areas, an additional tax is levied on the fiscal value of vacant and
semi-vacant land ... Large tracts of land in rural areas are subject to an additional tax determined on a percentage
basis and to a proportional tax of 0.5% to 1% on the fiscal value of tracts with areas ranging from 10,000 to 60,000 or
more hectares." The law was not read: the same rule in 2025 and 2026.

Inputs (`"property"`, API.md §4e.17): `cadastralValue` (the fiscal value), `use`, `landArea` (m²), `zone` (`"rural"` or
`"urban"`). Listed, not computed: the additional taxes on vacant and semi-vacant land and on large rural tracts. -/

namespace PyGlobal.RealProperty
open TaxKernel TaxKernel.Global

def name : String := "4100 impuesto inmobiliario (Ley 125/91, Ley 6380/19)"

def iiTax : String := "Impuesto inmobiliario"
def iiSrc : String := "Ley 125/91 as amended by Ley 6380/19 (municipal): 1 % a year of the fiscal value, 0,5 % for rural property under five hectares used for agriculture or cattle (PwC WWTS Paraguay, reviewed 19.10.2026; law text not read)"
def one : PropRate := { bands := [{ rateNum := 1 }], rateDen := 100 }

def levies : List PropertyLevy :=
  [{ tax := iiTax, base := .cadastralValue, conds := [.use [.residential, .commercial, .industrial, .vacant]], rate := one, statute := iiSrc },
   { tax := iiTax, base := .cadastralValue, conds := [.use [.agricultural], .above .landArea 49999], rate := one, statute := iiSrc },
   { tax := iiTax, base := .cadastralValue, conds := [.use [.agricultural], .atMost .landArea 49999, .zone ["urban"]], rate := one, statute := iiSrc },
   { tax := iiTax, base := .cadastralValue, conds := [.use [.agricultural], .atMost .landArea 49999, .zone ["rural"]],
     rate := { bands := [{ rateNum := 5 }], rateDen := 1000 }, statute := iiSrc ++ "; the 0,5 % rate" },
   { tax := "Impuesto adicional a los inmuebles baldíos y semibaldíos", conds := [.use [.vacant]],
     unpriced := some "the additional tax on vacant and semi-vacant land in certain areas: its rates and areas are not read" },
   { tax := "Impuesto adicional a los latifundios", conds := [.above .landArea 99999999],
     unpriced := some "the additional taxes on rural tracts of 10 000 hectares or more (0,5 % to 1 % and a percentage tax) are not read" }]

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
-- 1 % of 100 000 000; rural agricultural under 5 ha 0,5 %; 5 ha and more, or urban: 1 %
#guard dues (hh 2025 "{\"cadastralValue\":100000000,\"use\":\"residential\",\"landArea\":600}") == [1000000]
#guard dues (hh 2025 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":40000,\"zone\":\"rural\"}") == [250000]
#guard dues (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":50000,\"zone\":\"rural\"}") == [500000]
#guard dues (hh 2026 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":40000,\"zone\":\"urban\"}") == [500000]
-- agricultural under 5 ha without a zone: not computed; vacant land: 1 % and the surcharge listed
#guard dues (hh 2025 "{\"cadastralValue\":50000000,\"use\":\"agricultural\",\"landArea\":40000}") == []
#guard dues (hh 2025 "{\"cadastralValue\":10000000,\"use\":\"vacant\",\"landArea\":400}") == [100000]
#guard (notes (hh 2025 "{\"cadastralValue\":10000000,\"use\":\"vacant\",\"landArea\":400}")).length == 1
#guard dues (hh 2025 "") == []
#guard (notes (hh 2025 "")).length == 3

end PyGlobal.RealProperty
