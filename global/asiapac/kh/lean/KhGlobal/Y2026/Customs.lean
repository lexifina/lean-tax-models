import KhGlobal.Customs

/-! # Cambodia 2026: customs import duty (5123)
The 2025 tariff (WTO IDB 2025) with the one modelled change of the WTO IDB 2026 notification for Cambodia (C116;
research entry 4): portable data-processing machines 8471.30 (national lines 8471.30.20 and
8471.30.90) 7 % -> 0 %. The other change (2710.12.21: 0,02 USD/l -> 15 % + 0,02 USD/l) is no model line. The IDB gives
no date of effect within 2026: taken for every 2026 event. -/

namespace KhGlobal.Y2026
open TaxKernel TaxKernel.Global

def lines26 := KhGlobal.Customs.tariff.lines.map fun l =>
  if l.hs == "847130" then
    { l with adValoremBp := 0, statute := "8471.30 (national lines 84713020, 84713090): 0.0% (2025: 7.0%; WTO IDB 2026 notification for Cambodia (C116), research entry 4)" }
  else l

def tariff26 : TariffRule := { KhGlobal.Customs.tariff with lines := lines26 }

def customs26 : Family := customsFamily [tariff26] "5123 customs import duty (WTO IDB 2025)"

def customsUnsupported26 (g : CanonGlobal) : List String := tariff26.unknown g

-- a (8471.30.20) from CN with customs value 12 345: 0 in 2026; 7 % = 864 through the 2025 tariff
#guard (tariff26.charges (KhGlobal.Customs.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":24690,\"hs\":\"84713020\",\"origin\":\"CN\",\"customsValue\":12345}]}")).map (·.due) == [0]
#guard (KhGlobal.Customs.tariff.charges (KhGlobal.Customs.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":24690,\"hs\":\"84713020\",\"origin\":\"CN\",\"customsValue\":12345}]}")).map (·.due) == [864]
-- clothing (610910) from CN: 15 % in both years
#guard (tariff26.charges (KhGlobal.Customs.custT "{\"id\":\"t\",\"household\":{\"id\":\"t\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"clothing\",\"amount\":24690,\"hs\":\"610910\",\"origin\":\"CN\",\"customsValue\":12345}]}")).map (·.due) == [1851]
#guard lines26.length == KhGlobal.Customs.tariff.lines.length

end KhGlobal.Y2026
