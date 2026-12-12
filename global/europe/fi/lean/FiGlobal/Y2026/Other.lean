import FiGlobal.Other

/-!
# FI 2026: käyttövoimavero (builder 5, research c2025/fi.json entry 6)
Ajoneuvoverolaki 11 § as in finland-law (tag ajoneuvoverolaki/2003-1281-current; Finlex lists 815/2024 as the latest of 42
amending acts, none in force in 2026): 1 and 2 kohta unchanged; the voimaantulosäännös of 815/2024 ends on 31.12.2025, so
from 1.1.2026 a pakettiauto (N1) pays 0,9 senttiä a day per started 100 kg whatever its non-petrol fuel (3 kohta).
-/

namespace FiGlobal.Y2026.Other
open TaxKernel TaxKernel.Global FiGlobal.Other

def kv26 : List VehicleTax :=
  kv25 ++ [kvRule ["van"] [.diesel, .lpg, .hydrogen, .electric, .pluginHybrid, .hybrid, .cng] 32850 "Ajoneuvoverolaki 11 § 1 mom. 3 kohta (815/2024, from 1.1.2026): pakettiauto, 0,9 senttiä a day per started 100 kg (x 365)"]
def families : List Family := [kvF kv26]
def notes26 (g : CanonGlobal) : List String := kvNotes [] false kv26 g

-- 2026: diesel van 2 500 kg: 25 x 0,9 c x 365 = 82,1 -> 82 (2025: not computed, 0); diesel car 1 500 kg 301 in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kvSum kv26 2026 { kind := "van", fuel := .diesel, massKg := 2500 } == 82
#guard kvSum kv25 2025 { kind := "van", fuel := .diesel, massKg := 2500 } == 0
#guard kvSum kv26 2026 { kind := "car", fuel := .diesel, massKg := 1500 } == 301
#guard kvSum kv26 2026 { kind := "van", fuel := .petrol, massKg := 2500 } == 0

end FiGlobal.Y2026.Other
