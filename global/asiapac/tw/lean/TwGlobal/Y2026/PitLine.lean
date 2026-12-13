import TwGlobal.Model
import TwGlobal.Y2026.Pit.Basic
import TaxKernel.Global2.MultiYear

/-! # Taiwan 2026 (income year 2026, 115年度): the 1.x model copied to `Y2026/Pit` (namespace `TwTax26`, `pit_copy.py`)
and patched by `build/b3/tw_patch26.py` (each change marked `-- Y2026`): MOF 115年度 amounts (exemption 101,000,
standard 136,000 / 272,000, salary 227,000, brackets 610,000 / 1,380,000 / 2,770,000 / 5,190,000), retirement income
894,000, minor dependent children's exemption + 50 %, labour insurance premiums uncapped (art. 17, version 2026-01-01).
The 115年度 basic living expense was not announced by 2026-11-22: the 114年度 213,000 is kept and the line says so.
Builder 3. -/

namespace TwGlobal.Y2026
open TaxKernel TaxKernel.Global

def k26 : Country := { TwTax26.country with year := "2026" }

def evidence : String :=
  "income year 2026 (115): MOF notice 2025-11-27 amounts and brackets (A); art. 17 version 2026-01-01: minor children exemption +50 %, only personal insurance capped (A); retirement income 894,000 (A); basic living expense 115 not announced (114 value 213,000 kept, B); LI/EI 115 grades read from BLI Files/25696 (MOL order 1140091863, effective 2026-01-01); NHI 115 grades: MOHW1140153424 (2025-12-12), effective 2026-01-01, 58 grades 29500-313000; 1.x copy TwTax26 + build/b3/tw_patch26.py (builder 3)"

def h1 : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 1500000 }] }
def hKid : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 1500000 }], children := [{ age := 10 }] }
-- brackets: 1,000,000 net at 12 % less 42,700 (2025: less 41,300)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard TwTax26.taxOn 1000000 == 77300
#guard TwTax.taxOn 1000000 == 78700
-- the 610,000 edge: 5 % to 610,000 in 2026, 12 % above 590,000 in 2025
#guard TwTax26.taxOn 610000 == 30500
#guard TwTax.taxOn 610000 == 31900
-- higher exemption, deductions and band limits lower a wage earner's tax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).incomeTax < (TwTax.country.computeWith [] h1).incomeTax
-- a minor child: exemption 151,500 in 2026 (101,000 + 50 %), 97,000 in 2025 (both before the basic-living comparison)
#guard ({ people := [], deps := 1, under7 := 0, interest := 0, dividends := 0, rentalNet := 0, donations := 0, married := false, minors := 1 } : TwTax26.Ret).exemptAll == 151500
#guard ({ people := [], deps := 1, under7 := 0, interest := 0, dividends := 0, rentalNet := 0, donations := 0, married := false } : TwTax.Ret).exemptAll == 97000
#guard (k26.computeWith [] hKid).incomeTax < (k26.computeWith [] h1).incomeTax
#guard TwTax26.exemption70 - TwTax26.exemption == 50500
-- At this wage LI/EI is already capped; the changed 2026 low grade does not affect this example.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).employeeSocial == (TwTax.country.computeWith [] h1).employeeSocial

end TwGlobal.Y2026
