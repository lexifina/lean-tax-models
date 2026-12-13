import VnGlobal.Model
import VnGlobal.Y2026.Pit.Basic
import TaxKernel.Global2.MultiYear

/-! # Viet Nam 2026: the 1.x model copied to `Y2026/Pit` (namespace `VnTax26`, `pit_copy.py`) and patched by
`build/b3/vn_patch26.py`: Law 109/2025/QH15 art. 9 five-band wage tariff from tax period 2026 and family deductions
15.5 / 6.2 million VND a month from 1 January 2026 (Resolution 110/2025/UBTVQH15). Builder 3. Sixth session (`vn_patch26b.py`): official texts (research D2), deductions wired into `out`, SI cap
dated by half-year. -/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global

def k26 : Country := { VnTax26.country with year := "2026" }

def evidence : String :=
  "tax period 2026: Luật 109/2025/QH15 (Công báo 37, 22-01-2026) art. 9 tariff 5 / 10 / 20 / 30 / 35 % (monthly 10 / 30 / 60 / 100 m), art. 10 deductions 15.5 m / 6.2 m a month, art. 29 (2) (from tax period 2026); employee SI cap 20 x lương cơ sở: 2,340,000 to 30.6.2026, 2,530,000 from 1.7.2026 (Nghị định 161/2026 art. 3 (2)), wages spread evenly; official texts (research D2, A); employee BHYT 1.5 % (Nghị định 188/2025/NĐ-CP Điều 6 khoản 1 a)) on the BHXH base and BHTN 1 % (Luật Việc làm 74/2025/QH15 Điều 33-34, Nghị định 374/2025/NĐ-CP Điều 4 khoản 1) to 20 x the region I minimum wage 5,310,000, deducted before PIT (Luật 109/2025 Điều 8 khoản 2); Công báo texts read by builder 3 (A)"

-- annual taxable 360 m: 5 % x 120 m + 10 % x 240 m = 30 m; 2025: 3 + 6 + 14.4 + 28.8 = 52.2 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard VnTax26.sched.tax Rule.unitDown 360000000 == 30000000
#guard VnTax.sched.tax Rule.unitDown 360000000 == 52200000
-- the 10 m a month (120 m a year) edge: 5 % below in both tariffs; above it 10 % in 2026, 10 % above 60 m in 2025
#guard VnTax26.sched.tax Rule.unitDown 120000000 == 6000000
#guard VnTax.sched.tax Rule.unitDown 120000000 == 9000000
-- top band: 35 % above 1 200 m (2026), above 960 m (2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard VnTax26.sched.tax Rule.unitDown 1300000000 - VnTax26.sched.tax Rule.unitDown 1200000000 == 35000000
#guard VnTax26.selfDeduction == 186000000 && VnTax26.dependantDeduction == 74400000

def hW : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 600000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hW).incomeTax < (VnTax.country.computeWith [] hW).incomeTax
-- 600 m (50 m a month): above the first-half cap only: 6 x 3,744,000 + 6 x 4,000,000
-- BHXH alone: 6 x 3,744,000 + 6 x 4,000,000
#guard VnTax26.siWith { siCapMonthly := some 46800000, siCapMonthly2 := some 50600000 } 600000000 == 46464000
-- seventh session (vn_patch26c.py): + BHYT 6 x 702,000 + 6 x 750,000 = 8,712,000 + BHTN 12 x 500,000 = 6,000,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hW).employeeSocial == 61176000

-- sixth session (vn_patch26b.py): deductions 15.5 m wired into `out`: 240 m wages, single: SI 19.2 m;
-- 2026: 240 - 19.2 - 186 = 34.8 m x 5 % = 1.74 m; 2025: 240 - 25.2 - 132 = 82.8 m: 3 m + 10 % x 22.8 m = 5.28 m
def hD : HouseholdLine := { id := "d", adults := [{ age := 40, wages := 240000000 }] }
-- seventh session: BHYT 1.5 % (3.6 m) and BHTN 1 % (2.4 m) also deducted: 240 - 25.2 - 186 = 28.8 m x 5 % = 1.44 m
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hD).incomeTax == 1440000
#guard (VnTax.country.computeWith [] hD).incomeTax == 5280000
-- SI cap by half-year: 1 200 m wages: 6 x 3,744,000 + 6 x 4,048,000 (2026) vs 12 x 3,744,000 (2025)
def hS : HouseholdLine := { id := "s", adults := [{ age := 40, wages := 1200000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard VnTax26.siWith { siCapMonthly := some 46800000, siCapMonthly2 := some 50600000 } 1200000000 == 46752000
-- seventh session: + BHYT 6 x 702,000 + 6 x 759,000 = 8,766,000 (BHXH caps) + BHTN 12 x 1,000,000 (below 106.2 m)
#guard (k26.computeWith [] hS).employeeSocial == 67518000
#guard (VnTax.country.computeWith [] hS).employeeSocial == 65256000
-- below both caps: SI equal in both years (8 % of 240 m)
-- below every cap: 2026 10.5 % (8 + 1.5 + 1) of 240 m; 2025 also 10.5 % after HH1 applies the official BHYT/BHTN provisions
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hD).employeeSocial == 25200000 && (VnTax.country.computeWith [] hD).employeeSocial == 25200000
-- BHTN cap: 1 500 m (125 m a month): 12 x 1,062,000 = 12,744,000; BHYT at the BHXH caps 8,766,000; BHXH 46,752,000
def hU : HouseholdLine := { id := "u", adults := [{ age := 40, wages := 1500000000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hU).employeeSocial == 46752000 + 8766000 + 12744000
-- region input: vnUiBaseCapMonthly 99.2 m (region II-like): 12 x 992,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard VnTax26.uiWith { uiCapMonthly := some 99200000 } 1500000000 == 11904000
-- uncapped: 1 % of 1 500 m
#guard VnTax26.uiWith {} 1500000000 == 15000000

end VnGlobal.Y2026
