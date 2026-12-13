import DmGlobal.Model
import TaxKernel.WellFormed

/-!
# Dominica 2026: Social Security (2200 employer, 2300 self-employed)

DSS official pages (research dm.json entries 15 and 6, reviewer R20, B; builder B17): employer 8.00 % for employees with
redundancy cover (7.75 % for the others, not distinguished) from 1.1.2026 (page modified 2.1.2026, capture 13.2.2026,
live 23.11.2026; 7.75 % in 2025), insurable earnings $7,000 a month (S.R.O. 22 of 2019, unchanged); self-employed 13.75 %
from 1.1.2026 (13.50 % in 2025) on up to 84,000 a year. The enacting S.R.O.s are not identified (the DSS schedule is the
evidence).
-/

namespace DmGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon DmGlobal

def ss26 : Contribution := Contribution.flatCapped "Social Security (employer)" 800 (ssInsurableMonth * 12)

-- provenance: property (well-formedness of the parameter record)
theorem ss26_valid : TaxKernel.Contribution.wf ss26 = true := by decide

def sscF26 : Family := employerFamily "2200 Social Security employer" [ss26]
  "DSS Employees page (page modified 2.1.2026, captures 13.2.2026 and 23.11.2026): employer 8.00 % for employees with redundancy cover (7.75 % for the others, not distinguished) from 1.1.2026; insurable earnings $7,000 a month (S.R.O. 22 of 2019); builder B17, B"

/-- Self-employed rate from 1.1.2026 in basis points: DSS Self-employed Payment of Contributions page (13.12.2026):
"13.75% of their total income for the preceding year". -/
def selfRate26 : Int := 1375

def selfF26 : Family := Social.selfFamily selfRate26
  "DSS Self-employed page (page modified 2.1.2026, captures 18.4.2026, 21.7.2026): 13.75 % of income up to 84,000 a year from 1.1.2026; builder B17, B"

-- year boundary: 60,000 a year of wages: 4650 in 2025 (7.75 %), 4800 in 2026 (8.00 %); above the ceiling both stop at 84,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard Social.ss.amount 60000 == 4650
#guard ss26.amount 60000 == 4800
#guard Social.ss.amount 100000 == 6510
#guard ss26.amount 100000 == 6720
#guard Social.selfFee 1350 100000 == 11340
#guard Social.selfFee 1375 100000 == 11550
#guard Social.selfFee 1375 84000 == Social.selfFee 1375 100000

end DmGlobal.Y2026.Social
