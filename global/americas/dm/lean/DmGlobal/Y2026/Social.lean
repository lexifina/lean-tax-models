import DmGlobal.Model

/-!
# Dominica 2026: Social Security (2200 employer, 2300 self-employed)

DSS official pages (entries 15 and 6, B): employer 8.00 % for employees with
redundancy cover (7.75 % for the others, not distinguished) from 1.1.2026 (page modified 2.1.2026, capture 13.2.2026,
live 23.11.2026; 7.75 % in 2025), insurable earnings $7,000 a month (S.R.O. 22 of 2019, unchanged); self-employed 13.75 %
from 1.1.2026 (13.50 % in 2025) on up to 84,000 a year. The enacting S.R.O.s are not identified (the DSS schedule is the
evidence).
-/

namespace DmGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon DmGlobal

def ss26 : Contribution := Contribution.flatCapped "Social Security (employer)" 800 (7000 * 12)

def sscF26 : Family := employerFamily "2200 Social Security employer" [ss26]
  "DSS Employees page (page modified 2.1.2026, captures 13.2.2026 and 23.11.2026): employer 8.00 % for employees with redundancy cover (7.75 % for the others, not distinguished) from 1.1.2026; insurable earnings $7,000 a month (S.R.O. 22 of 2019); B"

def selfF26 : Family := Social.selfFamily 1375
  "DSS Self-employed page (page modified 2.1.2026, captures 18.4.2026, 21.7.2026): 13.75 % of income up to 84,000 a year from 1.1.2026; B"

-- year boundary: 60,000 a year of wages: 4650 in 2025 (7.75 %), 4800 in 2026 (8.00 %); above the ceiling both stop at 84,000
#guard Social.ss.amount 60000 == 4650
#guard ss26.amount 60000 == 4800
#guard Social.ss.amount 100000 == 6510
#guard ss26.amount 100000 == 6720
#guard Social.selfFee 1350 100000 == 11340
#guard Social.selfFee 1375 100000 == 11550
#guard Social.selfFee 1375 84000 == Social.selfFee 1375 100000

end DmGlobal.Y2026.Social
