import GdGlobal.Social

/-!
# Grenada 2026: employer National Insurance (2200)

National Insurance (Collection of Contributions) Regulations (Cap. 205) Schedule as amended by S.R.O. 43 of 2023, Part I
(the employer's rows, as the 2025 model reads them) row "January 1, 2026: 7.25 %" (7 % in 2025); maximum insurable
earnings $5,200 a month (Part III) unchanged. No NI S.R.O. in the complete 2024-25 lists on laws.gov.gd (
B: the 2026 S.R.O. list was still empty, so a 2026 order changing the schedule would not be seen).
-/

namespace GdGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def ni26 : Contribution := Contribution.flatCapped "National Insurance (employer)" 725 (5200 * 12)
def sscF26 : Family := employerFamily "2200 National Insurance employer" [ni26] "NI (Collection of Contributions) Regs Cap. 205 Sched. Part I (S.R.O. 43/2023): 7.25 % from 1 Jan 2026 to $5,200 a month (Part III)"

def families : List Family := [sscF26]

def notes26 (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0)) "employer NI 7.25 % to $5,200 a month (S.R.O. 43 of 2023 Part I, 1.1.2026 row); Part I read as the employer's rows from content (heading not read)"

-- the changed rate, 2026 and 2025: wages 50,000: 3,625 vs 3,500; above the ceiling (62,400 a year): 4,524 vs 4,368
#guard ni26.amount 50000 == 3625
#guard GdGlobal.Social.ni.amount 50000 == 3500
#guard ni26.amount 100000 == 4524
#guard GdGlobal.Social.ni.amount 100000 == 4368

end GdGlobal.Y2026.Social
