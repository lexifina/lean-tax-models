import BsGlobal.Pit

/-!
# The Bahamas 2025: employer National Insurance (2200)

Source: National Insurance (Contributions) (Amendment) Regulations, 2024 (S.I. 37 of 2024, in force 1 July 2024; copy): Fifth Schedule "Employed persons ... Basic wages 3.9
[employed person] 5.9 [employer] 9.8 [total]"; reg. 23 (1A): an increase "of one and one half percent ... shared
equally between the employer and employed person commencing the 1st day of July 2024": employer 5.9 + 0.75 = 6.65 %.
Ceiling: 2025 fix (2026-11-23, FINDINGS BS 2025-FIX-1): $3,510 a month, the biennial adjustment of July 2024
under reg. 52 (RPI + 2 % every second year; Deloitte Bahamas Highlights 2025 and 2026), not the last printed $2,600.

-/

namespace BsGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

def ni : Contribution := Contribution.flatCapped "National Insurance (employer)" 665 (3510 * 12)
def sscF : Family := employerFamily "2200 National Insurance employer" [ni] "NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 5.9 % + reg. 23 (1A) 0.75 % = 6.65 %; ceiling $3,510 a month (July 2024 biennial adjustment, reg. 52; Deloitte Bahamas Highlights 2025)"

def families : List Family := [sscF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0)) "employer NI 6.65 % to the ceiling of $3,510 a month (July 2024 adjustment, secondary source); the 65+ rate (5.4 %) not modelled"

#guard ni.amount 20000 == 1330
-- 2025 fix: above the old printed ceiling ($2,600 a month: 2,074) the employer pays 6.65 % of 42,120 = 2,800
#guard ni.amount 100000 == 2800

end BsGlobal.Social
