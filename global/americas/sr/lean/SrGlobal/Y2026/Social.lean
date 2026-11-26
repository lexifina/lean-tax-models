import SrGlobal.Social

/-!
# Suriname 2026: employer Algemeen Pensioen premium (2200)

Wet Algemeen Pensioen 2014 (S.B. 2014 no. 113, archived) art. 8 lid 2: the premium rises by half a
point each 1 January from 2016 to at most 28 %: 8 % in 2025, 8.5 % in 2026; the employer pays half (lid 7 b): 4.25 %;
maximum bijdragegrondslag SRD 5,000 a month (lid 3) as in 2025 (staatsbesluiten under lid 6 not read, as in 2025). The
only 2024-26 amendment, the Aanpassingswet nieuw BW (S.B. 2024 no. 168), changes arts. 1 and 3, not art. 8 (research
sr 16).
-/

namespace SrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

def ap26 : Contribution := Contribution.flatCapped "Algemeen Pensioen premie (werkgeversaandeel)" 425 SrGlobal.Social.maxGrondslag
def fam26 : Family := employerFamily "2200 Algemeen Pensioen (werkgever)" [ap26] "Wet Algemeen Pensioen 2014 art. 8 leden 1-3, 5, 7: employer half of 8.5 % (2026: + 0.5 point on 1 January, lid 2) up to SRD 5,000 a month" (inBp := 10000) (oecd := .sscEmployer) (level := .social)

def families : List Family := [fam26]

def notes26 (g : CanonGlobal) : List String :=
  when (g.household.adults.any (·.wages > 0) || g.entity == .company) "Algemeen Pensioen employer 4.25 % (half of 8.5 %) up to SRD 60,000 a year: the yearly 0.5-point steps of art. 8 lid 2 taken as applied and the 2014 bijdragegrondslag limits as unchanged (staatsbesluiten under art. 8 lid 6 not read); minimum base SRD 500 not applied; health insurance (Wet Nationale Basiszorgverzekering) premium not modelled"

-- the changed rate, 2026 and 2025: 4.25 % vs 4 % of 50,000; at the ceiling SRD 60,000: 2,550 vs 2,400
#guard ap26.amount 50000 == 2125
#guard SrGlobal.Social.ap.amount 50000 == 2000
#guard ap26.amount 1000000 == 2550
#guard SrGlobal.Social.ap.amount 1000000 == 2400

end SrGlobal.Y2026.Social
