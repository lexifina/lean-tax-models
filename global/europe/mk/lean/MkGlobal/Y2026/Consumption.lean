import MkGlobal.Consumption

/-!
# MK 2026: excise on cigarettes (builder 5, research c2025/mk.json entry 2)
Закон за акцизите чл. 84-а with one more 1 January step of чл. 124-а (+0,23 MKD a piece): 3,943 MKD a piece + 9 % of the
retail price, at least 4,143 MKD a piece from 1.1.2026 (B: unofficial consolidation; no 2025-26 amendment on the Customs page).
-/

namespace MkGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global MkGlobal.Consumption

def cig26 : ExciseRule :=
  { cig25 with perUnitNum := 3943, minNum := 4143, statute := "Закон за акцизите чл. 84-а и чл. 124-а (2026: 3,943 MKD a piece + 9 % of the retail price, at least 4,143 MKD a piece)" }
/-- Standard alcohol releases: read Customs arts. 57-59 and the current Ministry act record. -/
def alcohol26 : List ExciseRule :=
  alcohol25.map fun r => { r with statute := r.statute ++
    "; 2026 standard releases: Customs-hosted consolidation through209/2023 arts57-59 read, full265/2024 amendment read (no alcohol-rate substitution); current Ministry of Justice principal49251 and amending68706 records read26Nov2026 list265/2024 as latest amendment and active law. Beer4MKD/litre/ABVpercent, still/sparkling wine0, ethyl/spirits340MKD/purelitre20C. GradeB: official register and official-hosted consolidation, full Gazette coverage unproven. Intermediate/fermented categories, producer refunds and release facts require separate classification." }

def families : List Family :=
  [excF ([cig26] ++ alcohol26)]


-- 2026: 200 for 1 500 MKD: 788 + 135 = 923 (2025: 877); 200 for 300 MKD: 788 + 27 = 815 < 828 -> 828 (2025: 782)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cig26.dutyOn { good := .cigarettes, amount := 1500, quantity := 200000 } {} == 923
#guard cig26.dutyOn { good := .cigarettes, amount := 300, quantity := 200000 } {} == 828
#guard cig25.dutyOn { good := .cigarettes, amount := 1500, quantity := 200000 } {} == 877

end MkGlobal.Y2026.Consumption
