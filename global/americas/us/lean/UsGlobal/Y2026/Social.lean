import UsGlobal.Social
import UsGlobal.Y2026.PitLine

/-!
# United States 2026: 2200 employer FICA and FUTA

* 26 U.S.C. § 3111 (a) 6.2 %, (b) 1.45 %: not amended in 2025-26 (united-states-law). § 3121 (a) (1) with the 2026
  contribution and benefit base: SSA, "Cost-of-Living Increase and Other Determinations for 2026" (Federal Register
  2025-19763, 3.11.2025); IRS Topic no. 751: "For earnings in 2026, this base limit is $184,500."
* FUTA § 3301 6 % on $7,000 (§ 3306 (b) (1)) less the § 3302 credit: not amended (unchanged, as 2025).
-/

namespace UsGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon UsGlobal

-- Y2026: OASDI (employer) to $184,500 (Compare26.Us.wageBase, the 2026 copy's base)
def oasdi : Contribution := Contribution.flatCapped "OASDI (employer)" 620 Compare26.Us.wageBase

/-- DOL/ETA final2026 FUTA credit table, updated10Nov2026:
California credit reduction1.5%, BCR waiver approved; ordinary0.6% plus1.5%=2.1%.
https://oui.doleta.gov/unemploy/docs/final_credit_states_2026.xlsx
Read26Nov2026. California employer with ordinary state credit, first$7000 per employee. -/
def futaCalifornia2026 : Contribution :=
  Contribution.flatCapped "FUTA (California 2026 credit reduction included)" 210 7000

def sscF : Family :=
  let ca := employerFamily "2200 employer FICA and FUTA" [oasdi, UsGlobal.Social.hi, futaCalifornia2026]
    "26 U.S.C. § 3111 (a) 6.2 % to $184,500 (SSA, FR 2025-19763; IRS Topic 751), (b) 1.45 %; §§3301,3306(b)(1),3302(c)(2): ordinary0.6% plus California2026 final credit reduction1.5%, total2.1% on first$7000; DOL/ETA final2026 table updated10Nov2026, BCR waiver approved"
  let ordinary := employerFamily "2200 employer FICA and FUTA" [oasdi, UsGlobal.Social.hi, UsGlobal.Social.futa]
    "26 U.S.C. § 3111 (a) 6.2 % to $184,500, (b) 1.45 %; §§ 3301, 3306 (b) (1): ordinary FUTA 0.6 % on first $7,000 after full ordinary state credit"
  { ca with run := fun args g prev =>
      if UsGlobal.Social.californiaFutaWages g then ca.run args g prev else ordinary.run args g prev }

def families : List Family := [sscF]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  UsGlobal.Social.unsupported args g

#guard Compare26.Us.wageBase == 184500
-- 2026: 6.2 % × 184,500 = 11,439; 2025: 6.2 % × 176,100 = 10,918.20
#guard oasdi.amount 300000 == 11439
#guard UsGlobal.Social.oasdi.amount 300000 == 10918
-- below both bases nothing changes
#guard oasdi.amount 73520 == UsGlobal.Social.oasdi.amount 73520
#guard oasdi.amount 180000 == 11160
#guard UsGlobal.Social.oasdi.amount 180000 == 10918

end UsGlobal.Y2026.Social
