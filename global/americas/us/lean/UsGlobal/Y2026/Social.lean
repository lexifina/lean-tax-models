import UsGlobal.Social
import UsGlobal.Y2026.PitLine
import TaxKernel.WellFormed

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
/-- 26 U.S.C. § 6102 (b): on a return "any fractional part of a dollar" is disregarded "unless it amounts to one-half
dollar or more, in which case the amount ... shall be increased by $1": each employer part is rounded half up to
whole dollars (it was rounded down; 4 Dec 2026, open-source comparison: 26 U.S.C. § 3111 charges the percentage of
the wages, so truncation understated it). -/
def oasdi : Contribution :=
  { Contribution.flatCapped "OASDI (employer)" 620 Compare26.Us.wageBase with round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem oasdi_valid : TaxKernel.Contribution.wf oasdi = true := by decide
def hi : Contribution := { UsGlobal.Social.hi with round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem hi_valid : TaxKernel.Contribution.wf hi = true := by decide
def futa : Contribution := { UsGlobal.Social.futa with round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem futa_valid : TaxKernel.Contribution.wf futa = true := by decide

/-- DOL/ETA final2026 FUTA credit table, updated10Nov2026:
California credit reduction1.5%, BCR waiver approved; ordinary0.6% plus1.5%=2.1%.
https://oui.doleta.gov/unemploy/docs/final_credit_states_2026.xlsx
Read26Nov2026. California employer with ordinary state credit, first$7000 per employee. -/
def futaCalifornia2026 : Contribution :=
  { Contribution.flatCapped "FUTA (California 2026 credit reduction included)" 210 7000 with round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem futaCalifornia2026_valid : TaxKernel.Contribution.wf futaCalifornia2026 = true := by decide

def sscF : Family :=
  let ca := employerFamily "2200 employer FICA and FUTA" [oasdi, hi, futaCalifornia2026]
    "26 U.S.C. § 3111 (a) 6.2 % to $184,500 (SSA, FR 2025-19763; IRS Topic 751), (b) 1.45 %; §§3301,3306(b)(1),3302(c)(2): ordinary0.6% plus California2026 final credit reduction1.5%, total2.1% on first$7000; DOL/ETA final2026 table updated10Nov2026, BCR waiver approved"
  let ordinary := employerFamily "2200 employer FICA and FUTA" [oasdi, hi, futa]
    "26 U.S.C. § 3111 (a) 6.2 % to $184,500, (b) 1.45 %; §§ 3301, 3306 (b) (1): ordinary FUTA 0.6 % on first $7,000 after full ordinary state credit"
  { ca with run := fun args g prev =>
      if UsGlobal.Social.californiaFutaWages g then ca.run args g prev else ordinary.run args g prev }

def families : List Family := [sscF]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  UsGlobal.Social.unsupported args g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard Compare26.Us.wageBase == 184500
-- 2026: 6.2 % × 184,500 = 11,439; 2025: 6.2 % × 176,100 = 10,918.20
#guard oasdi.amount 300000 == 11439
#guard UsGlobal.Social.oasdi.amount 300000 == 10918
-- below both bases nothing changes
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard oasdi.amount 73520 == UsGlobal.Social.oasdi.amount 73520
#guard oasdi.amount 180000 == 11160
#guard UsGlobal.Social.oasdi.amount 180000 == 10918
-- half up: 6.2 % of 50,010 = 3,100.62 -> 3,101 (down gave 3,100); 1.45 % of 50,010 = 725.145 -> 725
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard oasdi.amount 50010 == 3101 && hi.amount 50010 == 725

end UsGlobal.Y2026.Social

-- B4 contribution ceiling statute tests: begin (expected values: the ceiling and rate printed in the saved official text, arithmetic only; not the model's output)
-- provenance: statute (law/usc26_3111_olrc_20261211.txt, 26 USC 3111 (a): "equal to 6.2 percent of the wages"; law/fr_2025-19763_ssa_cola2026_20261211.txt: "The OASDI contribution and benefit base is $184,500 for remuneration paid in 2026", quoted): ceiling 184,500, rate 6.2 %: ticks (rate bp x earnings) at 184,499 / 184,500 / 184,501 = 114,389,380 / 114,390,000 / 114,390,000; earnings above 184,500 add nothing, 184,499 counts less
#guard UsGlobal.Y2026.Social.oasdi.ticks 184499 == 114389380
#guard UsGlobal.Y2026.Social.oasdi.ticks 184500 == 114390000
#guard UsGlobal.Y2026.Social.oasdi.ticks 184501 == 114390000
#guard UsGlobal.Y2026.Social.oasdi.ticks 184501 == UsGlobal.Y2026.Social.oasdi.ticks 184500 && UsGlobal.Y2026.Social.oasdi.ticks 369000 == UsGlobal.Y2026.Social.oasdi.ticks 184500
#guard decide (UsGlobal.Y2026.Social.oasdi.ticks 184499 < UsGlobal.Y2026.Social.oasdi.ticks 184500)
-- provenance: statute (law/usc26_3306_olrc_20261211.txt, 26 USC 3306 (b) (1): "$7,000"; law/dol_futa_final_credit_states_2026_20261211.txt: "a FUTA tax rate of 0.6% (on the first $7,000 of wages paid)", quoted): ceiling 7,000, rate 0.6 %: ticks (rate bp x earnings) at 6,999 / 7,000 / 7,001 = 419,940 / 420,000 / 420,000; earnings above 7,000 add nothing, 6,999 counts less
#guard UsGlobal.Y2026.Social.futa.ticks 6999 == 419940
#guard UsGlobal.Y2026.Social.futa.ticks 7000 == 420000
#guard UsGlobal.Y2026.Social.futa.ticks 7001 == 420000
#guard UsGlobal.Y2026.Social.futa.ticks 7001 == UsGlobal.Y2026.Social.futa.ticks 7000 && UsGlobal.Y2026.Social.futa.ticks 14000 == UsGlobal.Y2026.Social.futa.ticks 7000
#guard decide (UsGlobal.Y2026.Social.futa.ticks 6999 < UsGlobal.Y2026.Social.futa.ticks 7000)
-- B4 contribution ceiling statute tests: end
