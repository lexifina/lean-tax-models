import LyGlobal.Pit

/-! # Libya 2026: income tax from work; Law 44/1970 charge uncomputed

The official 2016 Tax Authority compilation prints Law 7/2010 arts. 36 and 58 and Law 44/1970 arts. 1–2.
Official Parliament Gazette Law 1/2025 amends art. 25 only. The primary instrument and transition for a
reported 2025 Law 44 cancellation, plus its 2026 status, remain unread; the former 2025 six-month
apportionment is not carried into this key. Current Fund and solidarity contribution limits are separately
documented in LyGlobal/Social.lean. -/

namespace LyGlobal.Y2026.Pit
open TaxKernel LyTax

/-! Source wording for the contribution note below: the official Fund table at
https://ssf.gov.ly/?page_id=654 (read 26.11.2026, image SHA-256
e17f6b2b7ef8709177c8401c5fac3b0b1439974cc6debf85a93f977b95b8f08b)
prints "من 1991/06/01 م الى الآن" and "المضمون 3.750%". The official
Decision 182/1991 art. 1(b) says "المشترك ويتحمل (25%) من قيمة الإشتراك
الضماني". Decision 270/2014 art. 29 instead prints the historical
"بنسبة (22%) اثنان وعشرون بالمائة" for the pension component. The
Tax Authority 2016 compilation prints Law 20/1428 as replaced by Law
10/1430: "اشتراك بنسبة 1% يستقطع من إجمالى دخول العاملين كافة".
The conflict and the solidarity charge's 2026 force are unresolved. -/

def out26 (c : HouseholdLine) : Out :=
  let kids := c.childrenUnder 18
  let (workT, profT) := LyGlobal.coupleWorkProfTax c kids
  let intTax := LyGlobal.bankDepositInterestTax c
  let ss := sumInts (c.adults.map fun a => ssEmployee a.wages + solidarity a.wages)
  Out.make c "LY" "LYD" (workT + profT + intTax) (employeeSocial := ss)
    (detail := [Out.d "workIncomeTax" workT, Out.d "professionalIncomeTax" profT, Out.d "interestTax" intTax])
    (unsupported := ["selfEmployment is taxed as income of an independent profession (Law 7/2010 arts. 53-54, 15 %); trade and craft income (art. 35 أ) and partners (art. 35 ب) are not told apart; dividends: Law 7/2010 art. 34 (Tax Authority 2016 compilation, p. 20): the personal tax does not apply to income subject to the company tax nor to what is distributed of it to the shareholders (لا تسري على ما يوزع من هذه الدخول على المساهمين في الشركة): no tax on dividends of companies; rents not modelled",
      "2026: official Parliament Gazette Law 1/2025 art. 1 amended Law 7/2010 art. 25 only (23.1.2025; published 28.4.2025); no later tax-titled act was found in the public 2025-26 Gazette issue index through 25.11.2026 (grade B, not a full consolidated statute); arts. 36, 58 as in the Tax Authority's 2016 encyclopaedia",
      "Law 44/1970 arts. 1–2 wage/pension charge not computed: primary cancellation instrument, transition and 2026 status unread",
      "2026: Fund table (ssf.gov.ly/?page_id=654, read 26.11.2026) prints المضمون 3.750% from 1.6.1991 until now; Decision 182/1991 art. 1(b) allocates 25% of the total to the insured; Decision 270/2014 art. 29 prints a historical 22% pension component whose 2026 implementation is unresolved; the 1% Social Solidarity Fund charge is carried from Law 20/1428, with 2026 status unread",
      "pension input: ordinary income tax not charged; Law 7/2010 art. 33(12) exempts basic and retirement pensions (Tax Authority official 2016 compilation, PDF p. 19); 2026 carried forward at grade B; other pension kinds not classified"] ++
      (if !c.married && decide (kids > 0) && !(c.bool? "lyWidowedOrDivorcedSoleParent").getD false then
         ["Law 7/2010 art. 36: widow/divorce and sole support not stated; single-person exemption plus minor-child amounts applied (2026 version B: official Gazette Law 1/2025 amended art. 25 only; later tax-titled issues not found in the scanned Parliament index)"] else []) ++ LyGlobal.bankDepositInterestNotes c)

def k26 : Country :=
  { LyTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "Law 7/2010 arts. 36, 58 as in Tax Authority official 2016 compilation; Parliament Gazette Law 1/2025 art. 1 amends art. 25 only (issued 23.1.2025, published 28.4.2025; public 2025-26 Gazette issue index through 25.11.2026 has no later tax-titled act, grade B); Law 44/1970 charge uncomputed: primary cancellation instrument and 2026 status unread; Fund live table read 26.11.2026, Decision 270/2014 conflict unresolved; solidarity 2026 status unread; Y2026/Pit.lean"

/- Guards: ordinary income tax and employee social contribution retain their dated computation. -/
def hJ : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 24000, pension := 1200 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hJ).incomeTax == (LyGlobal.country25.computeWith [] hJ).incomeTax
#guard (k26.computeWith [] hJ).incomeTax == (LyTax.country.computeWith [] hJ).incomeTax
#guard (k26.computeWith [] hJ).employeeSocial == (LyTax.country.computeWith [] hJ).employeeSocial
#guard (k26.computeWith [] hJ).surtaxes == [] ∧ (LyGlobal.country25.computeWith [] hJ).surtaxes == []
-- a couple with two children and unclassified interest: dated income tax equal in both years
def hC : HouseholdLine :=
  { id := "b"
    adults := [{ age := 40, wages := 60000 }, { age := 38, wages := 12000 }]
    married := true
    children := [{ age := 5 }, { age := 8 }]
    interest := 2000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hC).incomeTax == (LyGlobal.country25.computeWith [] hC).incomeTax
#guard (k26.computeWith [] hC).surtaxes == [] ∧ (LyGlobal.country25.computeWith [] hC).surtaxes == []
#guard k26.year == "2026"
-- Law 7/2010 art. 36: minor-child exemption is symmetric under swapping the two adults in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] LyGlobal.hSwapA).incomeTax == 45 ∧
       (k26.computeWith [] LyGlobal.hSwapB).incomeTax == 45
#guard (k26.computeWith [] LyGlobal.hOrdA).incomeTax == 5332 ∧
       (k26.computeWith [] LyGlobal.hOrdB).incomeTax == 5332

end LyGlobal.Y2026.Pit
