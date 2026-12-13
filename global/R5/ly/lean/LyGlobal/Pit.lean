import LyTax.Basic
import TaxKernel.Global

/-! Libya 2025 income-tax line. Law 44/1970 arts. 1–2 historically charge wages and pensions separately,
but the primary instrument for the reported 2025 cancellation, its effective pay date and any transition
have not been read. The former six-month apportionment came only from secondary reporting and is not computed.
Official original: Tax Authority Law 44/1970 PDF linked at https://tax.gov.ly/Law1.aspx; 2025 status unread. -/
namespace LyGlobal
open TaxKernel LyTax

/-! Law 7/2010 art. 36, Tax Authority official 2016 compilation,
https://tax.gov.ly/assets/m2016.pdf, PDF p. 20, SHA-256
2bbd8962f6d55ac6a2f7306b36e8e99dc80b4a7e25a210c50c7cd0f35d4338e0:
"(1800) ... إذا كان أعزب"; "(2400) ... إذا كان متزوجاً"; "(300) ... عن كل طفل ... من أطفاله القصر".
The exception is "وتعامل المرأة الأرملة أو المطلقة معاملة الرجل الذي يعول إذا كانت هي العائل الفعلي
الوحيد لأطفالها". Input lyWidowedOrDivorcedSoleParent=true states the widow/divorce and sole-support
conditions together; absent/false leaves the ordinary single-person amount. Minor children are counted;
part-year apportionment and other non-wage income remain outside this wage calculation. The 2025 source
version is corroborated by official Parliament Gazette Law 1/2025, art. 1 (only art. 25 amended),
https://parliament.ly/wp-content/uploads/2025/04/العدد-الأول-السنة-الثالثة-من-الجريدة-الرسمية.pdf,
SHA-256 70814b3b6c5a824e18c219cd144d26cb94807faadba438289c96e908d2d9f0c1. -/
def exemption25 (c : HouseholdLine) (kids : Nat) : Int :=
  (if c.married || ((c.bool? "lyWidowedOrDivorcedSoleParent").getD false && decide (kids > 0))
   then 2400 else 1800) + 300 * kids

/-! Law 7/2010 art. 33(2), Tax Authority official 2016 compilation,
https://tax.gov.ly/assets/m2016.pdf, PDF p. 19, SHA-256
2bbd8962f6d55ac6a2f7306b36e8e99dc80b4a7e25a210c50c7cd0f35d4338e0:
"الدخل الناتج عن الإيداع في حسابات التوفير لدى المصارف" is listed as exempt.
Arts. 61–62, PDF p. 27: "تخضع للضريبة الفوائد الناتجة عن الودائع لدى المصارف
أيا كانت مدة هذه الودائع"; "سعر الضريبة (5%) خمسة في المائة من الدخل الخاضع لها".
lyBankDepositInterest=true states that all interest comes from bank deposits but
leaves account class unknown. lyNonSavingsBankDepositInterest=true states that
all interest comes from bank deposits outside savings accounts. Mixed or unspecified
interest remains unclassified. The 2016 rate and provision interaction were not
separately read for 2025 or 2026. -/
def bankDepositInterest (c : HouseholdLine) : Bool :=
  (c.bool? "lyBankDepositInterest").getD false

def nonSavingsBankDepositInterest (c : HouseholdLine) : Bool :=
  (c.bool? "lyNonSavingsBankDepositInterest").getD false

def bankDepositInterestTax (c : HouseholdLine) : Int :=
  if nonSavingsBankDepositInterest c then pos c.interest * 5 / 100 else 0

def bankDepositInterestNotes (c : HouseholdLine) : List String :=
  if c.interest ≤ 0 then []
  else if nonSavingsBankDepositInterest c then
    ["non-savings bank-deposit interest: Law 7/2010 arts. 61–62, 5 % in official 2016 text; 2025/2026 figure-year publication unread"]
  else if bankDepositInterest c then
    ["bank-deposit interest: savings-account class not stated; Law 7/2010 art. 33(2) lists savings-account income as exempt in the official 2016 text; arts. 61–62 charge not computed; 2025/2026 status unread"]
  else
    ["interest: bank-deposit source not stated; Law 7/2010 art. 61 bank-deposit charge not computed; other interest classification unread"]

/-- Law 7/2010 arts. 35 (ج), 53, 54 (Tax Authority official 2016 compilation, https://tax.gov.ly/assets/m2016.pdf,
PDF pp. 20 and 25): "تفرض الضريبة على دخول المهن الحرة التي يمارسها الممول بصفة مستقلة والتي يكون العنصر الأساسي
فيها العمل"; "يكون سعر الضريبة سنوياً (15%)". Art. 36: the personal exemption is enjoyed once in the tax year and
"إذا تعددت مصادر الدخل يستنزل مبلغ الإعفاء من وعاء الضريبة الأقل سعراً": it is set first against the work income
(5 % / 10 %), and only what the work income leaves unused against the professional income. `selfEmployment` is read
as the net income of an independent profession; trade and craft income (art. 35 أ) is not told apart. -/
def exemptionLeft (w ex : Int) : Int := pos (ex - pos (w - ssEmployee w))
def professionTax (se exLeft : Int) : Int := pos (pos se - exLeft) * 15 / 100

/-- Law 7/2010 art. 36 (Tax Authority official 2016 compilation, https://tax.gov.ly/assets/m2016.pdf,
PDF p. 20, SHA-256 2bbd8962f6d55ac6a2f7306b36e8e99dc80b4a7e25a210c50c7cd0f35d4338e0):
"(2400) ... إذا كان متزوجاً وليس له أطفال يعولهم فضلا عن تمتعه بإعفاء قدره (300) ... عن كل طفل أو طفلة من
أطفاله القصر ... ولا يجوز أن يتمتع الشخص بالإعفاء المشار إليه أكثر من مرة واحدة في السنة الضريبية".
The 300 LYD minor-child exemption belongs to the supporting parent once per tax year, not by adult list
position. Because `HouseholdLine` does not identify spouse sex or a designated claimant, for a two-adult household
the minor-child exemption (`exemption25 c kids`) is allocated to whichever adult yields the lower combined
work + professional income tax (with the other adult receiving `exemption c.married 0`), breaking ties by
lower `workIncomeTax` (art. 36 and Exec. Reg. Decision 592/2010 art. 66, PDF p. 57:
"يستنزل مبلغ الإعفاء من وعاء الضريبة الأقل سعراً"). -/
def coupleWorkProfTax (c : HouseholdLine) (kids : Nat) : Int × Int :=
  let a1 := c.adult1
  let exWithKids := exemption25 c kids
  let exNoKids := exemption c.married 0
  match c.adult2? with
  | none =>
    (workTax a1.wages exWithKids,
     professionTax a1.selfEmployment (exemptionLeft a1.wages exWithKids))
  | some a2 =>
    let wA := workTax a1.wages exWithKids + workTax a2.wages exNoKids
    let pA := professionTax a1.selfEmployment (exemptionLeft a1.wages exWithKids) +
              professionTax a2.selfEmployment (exemptionLeft a2.wages exNoKids)
    let wB := workTax a1.wages exNoKids + workTax a2.wages exWithKids
    let pB := professionTax a1.selfEmployment (exemptionLeft a1.wages exNoKids) +
              professionTax a2.selfEmployment (exemptionLeft a2.wages exWithKids)
    let totA := wA + pA
    let totB := wB + pB
    if totA < totB || (totA == totB && wA ≤ wB) then (wA, pA) else (wB, pB)

def out25 (c : HouseholdLine) : Out :=
  let kids := c.childrenUnder 18
  let (workT, profT) := coupleWorkProfTax c kids
  let intTax := bankDepositInterestTax c
  let ss := sumInts (c.adults.map fun a => ssEmployee a.wages + solidarity a.wages)
  Out.make c "LY" "LYD" (workT + profT + intTax) (employeeSocial := ss)
    (detail := [Out.d "workIncomeTax" workT, Out.d "professionalIncomeTax" profT, Out.d "interestTax" intTax])
    (unsupported := ["selfEmployment is taxed as income of an independent profession (Law 7/2010 arts. 53-54, 15 %); trade and craft income (art. 35 أ) and partners (art. 35 ب) are not told apart; dividends: Law 7/2010 art. 34 (Tax Authority 2016 compilation, p. 20): the personal tax does not apply to income subject to the company tax nor to what is distributed of it to the shareholders (لا تسري على ما يوزع من هذه الدخول على المساهمين في الشركة): no tax on dividends of companies; rents not modelled",
      "post-2016 amendments not verified (source: the Tax Authority's 2016 encyclopaedia)",
      "Law 44/1970 arts. 1–2 wage/pension charge not computed: primary text for reported 2025 cancellation, effective pay date and transition unread",
      "pension input: ordinary income tax not charged; Law 7/2010 art. 33(12) exempts basic and retirement pensions (Tax Authority official 2016 compilation, PDF p. 19); 2025 status carried forward from 2016, year-specific provision unread; other pension kinds not classified; the separate Law 44/1970 charge is uncomputed pending primary current-year status"] ++
      (if !c.married && decide (kids > 0) && !(c.bool? "lyWidowedOrDivorcedSoleParent").getD false then
         ["Law 7/2010 art. 36: widow/divorce and sole support not stated; single-person exemption plus minor-child amounts applied"] else []) ++ bankDepositInterestNotes c)

/-- The dated 2025 PIT line with Law 44/1970 current-year amount uncomputed. -/
def country25 : Country := { LyTax.country with compute := out25, computeWith := fun _ c => out25 c }

def hJ : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 24000, pension := 1200 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (country25.computeWith [] hJ).incomeTax == (LyTax.country.computeWith [] hJ).incomeTax
#guard (country25.computeWith [] hJ).employeeSocial == (LyTax.country.computeWith [] hJ).employeeSocial
#guard (country25.computeWith [] hJ).surtaxes == []
-- arts. 36, 53-54: (28,800 - 1,800) at 15 % = 4,050; with wages the exemption is used on the wages first
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard professionTax 28800 (exemptionLeft 0 1800) = 4050 ∧ professionTax 72000 (exemptionLeft 0 1800) = 10530
#guard professionTax 28800 (exemptionLeft 24000 1800) = 4320 ∧ exemptionLeft 1000 1800 = 837
-- art. 36: minor-child exemption is symmetric under swapping the two adults
def hSwapA : HouseholdLine :=
  { id := "qa", adults := [{ age := 45, selfEmployment := 3000 }, { age := 45 }],
    married := true, children := [{ age := 10 }] }
def hSwapB : HouseholdLine :=
  { id := "qa", adults := [{ age := 45 }, { age := 45, selfEmployment := 3000 }],
    married := true, children := [{ age := 10 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (country25.computeWith [] hSwapA).incomeTax = 45 ∧
       (country25.computeWith [] hSwapB).incomeTax = 45
def hOrdA : HouseholdLine :=
  { id := "ord", adults := [{ age := 40, wages := 60000 }, { age := 38, wages := 12000 }],
    married := true, children := [{ age := 8 }, { age := 5 }] }
def hOrdB : HouseholdLine :=
  { id := "ord", adults := [{ age := 38, wages := 12000 }, { age := 40, wages := 60000 }],
    married := true, children := [{ age := 8 }, { age := 5 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (country25.computeWith [] hOrdA).incomeTax = 5332 ∧
       (country25.computeWith [] hOrdB).incomeTax = 5332
/- O6C pin (13 Dec 2026). arts. 61-62: 5 % on non-savings bank-deposit interest: 123,457 x 5 / 100 = 6,172.85 -> 6,172;
   without the input flag no charge. -/
-- provenance: statute (Law 7/2010 arts. 61-62, Tax Authority 2016 compilation m2016.pdf)
#guard bankDepositInterestTax { id := "i", adults := [{ age := 40 }], interest := 123457, raw := Lean.Json.mkObj [("lyNonSavingsBankDepositInterest", Lean.Json.bool true)] } = 6172
#guard bankDepositInterestTax { id := "i", adults := [{ age := 40 }], interest := 123457 } = 0
end LyGlobal
