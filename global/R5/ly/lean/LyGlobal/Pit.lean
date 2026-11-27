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
def exemption25 (c : Canon) (kids : Nat) : Int :=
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
def bankDepositInterest (c : Canon) : Bool :=
  (c.bool? "lyBankDepositInterest").getD false

def nonSavingsBankDepositInterest (c : Canon) : Bool :=
  (c.bool? "lyNonSavingsBankDepositInterest").getD false

def bankDepositInterestTax (c : Canon) : Int :=
  if nonSavingsBankDepositInterest c then pos c.interest * 5 / 100 else 0

def bankDepositInterestNotes (c : Canon) : List String :=
  if c.interest ≤ 0 then []
  else if nonSavingsBankDepositInterest c then
    ["non-savings bank-deposit interest: Law 7/2010 arts. 61–62, 5 % in official 2016 text; 2025/2026 figure-year publication unread"]
  else if bankDepositInterest c then
    ["bank-deposit interest: savings-account class not stated; Law 7/2010 art. 33(2) lists savings-account income as exempt in the official 2016 text; arts. 61–62 charge not computed; 2025/2026 status unread"]
  else
    ["interest: bank-deposit source not stated; Law 7/2010 art. 61 bank-deposit charge not computed; other interest classification unread"]

def out25 (c : Canon) : Out :=
  let kids := c.childrenUnder 18
  let a1 := c.adult1
  let t1 := workTax a1.wages (exemption25 c kids)
  let t2 := match c.adult2? with | some a => workTax a.wages (exemption c.married 0) | none => 0
  let intTax := bankDepositInterestTax c
  let ss := sumInts (c.adults.map fun a => ssEmployee a.wages + solidarity a.wages)
  Out.make c "LY" "LYD" (t1 + t2 + intTax) (employeeSocial := ss)
    (detail := [Out.d "workIncomeTax" (t1 + t2), Out.d "interestTax" intTax])
    (unsupported := ["trade, craft and professional income (art. 35 أ-ج) not modelled; rents and dividends not modelled",
      "post-2016 amendments not verified (source: the Tax Authority's 2016 encyclopaedia)",
      "Law 44/1970 arts. 1–2 wage/pension charge not computed: primary text for reported 2025 cancellation, effective pay date and transition unread",
      "pension input: ordinary income tax not charged; Law 7/2010 art. 33(12) exempts basic and retirement pensions (Tax Authority official 2016 compilation, PDF p. 19); 2025 status carried forward from 2016, year-specific provision unread; other pension kinds not classified; the separate Law 44/1970 charge is uncomputed pending primary current-year status"] ++
      (if !c.married && decide (kids > 0) && !(c.bool? "lyWidowedOrDivorcedSoleParent").getD false then
         ["Law 7/2010 art. 36: widow/divorce and sole support not stated; single-person exemption plus minor-child amounts applied"] else []) ++ bankDepositInterestNotes c)

/-- The dated 2025 PIT line with Law 44/1970 current-year amount uncomputed. -/
def country25 : Country := { LyTax.country with compute := out25, computeWith := fun _ c => out25 c }

def hJ : Canon := { id := "a", adults := [{ age := 40, wages := 24000, pension := 1200 }] }
#guard (country25.computeWith [] hJ).incomeTax == (LyTax.country.computeWith [] hJ).incomeTax
#guard (country25.computeWith [] hJ).employeeSocial == (LyTax.country.computeWith [] hJ).employeeSocial
#guard (country25.computeWith [] hJ).surtaxes == []
end LyGlobal
