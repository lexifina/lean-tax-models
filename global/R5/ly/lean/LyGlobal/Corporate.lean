import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Libya 2025: company income tax (1200); Law 44/1970 status unresolved

Source: "موسوعة التشريعات الضريبية الحديثة" (tax legislation encyclopaedia, part 1, 2016; the 1.x folder's
`world/B06-mena/ly/law/m2016.pdf`), Arabic OCR with the figures checked on the page images (pp. 28-29, 104):
* Income Tax Law No 7 of 2010 (قانون ضرائب الدخل), art. 63: the tax is imposed on the income of national companies
  (arising in Libya and abroad) and of branches of foreign companies; art. 64: also other juristic persons with a
  commercial, industrial, craft or real-estate investment activity; art. 66: annual tax on net income;
  art. 70: "يكون سعر الضريبة سنوياً (20%)". Art. 104 repeals Law 11/1372 (2004), Law 2/1986 (real-estate tax) and
  Law 28/1369 (livestock tax).
* Law No 44 of 1970 imposing the Jihad tax (ضريبة الجهاد), art. 1 (additional tax on profits and income), art. 2
  ثانياً: on all profits and other incomes defined in the tax law except agriculture: 2 % of profit exempt from tax,
  "4% من الربح أو الدخل الخاضع للضريبة فيما زاد على حد الإعفاء". A company has no exemption limit: 4 % of the
  taxable profit. The 2016 compilation prints Law 44; the reported 2025 cancellation and annual-profit transition lack a read primary instrument.
Taxable profit = profit + add-backs − exempt income − eligible losses brought forward. Art. 42
allows loss carry-forward only through the fifth following tax year; art. 71 applies it to companies.
The input flag lyLossesWithinFiveYears=true asserts that every lossesForward amount meets this age condition.
Without the flag, a positive lossesForward amount makes the company-income-tax amount uncomputed.
The five-year figure was read in the official 2016 text; 2025/2026 status is unread.
**Grade A** for the text read (2016 encyclopaedia); currency 2025: grade B, below.
**2025 (pass 3r re-cite, grade B).** The Tax Authority's page of tax laws as served in January 2025 (tax.gov.ly/Law1.aspx,
an archived copy 17/01/2025; `law/ly_tax_laws_list_2025.html`) lists "قانون رقم 7 لسنة 2010 لضريبة الدخل", "قانون رقم (8) لسنة
2010", "قانون ضريبة الجهاد رقم (44) لسنة 1970" with no amending law, while it does list amending acts of other laws
(e.g. "قانون رقم (28) لسنة 1423 بتعديل احكام القانون رقم (2) لسنة 1986"); its regulations page (Law2.aspx, an archived copy
16/01/2025) lists the executive regulation of Law 7/2010; the 2016 encyclopaedia is still served (assets/m2016.pdf,
an archived copy 02/04/2025). The list supports the historical text but does not settle Law 44's 2025 status or a current-year amount.
-/

namespace LyGlobal
open TaxKernel TaxKernel.Global R5Common

def it : CorpRegime := { name := "ضريبة الدخل على الشركات", sched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem it_valid : TaxKernel.Global.CorpRegime.wf it = true := by decide

/-! Law 7/2010 art. 42, official Tax Authority 2016 compilation,
https://tax.gov.ly/assets/m2016.pdf, PDF p. 22, SHA-256
2bbd8962f6d55ac6a2f7306b36e8e99dc80b4a7e25a210c50c7cd0f35d4338e0:
"فإذا لم يكف الربح لتغطية الخسارة بأكملها نقل الباقي إلى أرباح السنة أو السنوات
التالية حتى السنة الخامسة". Art. 71 applies arts. 39–45 to companies. The
lyLossesWithinFiveYears flag asserts the entire carried-loss amount meets
that historical age condition; 2025/2026 status was not separately read. -/
def corporateLossAgeUnstated (g : CanonGlobal) : Bool :=
  decide (g.company.lossesForward > 0) &&
    !(g.company.flags.contains "lyLossesWithinFiveYears")

def corporate : Family :=
  { name := "1200 ضريبة الدخل على الشركات وضريبة الجهاد", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company || corporateLossAgeUnstated g then [] else
      [it.citCharge g.company "Income Tax Law 7/2010 art. 63, 66, 70 (20 %)"] }

def corporateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["income tax: exempt income and branch expense limits (art. 66: head-office charges ≤ 5 % of administrative expenses) taken as given",
   "Law 44/1970 arts. 1–2 company-profit charge not computed: primary text for reported 2025 cancellation and annual-profit transition unread; 2025 rate/status unclassified"]
  ++ (if corporateLossAgeUnstated g then
        ["lossesForward: loss-year eligibility not stated; Law 7/2010 arts. 42, 71 historical five-year limit; company income tax not computed; 2025 status unread"]
      else if g.company.lossesForward > 0 then
        ["lossesForward: input asserts all losses within five prior tax years (Law 7/2010 arts. 42, 71 in official 2016 text); 2025 status unread"]
      else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (it.citTax { profit := 1000000 }) == 200000

end LyGlobal
