import TaxKernel.Global
import R5Common

/-!
# Kuwait 2025: income tax on bodies corporate (1200) (re-cited to Decree-Law 157/2024)

Kuwait Income Tax Decree No 3 of 1955, art. 1, 3 and 7 as replaced by **Law No 2 of 2008** (Kuwait Al-Youm No 856 of
3/2/2008; MoF scan `mof.gov.kw/Desicions/Decree/PDF/Q2-2008.pdf`, copy of 2011-10-16,
read on the page image): art. 1 "تفرض ضريبة دخل سنوية على دخل كل هيئة مؤسسة تزاول العمل أو التجارة في دولة الكويت
أينما كان تأسيسها ... ويحدد مقدار الضريبة وفقاً لهذا القانون بنسبة 15% من الدخل الصافي الخاضع للضريبة", with profits
from trading on the Kuwait stock exchange exempt; art. 3: net income after all expenses incurred to earn it; art. 7:
a loss is carried to the following years, at most three. Executive Regulations (`la2-2008.pdf`, archive) define the
body corporate. Executive Regulations art. 2, held MoF
(PDF created 23 July 2008, SHA256 218254a7ab7405afb26d0b26c336ecb3cce7b5fcfa363b88c21b7a0180da2229), states:
"أن تخضع للضريبة الهيئة المؤسسة التي تزاول نشاطا في دولة الكويت وتحقق دخلا خلال الفترة الخاضعة للضريبة"
and "أيا كان شكلها القانوني أو صفة الشركاء فيها أو محل تأسيسها أو طبيعة نشاطها".
The ordinary company rule therefore does not require an affirmative `foreign` flag.
Source law: https://www.mof.gov.kw/Desicions/Decree/PDF/Q2-2008.pdf, Law 2/2008 art. 1;
regulations source named in the existing model comment: MoF `la2-2008.pdf`.
Administrative nationality exemptions were not established by this scope article.
The 2008 scope is carried for 2025 and 2026; later scope amendments remain unread.

**2025.** **Decree-Law 157/2024** issuing the law on the tax on multinational groups (MoF copy
`mof.gov.kw/MOFServices/PDF/TaxMultinationalLegislation.pdf`, scan of 30/12/2024, copy of 30/01/2025; Arabic OCR,
`kw_dl157_2024.ocr.txt`) cites in its preamble "المرسوم رقم (3) لسنة 1955 بشأن ضريبة الدخل
الكويتية والقوانين المعدلة له" as in force and, art. 1 (أولى): from tax periods beginning on or after 1/1/2025 the
groups subject to the new law are no longer subject to Decree 3/1955, Law 23/1961, Law 19/2000 art. 12(1) and 14(2)
(NLST) and Law 46/2006 (zakat); art. 5 (خامسة): in force from 1/1/2025. A group is subject when its consolidated
revenue reached EUR 750 million in at least two of the four preceding tax periods (law art. 1, "حد الإيرادات").
So in 2025 the 15 % applies to a foreign body corporate outside such a group; for a member (flag `mneGroup750`) the
heading is the domestic minimum top-up tax, not computed (listed). The MoF form for non-Kuwaiti taxpayers served in
2025 (`TaxFormNotKuwaiti.aspx`, copy of 06/02/2025) still applies "القانون 2 لسنة 2008 المعدل لمرسوم ضريبة الدخل رقم 3
لسنة 1955". for the rate and base. Not computed: the DL 157/2024 tax, NLST, KFAS (zakat, Law 46/2006: `Zakat.lean`, gap-closing pass);
the three-year limit on losses (aggregate `lossesForward` offset).
-/

namespace KwGlobal
open TaxKernel TaxKernel.Global R5Common

def it : CorpRegime := { name := "ضريبة الدخل", sched := Schedule.flat 1500 }

/-- a constituent of a multinational group with consolidated revenue of EUR 750 million (DL 157/2024) -/
def mneGroup (g : CanonGlobal) : Bool := g.company.flags.contains "mneGroup750"

def corporate : Family :=
  { name := "1200 ضريبة الدخل على الهيئات المؤسسة", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company || mneGroup g then [] else -- Law 2/2008 art. 1; Executive Regulations art. 2: any corporate form/partners/place
      [it.citCharge g.company "Income Tax Decree 3/1955 art. 1, 3, 7 as replaced by Law 2/2008 (15 %); DL 157/2024 art. 1 (groups below EUR 750 m stay under it in 2025)"] }

def corporateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if mneGroup g then
    ["1200: member of a multinational group with revenue of EUR 750 m: from 1/1/2025 the tax of Decree-Law 157/2024 (15 % top-up) replaces Decree 3/1955, NLST and zakat (DL 157/2024 art. 1): not computed"]
  else
    ["corporate scope follows Law 2/2008 art. 1 and Executive Regulations art. 2; later scope amendments and administrative nationality exemptions unread for 2025 and 2026"])
  ++ (if g.company.lossesForward ≠ 0 && !mneGroup g then ["losses: offset in full; art. 7 limits the carry-forward to three years"] else [])

#guard (it.citTax { profit := 1000000 }) == 150000

end KwGlobal
