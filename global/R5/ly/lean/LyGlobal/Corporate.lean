import TaxKernel.Global
import R5Common

/-!
# Libya 2025: income tax on companies and the Jihad tax (1200)

Source: "موسوعة التشريعات الضريبية الحديثة" (tax legislation encyclopaedia, part 1, 2016; the 1.x folder's
), Arabic OCR with the figures checked on the page images (pp. 28-29, 104):
* Income Tax Law No 7 of 2010 (قانون ضرائب الدخل), art. 63: the tax is imposed on the income of national companies
  (arising in Libya and abroad) and of branches of foreign companies; art. 64: also other juristic persons with a
  commercial, industrial, craft or real-estate investment activity; art. 66: annual tax on net income;
  art. 70: "يكون سعر الضريبة سنوياً (20%)". Art. 104 repeals Law 11/1372 (2004), Law 2/1986 (real-estate tax) and
  Law 28/1369 (livestock tax).
* Law No 44 of 1970 imposing the Jihad tax (ضريبة الجهاد), art. 1 (additional tax on profits and income), art. 2
  ثانياً: on all profits and other incomes defined in the tax law except agriculture: 2 % of profit exempt from tax,
  "4% من الربح أو الدخل الخاضع للضريبة فيما زاد على حد الإعفاء". A company has no exemption limit: 4 % of the
  taxable profit. The encyclopaedia (2016) prints the law as in force; no later repeal was found.
Taxable profit = profit + add-backs − exempt income − losses brought forward (losses offset in full: the
carry-forward rule of the individual business-income chapter is applied to companies by art. 71 and not limited here).
for the text read (2016 encyclopaedia); currency 2025:, below.
**2025 (re-cite).** The Tax Authority's page of tax laws as served in January 2025 (tax.gov.ly/Law1.aspx,
copy of 17/01/2025) lists "قانون رقم 7 لسنة 2010 لضريبة الدخل", "قانون رقم (8) لسنة
2010", "قانون ضريبة الجهاد رقم (44) لسنة 1970" with no amending law, while it does list amending acts of other laws
(e.g. "قانون رقم (28) لسنة 1423 بتعديل احكام القانون رقم (2) لسنة 1986"); its regulations page (Law2.aspx, archive
16/01/2025) lists the executive regulation of Law 7/2010; the 2016 encyclopaedia is still served (assets/m2016.pdf,
copy of 02/04/2025). Taken as the text in force in 2025; (an official list, not a 2025 consolidation).
-/

namespace LyGlobal
open TaxKernel TaxKernel.Global R5Common

def it : CorpRegime := { name := "ضريبة الدخل على الشركات", sched := Schedule.flat 2000 }
def jihad : CorpRegime := { name := "ضريبة الجهاد", sched := Schedule.flat 400 }

/-- 2025 fix (2026-11-23; "ly pit, 1"): the Jihad tax was ruled unconstitutional
(Supreme Court, challenge 5/64 J., 3.2.2025) and cancelled from 14.7.2025 by Minister of Finance directive 380/33,
prospectively for salaries and company profits (EY alert 5.8.2025; secondary). On a 2025 profit it is charged
on the part of the year to 13.7.2025: 4 % of the taxable profit times 194/365 (time-apportioned; the treatment of a
year that straddles the date was not read). -/
def jihadDays25 : Int := 194

def jihad25Charge (co : Company) (statute : String) : Charge :=
  charge .cit jihad.name (jihad.beforeLosses co) (fun _ => jihad.taxableProfit co)
    (fun _ => divR .down (jihad.citTax co * jihadDays25) 365) (statute := statute)

def corporate : Family :=
  { name := "1200 ضريبة الدخل على الشركات وضريبة الجهاد", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [it.citCharge g.company "Income Tax Law 7/2010 art. 63, 66, 70 (20 %)",
       jihad25Charge g.company "Law 44/1970 art. 1, 2 ثانياً (Jihad tax 4 % of taxable profit) on 194/365 of the 2025 profit (to 13.7.2025): cancelled from 14.7.2025 by MoF directive 380/33 after Supreme Court ruling 5/64 J. of 3.2.2025 (EY alert 5.8.2025)"] }

def corporateUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["income tax: exempt income and branch expense limits (art. 66: head-office charges ≤ 5 % of administrative expenses) taken as given",
   "Jihad tax on wages and pensions (Law 44/1970 art. 2 أولاً: 1/2/3 %) not computed here (the PIT line charges it on January-June 2025 pay)",
   "Jihad tax on company profits: 4 % of the taxable profit time-apportioned to 13.7.2025 (194/365 days; cancelled from 14.7.2025 by MoF directive 380/33; the treatment of a 2025 profit straddling the date not read)"]
  ++ (if g.company.lossesForward ≠ 0 then ["losses: offset in full (no time limit applied)"] else [])

#guard (it.citTax { profit := 1000000 }) == 200000
#guard (jihad.citTax { profit := 1000000 }) == 40000
-- 2025 fix: 40 000 x 194 / 365 = 21 260.27 -> 21 260; taxable profit and base as before
#guard (jihad25Charge { profit := 1000000 } "").due == 21260
#guard (jihad25Charge { profit := 1000000 } "").relieved == 1000000



end LyGlobal
