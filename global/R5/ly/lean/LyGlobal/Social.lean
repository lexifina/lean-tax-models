import TaxKernel.Global
import R5Common

/-!
# Libya 2025: employer social security contribution (2200)

Tax Authority encyclopaedia "موسوعة التشريعات الضريبية الحديثة" (2016, `law/m2016.pdf` -> the 1.x copy; scanned):
* Law 1/1991 art. 3 and Fund decision 182/1991 art. 1 (PDF pp. 203-206): the contribution is shared 25 % insured,
  70 % employer, 5 % treasury for national employers; 25 % / 75 % for non-national employers;
* table "جدول توزيع عبء الاشتراكات الضمانية" (book p. 208, PDF p. 207, read as an image): total 15 % of the actual
  salary; "70% من الاشتراك وهو ما نسبته 10.50% من المرتب" for an employee of a national employer, 11.25 % for a
  non-national employer; in force from June 1991.
The older table and decision do not state a base ceiling. Cabinet Decision 20/2016 art. 1, linked from
https://ssf.gov.ly/?page_id=8110 (official Fund PDF, SHA-256
420d1e8a2513dac705f969824400269a6ae2c56c8dc4dfef211192596bcea6c5), adds to Regulation 1079/1991
art. 40: "الوعاء الإجمالي للاشتراك لأي مضمون مشترك المرتب الأساسي لرئيس الدولة الليبية" and
"ويجوز زيادة هذه القيمة كلما دعت الحاجة لذلك بقرار يصدر عن مجلس الوزراء". The official copy is dated
21 January 2016. It does not publish the head-of-state salary amount or any later Cabinet increase in 2025/2026;
the numerical ceiling and its current-year status are unread and are not computed on either dated key.

f35 (2026-11-26), current version read: the Social Security Fund (صندوق الضمان الاجتماعي) publishes its contribution
table on https://ssf.gov.ly/?page_id=654 ("دفع وتحصيل الإشتراكات الضمانية"; the table is the image
wp-content/uploads/2012/09/123.jpg, held `audit/CORRECTIONS2/law/ly_ssf_contribution_table_page654.jpg`). Its last
period for the contribution shares is "من 1991/06/01 الى الآن" (from 1 June 1991 until now): الامانات والشركات الوطنية
(national bodies and companies) total 15 %, of which المضمون 25 % = 3.750 %, جهة العمل 70 % = 10.500 %, الخزانة 5 % =
0.750 %; الشركات الاجنبية (foreign companies) المضمون 3.750 %, جهة العمل 11.250 %. The same figures as the 2016
compilation; no later change of the shares is shown (the table's later rows, to "2015/08/01 until now", concern the
reduced shares after the insured reaches the maximum pension). The contribution image carries no date of its own: grade B. Owner review (26.11.2026) also read the Fund's
live regulations page https://ssf.gov.ly/?page_id=1796 and its linked registration/contributions/inspection regulation
(2012 PDF, SHA-256 6aaf14496c47152fb893847762d151ebd4cf6d624d34ebdd9b6ece2a802c7e0e). Art. 31 bases
self-employed contributions on Fund-approved presumed monthly income, not actual annual business profit; arts. 32-33
govern review and duration, arts. 40-41 the monthly base, and art. 47 assigns 95 % of the contribution to the member.
The 2012 income bands precede Cabinet Decision 270/2014 art. 31; neither list is a read 2025/2026 figure.
No self-employed amount is computed.


Owner source review (27.11.2026): official Fund post https://ssf.gov.ly/?p=3248 embeds the three scanned
pages of Cabinet Decision 270/2014 (23 April 2014), held in the owner job sources folder. Art. 1 replaces
Regulation 1079/1991 arts. 29 and 31; art. 4 says "يعمل بهذا القرار من تاريخ 2014/5/01 ميلادي".
Art. 29 calls the pension component "اشتراك المعاش" and sets "بنسبة (22%) اثنان وعشرون بالمائة" for all
subscriber categories. Art. 31 gives the self-employed presumed monthly list "700، 800، 900، 1000، 1100،
1200، 1300، 1400، 1500، 1600 دينار شهرياً", subject to Fund-branch approval and profession limits.
The Fund's current contribution table at https://ssf.gov.ly/?page_id=654 still prints 15 % total and
10.5 % national-employer share "من 1991/06/01 الى الآن". Decision 270 implementation and any later change
or employer/employee split have not been reconciled in an official 2025/2026 consolidation. Thus its 22 %
pension component and 2014 presumed-income list are historical readings, not wired dated figures.
The current 2025/2026 payroll rate, base ceiling and self-employed bands remain source-open; the carried
15 % computation on both keys follows the Fund's live table, with this conflicting primary act recorded.
See owners/LY/REFEREE_NOTES.md for the URLs, hashes, conditions and year-specific evidence limits.

Owner review (26.11.2026): the Tax Authority's live laws page https://tax.gov.ly/Law1.aspx supplied Fund decision
182/1991 (11.8.1991), held at jobs/ownly/sources/ly_decision182_1991.pdf,
SHA-256 7be364634254e6b1e88037b616064442524a928a4d366b7c194ea1643f9c284a. Art. 1 (b) assigns the
national employer 70 % of the contribution; art. 1 (c) says "جهة العمل أو الخدمة وتتحمل 75% من قيمة الإشتراك
الضماني" for non-national employers. The Fund's current table (URL above, image SHA-256
e17f6b2b7ef8709177c8401c5fac3b0b1439974cc6debf85a93f977b95b8f08b) labels the foreign-company share
"جهة العمل 11.250%" of salary within the 15 % total, from 1.6.1991 "الى الآن". The optional household input
lyEmployerForeign = true selects this share on both 2025 and 2026; without it the existing national-employer
calculation remains, with the unknown employer kind still noted. The reduced shares after maximum pension remain
unmodelled.
-/

namespace LyGlobal
open TaxKernel TaxKernel.Global R5Common

def social : Family :=
  { name := "2200 social security (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      if (g.household.bool? "lyEmployerForeign").getD false then
        employerOn "الاشتراك الضماني (حصة جهة العمل)"
          "Social Security Fund decision 182/1991 art. 1 (c): a non-national employer bears 75 % of the contribution; Fund contribution table (ssf.gov.ly/?page_id=654, read 26.11.2026), period from 1.6.1991 'until now': 15 % total, foreign employer 11.250 % of salary; input lyEmployerForeign = true" 1125 (-1) g
      else
        employerOn "الاشتراك الضماني (حصة جهة العمل)"
          "Social Security Law 13/1980 as amended by Law 1/1991 art. 3 (b) and Fund decision 182/1991 art. 1 (b): 70 % of the 15 % contribution = 10.50 % of salary; Social Security Fund contribution table (ssf.gov.ly/?page_id=654, read 26.11.2026), period from 1.6.1991 'until now': employer 10.500 %" 1050 (-1) g }

def socialUnsupported (g : CanonGlobal) : List String :=
  (if g.entity != .company && g.household.adults.any (·.selfEmployment > 0) then
    ["self-employed social-security contribution: Fund-approved presumed monthly income, registration category and maximum-pension status are not supplied by selfEmployment; Cabinet Decision 270/2014 art. 1 amended Regulation 1079/1991 art. 31 (effective 1 May 2014), with Fund-branch approval and profession limits; approved 2025/2026 bands and rate status unread"]
   else []) ++
  (if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
   if (g.household.bool? "lyEmployerForeign").getD false then
     ["employer social security at the non-national-employer share 11.25 % (input lyEmployerForeign = true); the reduced shares after the insured reaches the maximum pension are not modelled"]
   else
     ["employer social security at the national-employer share 10.50 % (foreign companies 11.25 %: the employer's kind is not on the line); shares as on the Social Security Fund's table read 26.11.2026; the reduced shares after the insured reaches the maximum pension are not modelled"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .down (1050 * 100000) BP == 10500


-- Pass 3q (21 November) took this family out of the model as grade C because only the 2016 compilation had been read.
-- f35 (26 November) read the Fund's current table and put it back: see the header.

/- O6C pins (13 Dec 2026). Fund table (ssf.gov.ly/?page_id=654): "جهة العمل 11.250%" (foreign employer) and employer
   10.500 % (national): wages 123,457 -> 123,457 x 1,125 / 10,000 = 13,888.9 -> 13,888; x 1,050 / 10,000 = 12,962.985 -> 12,962. -/
-- provenance: statute (Decision 182/1991 art. 1(b),(c); Fund contribution table)
#guard ((social.run [] { id := "s", household := { id := "s", adults := [{ age := 40, wages := 123457 }], raw := Lean.Json.mkObj [("lyEmployerForeign", Lean.Json.bool true)] } } []).map (·.due)) == [13888]
#guard ((social.run [] { id := "s", household := { id := "s", adults := [{ age := 40, wages := 123457 }] } } []).map (·.due)) == [12962]

end LyGlobal
