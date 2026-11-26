import TaxKernel.Global
import R5Common

/-!
# Libya 2025: employer social security contribution (2200)

Tax Authority encyclopaedia "موسوعة التشريعات الضريبية الحديثة" (2016, -> the 1.x copy; scanned):
* Law 1/1991 art. 3 and Fund decision 182/1991 art. 1 (PDF pp. 203-206): the contribution is shared 25 % insured,
  70 % employer, 5 % treasury for national employers; 25 % / 75 % for non-national employers;
* table "جدول توزيع عبء الاشتراكات الضمانية" (book p. 208, PDF p. 207, read as an image): total 15 % of the actual
  salary; "70% من الاشتراك وهو ما نسبته 10.50% من المرتب" for an employee of a national employer, 11.25 % for a
  non-national employer; in force from June 1991.
No ceiling in these texts. The 2016 compilation is the latest dated text reached.

f35 (2026-11-26), current version read: the Social Security Fund (صندوق الضمان الاجتماعي) publishes its contribution
table on https://ssf.gov.ly/?page_id=654 ("دفع وتحصيل الإشتراكات الضمانية"; the table is the image
wp-content/uploads/2012/09/123.jpg). Its last
period for the contribution shares is "من 1991/06/01 الى الآن" (from 1 June 1991 until now): الامانات والشركات الوطنية
(national bodies and companies) total 15 %, of which المضمون 25 % = 3.750 %, جهة العمل 70 % = 10.500 %, الخزانة 5 % =
0.750 %; الشركات الاجنبية (foreign companies) المضمون 3.750 %, جهة العمل 11.250 %. The same figures as the 2016
compilation; no later change of the shares is shown (the table's later rows, to "2015/08/01 until now", concern the
reduced shares after the insured reaches the maximum pension). The regulation itself (لائحة التسجيل والاشتراكات
والتفتيش) was not read, and the image carries no date of its own.
-/

namespace LyGlobal
open TaxKernel TaxKernel.Global R5Common

def social : Family :=
  { name := "2200 social security (employer)", covers := [.sscEmployer],
    run := fun _ g _ =>
      employerOn "الاشتراك الضماني (حصة جهة العمل)"
        "Social Security Law 13/1980 as amended by Law 1/1991 art. 3 (b) and Fund decision 182/1991 art. 1 (b): 70 % of the 15 % contribution = 10.50 % of salary; Social Security Fund contribution table (ssf.gov.ly/?page_id=654, read 26.11.2026), period from 1.6.1991 'until now': employer 10.500 %" 1050 (-1) g }

def socialUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
  ["employer social security at the national-employer share 10.50 % (foreign companies 11.25 %: the employer's kind is not on the line); shares as on the Social Security Fund's table read 26.11.2026; the reduced shares after the insured reaches the maximum pension are not modelled"]

#guard divR .down (1050 * 100000) BP == 10500


-- (21 November) took this family out of the model as incomplete because only the 2016 compilation had been read.
-- f35 (26 November) read the Fund's current table and put it back: see the header.

end LyGlobal
