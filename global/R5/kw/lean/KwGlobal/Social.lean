import TaxKernel.Global
import KwTax.Basic
import R5Common

/-!
# Kuwait 2025: employer social insurance contributions (2200)

PIFSS consolidated book 1 (laws, edition 2021, `law/pifss_book1_2021.pdf`; pages read as images, the text layer
garbles digits):
* Social Insurance Law 61/1976 art. 11(ب) (as amended by DL 127/1992): employers pay "(10%) من مرتبات المؤمن عليهم";
  art. 1(م) note: maximum salary KD 1,500 a month (Ministerial Decision 7/2010, from 2011-04-01); p. 23, 18.
* Supplementary insurance DL 128/1992 art. 4(ب) (restated in the explanatory memorandum, p. 207): employers "(10%)"
  of the salary above the basic maximum; art. 1(3): supplementary maximum KD 1,250 a month (Decision 1/2005), p. 292.
  So 10 % on the salary up to KD 2,750 a month.
* Pension-increase fund Law 25/2001 art. 8 and its table (p. 119): column "الاشتراك الشهري من صاحب العمل"
  gives "1%" for "العاشرة وما بعدها"; note (2): "على أساس مجموع المرتب في التأمين الأساسي والمرتب في التأمين التكميلي".
  Thus the employer share is 10 + 1 + 0.5 = 11.5 %.
* Unemployment insurance Law 101/2013 art. 3 first (2) (p. 312): employers "(0.5%)" of the basic and supplementary
  salaries; private and oil sectors.
* Work injuries (Law 61/1976 part IV, 2 %): not in force (DL 126/1977 defers parts IV-V to a decree; p. 43 note).
Insured persons are Kuwaiti (the 1.x model is a Kuwaiti private-sector employee); `nationality` other than
`national` gives no charge. Official source: https://www.pifss.gov.kw/LegislativeGuide/ (book 1, 16 September 2021), SHA-256
e7aa4de59fddf7d3c1682f3c233706227d74d626ad9baa8c3411013b6e0da7ba. The 1% table entry was read in the page image.
The existing rate is retained for both 2025 and 2026; later amendment history is unread for both years.
This source correction does not certify the parameters as current-year law.
-/

namespace KwGlobal
open TaxKernel TaxKernel.Global R5Common

def nationalityKw (g : CanonGlobal) : String := (g.str? "nationality").getD ((g.household.str? "nationality").getD "national")

/-- KD 2,750 a month (basic 1,500 + supplementary 1,250), a year. -/
def kwCap : Int := (1500 + 1250) * 12

def socialPre3q : Family :=
  { name := "2200 PIFSS employer contributions", covers := [.sscEmployer],
    run := fun _ g _ =>
      if nationalityKw g != "national" then [] else
      employerOn "اشتراكات التأمينات الاجتماعية (صاحب العمل)"
        "PIFSS employer contribution 11.5 %: Law 61/1976 art. 11(b) 10 % (KD 1,500); DL 128/1992 art. 4(b) 10 % (next KD 1,250); Law 25/2001 art. 8 table 1 % on basic plus supplementary salary; Law 101/2013 art. 3 0.5 % on those salaries. PIFSS official book 1, 16 September 2021, pp. 23, 119, 292, 312; later amendment history unread for 2025 and 2026." 1150 kwCap g }

/-- The family retained since KW 2025-FIX-B17; its 1% employer fund component is identified in Law 25/2001 art. 8. -/
def social : Family := socialPre3q

def socialUnsupportedPre3q (g : CanonGlobal) : List String :=
  if g.entity == .company || !(g.household.adults.any (·.wages > 0)) then [] else
  ["employer: 11.5 % components identified in the PIFSS official 2021 book; later amendment history unread for 2025 and 2026; government employers (no unemployment share) and the minimum salary not applied; non-Kuwaitis are outside PIFSS"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kwCap == 33000
#guard divR .down (1150 * 33000) BP == 3795


/-- The family is active in the existing model; its post-2021 amendment history remains unread. -/
def selfEmploymentUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else KwTax.selfEmploymentUnsupported g.household

def socialUnsupported (g : CanonGlobal) : List String :=
  socialUnsupportedPre3q g ++ selfEmploymentUnsupported g

end KwGlobal
