import AfGlobal.Model
import TaxKernel.WellFormed

/-!
# Afghanistan 2026: income tax of legal persons (1200), added 1 Dec 2026 (rate cross-check, rc)

The 2025 model booked no company tax (its family was dropped: no 2025 text beyond the MoF consolidation of December 2016).
Sources:
* Income Tax Law 2009, MoF consolidation "Version: December 2016" (world/B11-south-asia/af/law/itl2009_consol2016.pdf),
  art. 4 (1): "The income tax of legal persons shall be 20" percent; MoF Guide 04 "Tax Overview for Businesses,
  Investors & Individuals" (mof.gov.af/sites/default/files/2019-03/): 20 % of net taxable income.
* Ministry of Finance, press release of 21 Saratan 1405 (12 July 2026), "نشستی مطبوعاتی به منظور اعلان تخفیف های مالیاتی
  دایر گردید" (mof.gov.af/dr/, Internet Archive copy of 11 Aug 2026): "مالیات بر عایدات اشخاص حکمی (شرکت ها و شفاخانه ها)
  از (20) فیصد به (10) فیصد کاهش یافته", announced by the Deputy Prime Minister for administrative affairs on the
  leader's order; MoF release of 25 Saratan 1405 (16 July 2026) on presenting the new reductions to the tax offices.
  Pajhwok (12 July 2026): mining extraction companies stay at 20 %.
Effective date: the Islamic Emirate's official site (alemarahenglish.af, "Stimulating Investment, Empowering Enterprise:
Afghanistan's Strategic Tax Reductions", 12 July 2026): "Effective from the 21st of Changash 1405 AH" (12 July 2026); its
release of the same day ("Ministry of Finance Announces Tax Reductions Across Various Economic Sectors"): 10 % "except
mining-related entities". The tax year (calendar 2026 here) is split by days: 20 % to 11 July (192 days) and 10 % from
12 July (173 days), i.e. the year's taxable income x (20 % x 192 + 10 % x 173) / 365 = 15.26 %; a company with the flag
"miningExtraction" pays 20 % all year.
Not modelled: loss vintages (the input is one total), exemptions.
-/

namespace AfGlobal.Y2026.Cit
open TaxKernel TaxKernel.Global

def citR : CorpRegime := { name := "Income tax of legal persons", sched := Schedule.flat 2000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

/-- days of calendar 2026 before and from 12 July (21 Saratan 1405) -/
def daysBefore12Jul : Int := 192
def daysFrom12Jul : Int := 173

def taxable (co : Company) : Int := citR.taxableProfit co

def citOf (co : Company) : Int :=
  let t := taxable co
  if co.flags.contains "miningExtraction" then divR .down (t * 2000) BP
  else divR .down (t * (2000 * daysBefore12Jul + 1000 * daysFrom12Jul)) (BP * (daysBefore12Jul + daysFrom12Jul))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard citOf { profit := 3650000 } == 557000
#guard citOf { profit := 1000000, flags := ["miningExtraction"] } == 200000
#guard citOf { profit := 0 } == 0

def statute : String :=
  "Income Tax Law 2009 art. 4 (1) (20 %; MoF consolidation Dec 2016); MoF press release 21 Saratan 1405 (12 July 2026): income tax of legal persons (companies and hospitals) reduced from 20 % to 10 %; effective 21 Saratan 1405 = 12 July 2026 (alemarahenglish.af, 12 July 2026): 20 % on 192/365 and 10 % on 173/365 of the year's taxable income; mining-related entities 20 % (alemarahenglish.af; Pajhwok 12 July 2026)"

def family : Family :=
  { name := "1200 Income tax of legal persons (2026)", covers := [.cit],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [charge .cit "Income tax of legal persons" (citR.beforeLosses g.company) (fun _ => taxable g.company)
        (fun _ => citOf g.company) (statute := statute)] }

def notes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["AF income tax of legal persons 2026: 20 % to 11 July and 10 % from 12 July 2026 (21 Saratan 1405), split by days; mining-related entities (flag miningExtraction) 20 %"]

end AfGlobal.Y2026.Cit
