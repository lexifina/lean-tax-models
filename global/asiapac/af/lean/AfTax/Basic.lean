import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Afghanistan: income tax of a resident natural person, 2025 (Islamic Republic statute; status under the de facto
# authorities unverified)

Access tier B, with an authority caveat. **Whose law**: the Income Tax Law 2009 of the Islamic Republic of
Afghanistan (Official Gazette 976, 18 March 2009) as consolidated to the amendment in Official Gazette 1209 of 13 April
2016, in the English translation of the Afghanistan Revenue Department ("An unofficial translation ... prepared by the
Afghanistan Revenue Department, Ministry of Finance"), read from the Internet Archive copy (2018-12-22) of
ard.gov.af/wp-content/uploads/2017/07/Income-Tax-Law-2009-Consolidated-to-Dec-2016-clean-1.pdf (`af/law/
itl2009_consol2016.pdf`, sha256 4f50ddde...). Since August 2021 the de facto authorities (the "Islamic Emirate")
administer taxes; no text from them was reachable: ard.gov.af answers with a PHP fatal error, moj.gov.af does not
connect, mof.gov.af (Next.js, de facto ministry) publishes no legislation section, and Global law holds only the 2004
Constitution. The model therefore states the last accessible statute; whether the de facto authorities apply it
unchanged in 2025 is not verified (summary.json `unsupported`). The Dari/Pashto Official Gazette text (authoritative)
was not reached.
-/

namespace AfTax
open TaxKernel

def roundR : Rule := { mode := .halfUp }

/-- Art. 4 (3): "From Afs.0 to Afs.5,000 monthly 0%; From Afs.5,001 to Afs.12,500 2%; From Afs. 12,501 to Afs. 100,000
10% + Afs. 150 fixed amount; From Afs. 100,000 and above 20% + Afs.8,900 fixed amount" (a monthly schedule). -/
def monthly : Schedule := Schedule.ofList [(0, 0), (5000, 200), (12500, 1000), (100000, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem monthly_valid : TaxKernel.Schedule.wf monthly = true := by decide

/- The fixed amounts (150; 8,900) are the band sums. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthly.tax roundR 12500 = 150 ∧ monthly.tax roundR 100000 = 8900

/-- Art. 4(3), OG 976 (18 March 2009), pp. 18-19:
«مالیات بر عایدات اشخاص حقیقی مطابق جدول ذیل سنجش می گردد».
Held original: owners/AF/sources/OG_0976.pdf, official laws.moj.gov.af/ShowLawPersian.aspx,
SHA-256 f358cc2a14cb9ef42bab1b2b6fb040cb329dab1d6f1fb1cfb6c4024ffa4c4d42.
ARD Dari manual 2010-08-001-001-D, p. 16, para. 2.4 applies that table to
«عايد سالانه شخص حقيقی» by scaling monthly bands to the year.
Scale thresholds before calculation so division of income and monthly whole-unit
rounding do not discard precision. Whole-unit half-up is the output convention,
not a rounding direction established by Art. 4. This numerical correction is
shared by 2025 and 2026; current-law applicability remains explicitly unverified. -/
def annualSchedule : Schedule :=
  ⟨monthly.bands.map fun b => { b with lo := 12 * b.lo }⟩

-- provenance: property (well-formedness of the parameter record)
theorem annualSchedule_valid : TaxKernel.Schedule.wf annualSchedule = true := by decide

def annual (x : Int) : Int := annualSchedule.tax roundR (pos x)

/- ARD manual p. 16, para. 2.4: «1,500,000 افغانی عايد سالانه»;
«166,800 افغانی مجموع ماليه». Historical example, not current-year validation. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annual 1500000 = 166800

/- Pin of the Art. 4 (3) 2 % band start (monthly AFN 5,000, annual 12 × 5,000 = 60,000):
income 137,375 lies in the 2 % band (60,000 to 150,000); tax = (137,375 − 60,000) × 2 % = 77,375 × 0.02 = 1,547.5,
half up = 1,548. A start of 5,001 (annual 60,012) gives 77,363 × 0.02 = 1,547.26 → 1,547. -/
-- provenance: statute (Income Tax Law 2009 art. 4 (3): "From Afs.5,001 to Afs.12,500 2%"; hand arithmetic above)
#guard annual 137375 = 1548

def compute (c : HouseholdLine) : Out :=
  let rs := c.adults.map fun a => (a.wages + a.selfEmployment, annual (a.wages + a.selfEmployment))
  Out.make c "AF" "AFN" (sumInts (rs.map (·.2)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.1))),
                Out.dStr "authority" "Income Tax Law 2009 (Islamic Republic), consolidated to OG 1209 (2016); application by the de facto authorities in 2025 unverified"])
    (unsupported := ["statute status in 2025 under the de facto authorities not verified (no accessible text from them)",
      "rent (Art. 16, 59), interest and dividends (Income Tax Law 2009 Arts. 13, 46) and pensions (Art. 17 (2): government pensions exempt) not modelled",
      "no employee social contribution modelled (pension law not reached)"])

def country : Country :=
  { code := "AF", name := "Afghanistan (Income Tax Law 2009 as consolidated 2016; de facto status unverified)",
    currency := "AFN", year := "2025", compute := compute }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : monthly.progressive = true := by decide
abbrev sched : Schedule := monthly

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

end AfTax
