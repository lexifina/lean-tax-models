import AfGlobal.Model
import TaxKernel.WellFormed

/-!
# Afghanistan 2026: income tax of natural persons after the July 2026 package (added 1 Dec 2026, rate cross-check, rc)

To 11 July 2026 the Income Tax Law 2009 art. 4 (3) schedule applies (`AfTax.monthly`: 0 % to AFN 5,000 a month, 2 % to
12,500, 10 % to 100,000, 20 % above). The package announced by the Ministry of Finance on 21 Saratan 1405 (12 July 2026)
changes it for natural persons:
* Ministry of Finance press release of 21 Saratan 1405 (mof.gov.af/dr, Internet Archive copy of 11 Aug 2026): "معافیت
  عواید سالانه اشخاص حقیقی تا (120000) افغانی معاف گردید در حالیکه قبلاً (60000) افغانی بود";
* alemarahenglish.af, "Stimulating Investment, Empowering Enterprise: Afghanistan's Strategic Tax Reductions"
  (12 July 2026): "Effective from the 21st of Changash 1405"; "the exemption threshold raised from 5,000 to 10,000
  Afghanis monthly"; "The abolition of the cumbersome 2 percent tax norm"; "rates of 10 percent and 15 percent above
  clarified thresholds";
* Pajhwok (12 July 2026), reporting the Deputy Prime Minister at the announcement: annual incomes "between 120,000 and
  1.2 million afghanis would pay 10 percent tax", "more than 1.2 million afghanis annually ... 15 percent".
New monthly schedule from 12 July 2026: 0 % to 10,000; 10 % to 100,000; 15 % above (annual: 120,000 and 1,200,000).
Year rule: as for the company tax (Y2026/Cit.lean), the year's tax is split by days: the 2009 schedule on 192/365
(1 January - 11 July) and the new one on 173/365 (12 July - 31 December), each on the year's income, half up.
-/

namespace AfGlobal.Y2026.Pit26
open TaxKernel

def monthly26 : Schedule := Schedule.ofList [(0, 0), (10000, 1000), (100000, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem monthly26_valid : TaxKernel.Schedule.wf monthly26 = true := by decide

def annual26Schedule : Schedule :=
  ⟨monthly26.bands.map fun b => { b with lo := 12 * b.lo }⟩

-- provenance: property (well-formedness of the parameter record)
theorem annual26Schedule_valid : TaxKernel.Schedule.wf annual26Schedule = true := by decide

def annual26 (x : Int) : Int := annual26Schedule.tax AfTax.roundR (pos x)

def daysOld : Int := 192
def daysNew : Int := 173

/-- the year's tax: the 2009 schedule to 11 July, the July 2026 schedule from 12 July, by days -/
def annualBlend (x : Int) : Int :=
  divR .halfUp (AfTax.annual x * daysOld + annual26 x * daysNew) (daysOld + daysNew)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annual26 120000 = 0 ∧ annual26 1200000 = 108000 ∧ annual26 1500000 = 153000
#guard AfTax.annual 1500000 = 166800
#guard annualBlend 1500000 = 160259
#guard annualBlend 60000 = 0

def compute (c : HouseholdLine) : Out :=
  let rs := c.adults.map fun a => (a.wages + a.selfEmployment, annualBlend (a.wages + a.selfEmployment))
  Out.make c "AF" "AFN" (sumInts (rs.map (·.2)))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.1))),
                Out.dStr "authority" "Income Tax Law 2009 art. 4 (3) to 11 July 2026; from 12 July 2026 (21 Saratan 1405) the Ministry of Finance package: exempt to AFN 10,000 a month, 2 % band abolished, 10 % to 100,000 and 15 % above; the year split by days (192/173)"])
    (unsupported := ["the 12 July 2026 schedule is taken from the Ministry of Finance release and the official announcement (alemarahenglish.af); the implementing text was not reached; the year is split by days",
      "rent (Art. 16, 59), interest (Income Tax Law 2009 Arts. 13, 46) and pensions (Art. 17 (2): government pensions exempt) are not computed; dividends bear the 20 % withholding of Art. 46 (1) 2 on a line of their own",
      "no employee social contribution modelled (pension law not reached)"])

def country : Country :=
  { code := "AF", currency := "AFN", year := "2026",
    name := "Afghanistan (Income Tax Law 2009 art. 4 (3) and the July 2026 Ministry of Finance package)",
    compute := compute, computeWith := fun _ c => compute c }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (country.computeWith [] { id := "t", adults := [{ age := 40, wages := 1500000 }] }).incomeTax == 160259

end AfGlobal.Y2026.Pit26
