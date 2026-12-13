import NpGlobal.Pit
import TaxKernel.WellFormed

/-!
# Nepal FY 2082/83: income tax on entities (1200)

Income Tax Act 2058 as amended by the Finance Act 2082 (`world/B11-south-asia/np/law/ita2058_fa2082.pdf`): Schedule 1
rates as read by the registry (B).
* **Schedule 1 s. 2**: entities 25 %; banks, financial institutions, telecom, tobacco and alcohol 30 % (flag `bank`);
  special industries 20 %.

FT review (2026-11-21): **ITA 2058 s. 88** in the consolidation as amended by the Finance Act 2082
(`world/B11-south-asia/np/law/ita2058_fa2082.pdf`, sha256 8a1ca760... in that folder's SHA256SUMS; text layer
`ita2058.txt` lines 4645-4800, Devanagari with ligature damage, the rates legible):
* **s. 88 (1)**: a resident person paying "नेपालमा स्रोत भएको ब्याज, ... रोयल्टी, सेवा शुल्क, ... भुक्तानी गर्दा कुल भुक्तानी रकमको
  पन्ध्र प्रतिशतका दरले कर कट्टी गर्नु पर्नेछ" (interest, royalties, service fees with a source in Nepal: 15 % of the gross
  payment); the provisos' lower rates (5 % commission paid by a resident employment company to a non-resident,
  10 % aircraft lease, 5 % interest on foreign-currency loans of banks and of hydropower projects, ...) are not modelled.
* **s. 88 (2) (क)**: "लाभांश भुक्तानी गरेकोमा भुक्तानी रकमको पाँच प्रतिशत" (dividends: 5 %).
Recipient type does not change the rate; tax withheld on a payment to an individual is booked under 1100.
-/

namespace NpGlobal.Corporate
open TaxKernel TaxKernel.Global

/-- The rate by the company's flags (sector), else the general rate. -/
def rateOf (co : Company) : Int := if co.flags.contains "bank" then 3000 else if co.flags.contains "specialIndustry" then 2000 else 2500

def cit (co : Company) : CorpRegime :=
  { name := "Income tax on entities",
    sched := Schedule.flat (rateOf co) }

def citStatute : String := "ITA 2058 Schedule 1 s. 2"

def wht : Wht :=
  { name := "Withholding tax on payments (ITA 2058 s. 88)", rules := [
      { kind := .dividend, rateBp := 500, statute := "ITA 2058 s. 88 (2) (क) (5 %)" },
      { kind := .interest, rateBp := 1500, statute := "ITA 2058 s. 88 (1) (15 %)" },
      { kind := .royalty, rateBp := 1500, statute := "ITA 2058 s. 88 (1) (15 %)" },
      { kind := .services, rateBp := 1500, statute := "ITA 2058 s. 88 (1) (सेवा शुल्क, 15 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [(cit g.company).citCharge g.company citStatute]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if !g.company.paymentsAbroad.isEmpty then ["ITA 2058 ss. 88–89: payment input does not resolve Nepal-source status, statutory payer/payee and subtype/purpose conditions, defined-contract/threshold aggregation, statutory exceptions or treaty rates; the displayed charge uses a general payment-kind rate"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cit { profit := 1000000 }).citTax { profit := 1000000 } == 250000
-- s. 88 (2) (क) 5 %; s. 88 (1) 15 %
#guard wht.amount { kind := .dividend, amount := 1000 } == 50
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 150
#guard wht.amount { kind := .services, amount := 1000, toCompany := false } == 150

-- provenance: statute (ITA 2058 as amended by FA 2082, IRD consolidation law/ird_ita2058_fa2082.pdf, Sch.1 s.2(1)
--   "कुनै मनकायको करयोग्य आयमा पच्चीस प्रमतितका दरले कर लाग्नेछ" (25 %); not amended by FA 2083 s.57 (gazette pp.199-216 OCR read).
--   1,234,568 x 25 % = 308,642.
#guard (cit { profit := 1234568 }).citTax { profit := 1234568 } == 308642
-- provenance: statute (same text, Sch.1 s.2(2) "कुनै बैङ्क, ववत्तीय सं स्था ... करयोग्य आयमा तीस प्रमतितका दरले कर लाग्नेछ" (30 %)).
--   1,234,570 x 30 % = 370,371.
#guard (cit { profit := 1234570, flags := ["bank"] }).citTax { profit := 1234570, flags := ["bank"] } == 370371
-- provenance: statute (same text, s.88(1) "कुल भुिानी रकमको पन्र प्रमतितका दरले कर कट्टी" (15 %)). 98,760 x 15 % = 14,814.
#guard wht.amount { kind := .interest, amount := 98760 } == 14814
#guard wht.amount { kind := .royalty, amount := 98760 } == 14814

end NpGlobal.Corporate
