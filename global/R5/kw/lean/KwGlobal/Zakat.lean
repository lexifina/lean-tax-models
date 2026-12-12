import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Kuwait 2025: zakat and contribution of shareholding companies, Law 46/2006 (OECD 1200)

Law No 46 of 2006 "في شأن الزكاة ومساهمة الشركات المساهمة العامة والمقفلة في ميزانية الدولة" (MoF copy
`mof.gov.kw/Desicions/Decree/PDF/Q46-2006.pdf`, an archived copy 22/04/2026, `law/kw_law46_2006_mof.pdf`, Arabic OCR checked on
the page image):
* art. 1: **1 %** a year of the net profits of Kuwaiti public and closed shareholding companies; the company may state
  what part is zakat on its funds and ask that the amount go to a public service;
* art. 2: collected by the Ministry of Finance for the public treasury; art. 3: executive regulation (not read);
* art. 4: government-owned companies set up by special laws and companies under Decree 3/1955 are outside it.
In force in 2025: Decree-Law 157/2024 (read, KW 1200) cites Law 46/2006 in its preamble (with no amending law) and takes
only the members of groups with EUR 750 m revenue out of it from tax periods beginning 1/1/2025 (art. 1).
Classification: a compulsory payment to the treasury on company profits: OECD 1200 (Guide §85: a tax is classed by its
base; the region's row had it at 6000). Model: a company flagged `shareholding` (a Kuwaiti public or closed
shareholding company), not `foreign` and not `mneGroup750`: 1 % of `profit` (the regulation's deductions not read).
Grade A (statute text read).
-/

namespace KwGlobal
open TaxKernel TaxKernel.Global R5Common

def zakatRegime : CorpRegime := { name := "الزكاة ومساهمة الشركات (القانون 46 لسنة 2006)", sched := Schedule.flat 100 }

-- provenance: property (well-formedness of the parameter record)
theorem zakatRegime_valid : TaxKernel.Global.CorpRegime.wf zakatRegime = true := by decide

def zakatApplies (g : CanonGlobal) : Bool :=
  g.entity == .company && g.company.flags.contains "shareholding" && !g.company.flags.contains "foreign" &&
    !g.company.flags.contains "mneGroup750"

def zakat : Family :=
  { name := "1200 الزكاة ومساهمة الشركات المساهمة", covers := [.cit],
    run := fun _ g _ =>
      if zakatApplies g then
        [zakatRegime.citCharge g.company "Law 46/2006 art. 1 (1 % of net profits of Kuwaiti public and closed shareholding companies), art. 2, 4; DL 157/2024 art. 1"]
      else [] }

/-! ## National Labour Support Tax, Law 19/2000 (OECD 1200; 2025 fix, builder 6, research J kw 3, grade B)

MoF executive rules and instructions of Law 19/2000 (2010; `law/kw_mof_nlst_rules2010_Q-19-2000.pdf`, MoF copy served
unchanged 25.6.2025 and 22.11.2026): **2.5 %** of the annual net profit of Kuwaiti companies listed on the Kuwait stock
exchange ("الضريبة المستحقة بواقع 2.5%"); the law's own art. 12 (1) was not read (rate from the rules: grade B).
DL 157/2024 art. 1 item 3: art. 12 (1) and 14 (2) do not apply to MNE groups under the DMTT from tax periods beginning
on or after 1.1.2025 (A). Model: a company flagged `listed`, not `foreign`, not `mneGroup750`: 2.5 % of `profit` (the
rules' deductions, e.g. dividends from listed subsidiaries already taxed, not modelled). -/
def nlstRegime : CorpRegime := { name := "ضريبة دعم العمالة الوطنية (القانون 19 لسنة 2000)", sched := Schedule.flat 250 }

-- provenance: property (well-formedness of the parameter record)
theorem nlstRegime_valid : TaxKernel.Global.CorpRegime.wf nlstRegime = true := by decide

def nlstApplies (g : CanonGlobal) : Bool :=
  g.entity == .company && g.company.flags.contains "listed" && !g.company.flags.contains "foreign" &&
    !g.company.flags.contains "mneGroup750"

def nlst : Family :=
  { name := "1200 ضريبة دعم العمالة الوطنية", covers := [.cit],
    run := fun _ g _ =>
      if nlstApplies g then
        [nlstRegime.citCharge g.company "Law 19/2000; MoF executive rules and instructions (2010): 2.5 % of the net profit of Kuwaiti listed companies; DL 157/2024 art. 1 item 3 (not for DMTT groups from 1.1.2025)"]
      else [] }

def nlstUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company || g.company.flags.contains "foreign" || g.company.flags.contains "mneGroup750" then [] else
  if g.company.flags.contains "listed" then
    ["NLST (Law 19/2000): base taken as the company's profit (the executive rules' deductions not modelled)"]
  else ["NLST (Law 19/2000, 2.5 %): applies to Kuwaiti companies listed on the Kuwait stock exchange: flag `listed` not given, not charged"]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nlstRegime.citTax { profit := 1000000 } == 25000
#guard nlstRegime.citTax { profit := 0 } == 0
def nlstT (fl : List String) : CanonGlobal :=
  { id := "c", entity := .company, household := { id := "c" }, company := { profit := 1000000, flags := fl } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((nlst.run [] (nlstT ["listed"]) []).map (·.due)) == [25000]
#guard ((nlst.run [] (nlstT ["shareholding"]) []).map (·.due)) == []
#guard ((nlst.run [] (nlstT ["listed", "mneGroup750"]) []).map (·.due)) == []
#guard ((nlst.run [] (nlstT ["listed", "foreign"]) []).map (·.due)) == []

def zakatUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company || g.company.flags.contains "foreign" || g.company.flags.contains "mneGroup750" then [] else
  (if g.company.flags.contains "shareholding" then
    ["zakat (Law 46/2006): base taken as the company's profit (the executive regulation's base and deductions not read); state-owned companies set up by special laws (art. 4) not told apart"]
   else ["zakat (Law 46/2006, 1 %): applies to Kuwaiti public and closed shareholding companies: flag `shareholding` not given, not charged"]) ++
  nlstUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard zakatRegime.citTax { profit := 1000000 } == 10000

end KwGlobal
