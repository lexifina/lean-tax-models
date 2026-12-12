import IqGlobal.Model
import TaxKernel.Global2

/-!
# Iraq: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Primary official sources for 2026:
* GCT consolidated Income Tax Law No. 113 of 1982 (GCT WP page 2029; `owners/IQ/law/iq_itl113_1982_gct.pdf`),
  Law No. 48 of 2015 (`owners/IQ/law/iq_law48_2015_itl_amend.pdf`, *Al-Waqai' Al-Iraqiyya* 4391), and Direct Deduction
  Instructions No. 1 of 2007 (`owners/IQ/law/gct_instr1_2007_page2125.json`, *Al-Waqai' Al-Iraqiyya* 4038);
* GCT Assessment Year 2026 Guidelines (`owners/IQ/law/gct_guidelines_2026.pdf`, post 3593 of 6.5.2026, pp. 9, 29:
  15 % CIT scale and Direct Deduction Instructions No. 1 of 2007 confirmed in force), GCT transfer controls post 3598
  of 6.5.2026, and GCT circulars list (page 3382, modified 26.7.2026);
* Worker Retirement and Social Security Law No. 18 of 2023 (`law/moj_law18_2023_social_security_en.pdf`, *Al-Waqai'
  Al-Iraqiyya* 4734), Real Estate Tax Law No. 162 of 1959 (`law/iq_rett162.txt`), RCC Decision No. 36 of 1997
  (`law/iq_rcc36_1997_gct.txt`), and Constitution of the Republic of Iraq (2005) art. 28 First (`law/cp_Iraq_2005.txt`).
-/

namespace IqGlobal.Y2026
open TaxKernel TaxKernel.Global

def familyYear (n : String) : FamilyYear :=
  match n with
  | "4100 ضريبة العقار" =>
    .same "Real Estate Tax Law 162/1959 arts. 1(6)-(7), 2(1)-(2), 4(1) (`law/iq_rett162.txt`, GCT legislation page 2113; no amending law in GCT circulars page 3382 of 26.7.2026): 10 % after 10 % maintenance deduction"
  | "2200 social security (employer)" =>
    .same "Worker Retirement and Social Security Law 18/2023 arts. 14 Second (b)-(c), 15 First (*Al-Waqai' Al-Iraqiyya* 4734, `law/moj_law18_2023_social_security_en.pdf`): permanent statute in force in 2026 (12 % / 25 % plus 8 % State share for oil-sector and foreign workers; 1x-5x minimum-wage bounds under art. 15 First)"
  | "1200 ضريبة الدخل" =>
    .same "Income Tax Law 113/1982 arts. 2(2), 13(2), 19(1)(a), 21(5) (`law/itl113.html.txt`) and GCT Assessment Year 2026 Guidelines (`owners/IQ/law/gct_guidelines_2026.pdf`, post 3593 of 6.5.2026, p. 9: 15 % CIT rate confirmed; WHT 15 % on cross-border non-bank interest, 0 % on taxed-profit dividends)"
  | "1100 Capital income and gains of individuals (detail) (reviewer F3)" =>
    .replace [IqGlobal.F3Stack0.family26 (GlobalModel.ofCountry IqTax.country)]
  | "5126 ضريبة المبيعات" =>
    .same "RCC decision 36/1997 item First (`law/iq_rcc36_1997_gct.txt`, GCT legislation page 2113): permanent 10 % sales tax on hotel and restaurant services (second-class extension of Budget Law 13/2023 art. 20 First unverified for 2026 on explicit class profiles)"
  | "4400 ضريبة نقل ملكية العقار" =>
    .same "Income Tax Law 113/1982 art. 2(4)(a)-(b) as added by Law 48/2015 art. 1 First (*Al-Waqai' Al-Iraqiyya* 4391, `owners/IQ/law/iq_law48_2015_itl_amend.pdf`; GCT legislation page 2113 and transfer controls post 3598 of 6.5.2026): first IQD 50 000 000 exempt, 3/4/5/6 % at 50/100/150 million"
  | _ => .unknown

def absent26 : List Absent :=
  otherAbsent.map fun a =>
    { a with why := a.why ++ "; 2026: Constitution of the Republic of Iraq (2005) art. 28 First; GCT legislation index (page 2113), circulars (page 3382, 26.7.2026) and 2026 Guidelines (post 3593, 6.5.2026): no wealth, inheritance/gift or general VAT law enacted." }

def plan : YearPlan :=
  { year := 2026,
    pit := .same "Income Tax Law 113/1982 arts. 6, 7(6)(a), 12, 13(1)(a) (`law/itl113.html.txt`), Direct Deduction Instructions 1/2007 arts. 5-8 (`owners/IQ/law/gct_instr1_2007_page2125.json`), and GCT Assessment Year 2026 Guidelines (`owners/IQ/law/gct_guidelines_2026.pdf`, post 3593 of 6.5.2026, p. 29): allowances (2.5M / 2.0M / 200k / 3.2M / 300k), pension exemption, and 3/5/10/15 % scale unchanged in 2026",
    families := familyYear,
    absent := absent26,
    notes := ["Iraq 2026: kernel 2.10.0 dated model; primary statutory citations in IqGlobal/Y2026/Model.lean"],
    keepUnsupported := true,
    unsupported := fun args g => IqGlobal.F3Stack0.notes26 (GlobalModel.ofCountry IqTax.country) args g }

def model : GlobalModel := IqGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (IqGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

end IqGlobal.Y2026

namespace IqGlobal
open TaxKernel TaxKernel.Global

/-- Iraq with its tax years: 2025 and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end IqGlobal
