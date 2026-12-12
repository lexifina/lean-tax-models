import TaxKernel.Global2
import LbGlobal.Model
import LbGlobal.Y2026.Social

/-!
# LB: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

2026 verification sources:
* **Primary official Arabic 2026 Budget Law (Law No. 40 of 10/02/2026)** fetched from Ministry of Finance
  (`https://www.finance.gov.lb/en-us/Finance/BI/ABDP/Annual%20Budget%20Documents%20and%20Process/Budget%20Law%202026%20Approved%20by%20Parliament.pdf`,
  held `owners/LB/law/mof_budget2026_law40.pdf`, ModDate 2026-02-13, sha256 `3b476a22...`), corroborated by MoF / Institut des
  Finances Basil Fuleihan **Citizen Budget 2026** (`y2026/research/src/lb/vf4/cb2026.pdf`, sha256 `f82dbf57...`):
  - Art. 45 (pp. 67-76) explicitly re-enacts DL 146/1959 arts. 9(5) (2.4 bn / 960 m / 480 m), 16 (96 m / 6 bn charity),
    41 (Schedule 2: 3-45 %), and 43 (0.5 % flat duty above 2.4 bn) for events from 16/11/2022 onwards.
  - Art. 53 (p. 80) re-enacts the 70 % first-registration exemption on registration & annual circulation (mechanical) fees for
    new full-electric and hybrid vehicles.
  - Confirms no rate/bracket change to PIT (DL 144/1959 arts. 7(9), 31, 32, 50, 56-58), CIT & branch profits tax (arts. 32,
    45(3), 72 bis), non-resident WHT (arts. 41-42; Decree 3692/2016; Decision 646/2024), Title III (arts. 69-72 bis, 82),
    Built Property Tax (Law 17/09/1962 arts. 52, 54), VAT standard rate & threshold (Law 379/2001 arts. 3, 16, 17, 25),
    domestic alcohol / energy drink / imported tobacco / cement excises, land-registry transfer fee (3 % / 5 %), fiscal stamp
    duty & betting ticket duty (DL 67/1967, arts. 24-25 & 35 administrative only; art. 44 quarry licence only), or annual
    vehicle circulation fee table.
* NSSF 2026 ceilings: Decree 887/2025 (sickness/maternity LBP 120 m/mo all 2026 -> 1,440 m/yr); Decree 422/2025 (family
  allowance LBP 18 m/mo Jan-Apr 2026) & Decree 2923 of 24/04/2026 / NSSF memo 831 of 04/05/2026 (LBP 28 m/mo May-Dec 2026 -> 296 m/yr).
-/

namespace LbGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "1200 ضريبة الأرباح" =>
    .same "2026 Budget Law (MoF Citizen Budget 2026, cb2026.pdf) & PwC Lebanon 1.7.2026: no change to DL 144/1959 CIT (17 % capital companies, art. 32 progressive partnerships), art. 9 intercompany dividends, art. 16 losses forward, art. 45(3) 15 % fixed-asset CGT, or arts. 41-42 / 70-72 bis WHT (incl. 8.5 % royalties under Decree 3692/2016 art. 3(b) & Decision 646/2024)"
  | "2100 NSSF employee contributions" =>
    .replace [LbGlobal.Y2026.socialEmployee26]
  | "2200 NSSF employer contributions" =>
    .replace [LbGlobal.Y2026.social26]
  | "1100 ضريبة دخل رؤوس الأموال المنقولة (الباب الثالث)" =>
    .same "DL 144/1959 arts. 69, 70, 72, 72 bis (Title III 7 % / 10 %) and art. 45(3)(c) & Budget Law 324/2024 art. 86 (1 % individual real-estate CGT explicitly in force through 31/12/2026): unchanged in 2026 (MoF Citizen Budget 2026)"
  | "4100 ضريبة الأملاك المبنية (Built property tax)" =>
    .same "Built Property Tax Law of 17/09/1962 arts. 52, 54 (Budget Law 324/2024 arts. 51, 53): 4/6/8/11/14 % slices & natural-person LBP 360 m owner-occupied deduction unchanged in 2026 (MoF Citizen Budget 2026, cb2026.pdf)"
  | "5111 الضريبة على القيمة المضافة, 5121 رسم الاستهلاك الداخلي" =>
    .same "2026 Budget Law (MoF Citizen Budget 2026 arts. 30-32, 51): VAT standard rate 11 %, art. 3 LBP 5 bn threshold & arts. 16-17 exemptions unchanged; Decree 56/2025 arts. 44, 48, 49 alcohol, energy-drink & imported-tobacco excises apply all year in 2026"
  | "4300 رسم الانتقال; 4400 رسم الفراغ" =>
    .same "2026 Budget Law (Law 40/2026 art. 45 & MoF Citizen Budget 2026): DL 146/1959 inheritance & gift schedule (3-45 %), art. 9(5) exemptions (2.4 bn / 960 m / 480 m for deaths from 16/11/2022), art. 16 gift exemptions (96 m / 6 bn charity), art. 43 0.5 % flat duty above 2.4 bn, and DL 148/1959 3 % / 5 % land transfer fee unchanged in 2026"
  | "5200 رسم السير السنوي للمركبات" =>
    .same "Budget Law 324/2024 art. 70(3) annual vehicle circulation fee table unchanged in 2026; 2026 Budget Law art. 53 (MoF Citizen Budget 2026 p. 19) re-enacts the 70 % first-registration exemption for electric and hybrid vehicles"
  | "4400 رسم الطابع المالي; 5120 رسم تذاكر الرهان" =>
    .same "2026 Budget Law (MoF Citizen Budget 2026 arts. 24-25, 35): DL 67/1967 proportional (4‰ / 1.5‰ / 3-5 % insurance / 10 % betting) and fixed stamp tariffs (Budget Law 324/2024 arts. 16, 66 & Decree 56/2025 art. 19) unchanged in 2026"
  | _ => .same "carried forward on 2026 key (ownlb, 2026-11-26)"

def otherAbsent26 : List Absent :=
  [{ oecd := .wealth,
     why := "4200: no net wealth tax in 2026: Constitution of Lebanon arts. 81-82 (cp_Lebanon_2004.txt: no tax except by law); primary 2026 Budget Law No. 40 of 10/02/2026 (mof_budget2026_law40.pdf, arts. 1-54 read in full, sha256 3b476a22...) and laws in force (DL 144/1959, DL 146/1959, Law 379/2001, Built Property Tax Law 17/09/1962, DL 67/1967) levy no net wealth tax." }]

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "2026 Budget Law (Law 40/2026 & MoF Citizen Budget 2026, cb2026.pdf): no change to DL 144/1959 Title I & Title II rates, brackets, or family/pension deductions (arts. 31, 32, 50, 56-58)",
    families := familyYear,
    absent := otherAbsent26,
    notes := ["LB 2026: kernel 2.10.0 dated model; verified against primary 2026 Budget Law No. 40/2026 (mof_budget2026_law40.pdf), MoF Citizen Budget 2026 & NSSF Decree 2923/2026 / memo 831"],
    keepUnsupported := false,
    unsupported := fun _ g =>
      LbGlobal.consumptionUnsupported g ++ LbGlobal.corporateUnsupported g ++ LbGlobal.Y2026.notes26 g
      ++ LbGlobal.payrollUnsupported g ++ LbGlobal.transfersUnsupported g ++ LbGlobal.builtPropertyUnsupported g
      ++ LbGlobal.vehiclesUnsupported g ++ LbGlobal.recordsUnsupported g }

def model : GlobalModel := LbGlobal.model.forYear plan

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (LbGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"
#guard model.absent.length == 1

end LbGlobal.Y2026

namespace LbGlobal
open TaxKernel TaxKernel.Global

/-- LB with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end LbGlobal
