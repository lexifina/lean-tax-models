import OmGlobal.Model
import TaxKernel.Global2.MultiYear

/-!
# Oman: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)



| 2025 family | 2026 |
|---|---|
| PIT (1.x) | unchanged |
| VAT + excise, income tax + WHT | unchanged (MJLA list) |
| 2200 social protection | dated (monitor MC5, MC6): sick and unusual leave branch, employer 1 % of the wage from 19.7.2026 (SPL art. 121, 123; RD 52/2023 art. 6 (3) as replaced by RD 60/2025), Omani and, from the same day, non-Omani workers (SPF decision R/2026/13): 166/365 of 2026 |
| 4100, 4400 municipal fees | unknown |
-/

namespace OmGlobal.Y2026
open TaxKernel TaxKernel.Global


-- monitor:begin (MC5 om.e3.sickness_leave_employer)
/-- Social Protection Law (RD 52/2023), Part III chapter 6, the sick and unusual leave branch: art. 121 (compulsory for
every Omani working in Oman; non-Omanis by categories the Fund's board decides), art. 123 (the employer pays 1 % of the
wage a month, computed by day; art. 52's ceiling is not cited, so none). In force three years after RD 52/2023 (issued
19.7.2023): RD 52/2023 art. 6 (3) as replaced by RD 60/2025 art. 1 (OG 1604), so from 19.7.2026, 166 days of 2026
(19.7.-31.12.). On the annual wage: 1 % x wage x 166 / 365, rounded down. Added by the tax-law monitor (
2026-11-24).
Non-Omani workers (2026-11-24): SPF board decision R/2026/13 (OG 1654, issued 15.6.2026) art. 1 makes the
branch compulsory for every non-Omani employee of the State's administrative units and other public legal persons and
every non-Omani worker of a private-sector establishment under the Labour Law; art. 3: from 19 July 2026. Same 1 % and
the same 166 days of 2026. A domestic worker (outside the Labour Law) is not a category of art. 1: no input marks one. -/
def sickDays26 : Int := 166

def sickStatute26 (national : Bool) : String :=
  if national then "Social Protection Law art. 121, 123 (1 % of the wage, by day); in force from 19.7.2026 (RD 52/2023 art. 6 (3) as replaced by RD 60/2025 art. 1): 166/365 of 2026 (tax-law monitor MC5)"
  else "Social Protection Law art. 121 para. 3, 123 (1 % of the wage, by day); non-Omani workers from 19.7.2026 (SPF decision R/2026/13 art. 1, 3): 166/365 of 2026 (tax-law monitor MC6)"

def sickLeave26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let national := nationalityOm g == "national"
  (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (a, i) =>
    charge .sscEmployer "sick and unusual leave (employer)" a.wages (fun w => pos w)
      (fun b => divR .down (100 * sickDays26 * b) (BP * 365))
      (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
      (statute := sickStatute26 national)

def social26 : Family :=
  { OmGlobal.social with run := fun args g p => OmGlobal.social.run args g p ++ sickLeave26 g }

def wageCase26 (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ age := 35, wages := w }] } }

-- 12 000: 11 % + 1 % = 1 440; 0.5 % + 1 % = 180; 1 % x 166/365 = 54.57 -> 54
#guard (social26.run [] (wageCase26 12000) []).map (·.due) == [1440, 180, 54]
-- 60 000: ceiling 36 000 x 12 % = 4 320; 1.5 % = 900; 1 % x 166/365 = 272.88 -> 272
#guard (social26.run [] (wageCase26 60000) []).map (·.due) == [4320, 900, 272]
#guard (sickLeave26 { wageCase26 12000 with entity := .company }).isEmpty
-- a non-Omani worker (SPF decision R/2026/13): only the sick-leave branch, 12 000 x 1 % x 166/365 = 54.57 -> 54
def foreignCase26 (w : Int) : CanonGlobal := { wageCase26 w with raw := Lean.Json.mkObj [("nationality", Lean.Json.str "expatriate")] }

#guard nationalityOm (foreignCase26 12000) == "expatriate"
#guard (OmGlobal.social.run [] (foreignCase26 12000) []).isEmpty
#guard (social26.run [] (foreignCase26 12000) []).map (·.due) == [54]
-- monitor:end (MC5 om.e3.sickness_leave_employer)

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية" =>
    .same "VAT Law RD 121/2020 (5 %) and Excise Tax Law RD 23/2019: no 2025-26 royal decree amends them or ratifies the GCC excise annex (MJLA list of 2025-26 royal decrees); executive regulations and Tax Authority decisions not checked"
  | "1200 ضريبة الدخل" =>
    .same "Income Tax Law RD 28/2009 incl. art. 52 WHT: no 2025-26 amending royal decree (MJLA list of 2025-26 royal decrees); RD 2026/101 and 2026/105 concern the separate DMTT law"
  | "2200 Social Protection Fund (employer)" => .replace [OmGlobal.Y2026.social26]
  | "4400 رسوم تسجيل التصرفات العقارية" =>
    .same "MD 570/2025 regulation Annex 7 item 1 (3 % of the value of the property) untouched by MD 2026/36 (22.4.2026), which amends only Annex 7 item 2 (flat OMR 40 on transfers to own companies), Annex 14 exemptions and usufruct"
  | "4100 رسوم تسجيل عقود الإيجار (بلدية مسقط)" =>
    .same "PwC Oman 7.7.2026, municipal taxes: \"Property rents: 3%\" (the Muscat lease-contract fee modelled in 2025 at 3 % of rent x term)."
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "No PIT before 2028 (RD 56/2025); RD 52/2023 arts 52, 70, 116: 7.5 % wage collection plus 0.5 % job security; annual-settlement classes capped under R/2023/7 art. 9. R/2026/12 changes art. 61(1) pension eligibility, not contribution collection",
    families := familyYear,
    absent := [],
    notes := ["Oman 2026: kernel 2.10.0 dated model; family statuses in OmGlobal/Y2026/Model.lean"],
    keepUnsupported := false,
    unsupported := fun args g => OmGlobal.businessVat2026Notes g ++
      if g.purchases.any (fun p => p.kind.isRealEstate) then
        ["registration fee charged to the buyer (the regulation names no payer); transfers to own companies (flat OMR 40 from MD 2026/36), funds and Islamic-bank sales not distinguished: 3 % applied"] else [] }

/-- Income tax on an establishment owned by a natural person (2 Dec 2026). Income Tax Law (Royal Decree 28/2009,
text) art. 1(27): «المؤسسة: المؤسسة الفردية التي يملكها شخص طبيعي بمفرده وتمارس في عمان نشاطا تجاريا أو صناعيا
أو مهنيا على وجه الاستقلال»; art. 112 as replaced by Royal Decree 9/2017: «بتطبيق معدل (١٥٪) خمسة عشر بالمائة من
الدخل الخاضع للضريبة لأي مؤسسة أو شركة عمانية أو منشأة مستقرة». `selfEmployment` is the taxable income of the owner's
establishment. The small-establishment regime of art. 159 bis (15) (3 %, or exempt, on the Regulations' criteria) is
not applied: the criteria are not stated on a household. -/
def establishmentTax (profit : Int) : Int := divR .down (1500 * pos profit) BP

#guard establishmentTax 15000 == 2250 ∧ establishmentTax (-1) == 0

def establishmentFamily26 : Family :=
  { name := "1100 Income tax on a natural person's establishment", covers := [.pit],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      g.household.adults.zipIdx.filterMap fun (a, i) =>
        if a.selfEmployment ≤ 0 then none else
        some (charge .pit "Income tax on a natural person's establishment" a.selfEmployment pos establishmentTax
          (event := s!"adult {i + 1}") (level := .central)
          (statute := "Income Tax Law (RD 28/2009) arts. 1(27), 112 (RD 9/2017): 15 % of the taxable income of an establishment owned by a natural person; art. 159 bis (15) small-establishment regime not applied")) }

def establishmentNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company && g.household.adults.any (fun a => a.selfEmployment > 0) then
    ["self-employment: taxed as an establishment at 15 % (Income Tax Law art. 112); the 3 % rate or exemption of small establishments (art. 159 bis (15)) is not applied"] else []

def model : GlobalModel :=
  { OmGlobal.model.forYear plan with
    families := (OmGlobal.model.forYear plan).families ++ [establishmentFamily26],
    unsupported := fun args g => (OmGlobal.model.forYear plan).unsupported args g ++ establishmentNotes26 g }

#guard (OmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == "2026"

/-- OM 6: a home bought for OMR 100 000 pays 3 000 registration fee in 2026 as in 2025. -/
def regCase : CanonGlobal := { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 100000 }] }
def regDues (m : GlobalModel) : List Int :=
  ((m.families.filter (·.name == "4400 رسوم تسجيل التصرفات العقارية")).flatMap fun f => f.run [] regCase []).map (·.due)
#guard regDues model == [3000]
#guard regDues OmGlobal.model == [3000]

end OmGlobal.Y2026

namespace OmGlobal
open TaxKernel TaxKernel.Global

/-- Oman with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }

theorem dated_base : dated.base = model := rfl

/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

#guard modelledYears dated.forYear == [2025, 2026]

end OmGlobal
