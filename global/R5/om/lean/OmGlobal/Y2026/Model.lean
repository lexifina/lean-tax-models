import OmGlobal.Model
import TaxKernel.Global2.MultiYear
import TaxKernel.Global2.Benefits
import OmGlobal.FamilyIds

/-!
# Oman: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/om.json` (MJLA list of royal decrees 2026/1-105). Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/om_cfg.json`.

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
(19.7.-31.12.). On the annual wage: 1 % x wage x 166 / 365, rounded down. Added by the tax-law monitor (reviewer MC5,
2026-11-24).
Non-Omani workers (reviewer MC6, 2026-11-24): SPF board decision R/2026/13 (OG 1654, issued 15.6.2026) art. 1 makes the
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
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (social26.run [] (wageCase26 12000) []).map (·.due) == [1440, 180, 54]
-- 60 000: ceiling 36 000 x 12 % = 4 320; 1.5 % = 900; 1 % x 166/365 = 272.88 -> 272
#guard (social26.run [] (wageCase26 60000) []).map (·.due) == [4320, 900, 272]
#guard (sickLeave26 { wageCase26 12000 with entity := .company }).isEmpty
-- a non-Omani worker (SPF decision R/2026/13): only the sick-leave branch, 12 000 x 1 % x 166/365 = 54.57 -> 54
def foreignCase26 (w : Int) : CanonGlobal := { wageCase26 w with raw := Lean.Json.mkObj [("nationality", Lean.Json.str "expatriate")] }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nationalityOm (foreignCase26 12000) == "expatriate"
#guard (OmGlobal.social.run [] (foreignCase26 12000) []).isEmpty
#guard (social26.run [] (foreignCase26 12000) []).map (·.due) == [54]
-- monitor:end (MC5 om.e3.sickness_leave_employer)

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية" =>
    .same "VAT Law RD 121/2020 (5 %) and Excise Tax Law RD 23/2019: no 2025-26 royal decree amends them or ratifies the GCC excise annex (MJLA list of 2025-26 royal decrees); executive regulations and Tax Authority decisions not checked (B)"
  | "1200 ضريبة الدخل" =>
    .same "Income Tax Law RD 28/2009 incl. art. 52 WHT: no 2025-26 amending royal decree (MJLA list of 2025-26 royal decrees); RD 2026/101 and 2026/105 concern the separate DMTT law"
  | "2200 Social Protection Fund (employer)" => .replace [OmGlobal.Y2026.social26]
  | "4400 رسوم تسجيل التصرفات العقارية" =>
    .same "MD 570/2025 regulation Annex 7 item 1 (3 % of the value of the property) untouched by MD 2026/36 (22.4.2026), which amends only Annex 7 item 2 (flat OMR 40 on transfers to own companies), Annex 14 exemptions and usufruct (builder 6, reviewer M3, A)"
  | "4100 رسوم تسجيل عقود الإيجار (بلدية مسقط)" =>
    .same "PwC Oman 7.7.2026, municipal taxes: \"Property rents: 3%\" (the Muscat lease-contract fee modelled in 2025 at 3 % of rent x term). (Reviewer R19; builder B15, B)"
  | _ => .unknown

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .same "No PIT before 2028 (RD 56/2025); RD 52/2023 arts 52, 70, 116: 7.5 % wage collection plus 0.5 % job security; annual-settlement classes capped under R/2023/7 art. 9. R/2026/12 changes art. 61(1) pension eligibility, not contribution collection",
    families := familyYear,
    absent := [],
    notes := ["Oman 2026: kernel 2.10.0 dated model; family statuses in OmGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => OmGlobal.businessVat2026Notes g ++
      if g.purchases.any (fun p => p.kind.isRealEstate) then
        ["registration fee charged to the buyer (the regulation names no payer); transfers to own companies (flat OMR 40 from MD 2026/36), funds and Islamic-bank sales not distinguished: 3 % applied"] else [] }

/-- Income tax on an establishment owned by a natural person (2 Dec 2026). Income Tax Law (Royal Decree 28/2009,
held text) art. 1(27): «المؤسسة: المؤسسة الفردية التي يملكها شخص طبيعي بمفرده وتمارس في عمان نشاطا تجاريا أو صناعيا
أو مهنيا على وجه الاستقلال»; art. 112 as replaced by Royal Decree 9/2017: «بتطبيق معدل (١٥٪) خمسة عشر بالمائة من
الدخل الخاضع للضريبة لأي مؤسسة أو شركة عمانية أو منشأة مستقرة». `selfEmployment` is the taxable income of the owner's
establishment. The small-establishment regime of art. 159 bis (15) (3 %, or exempt, on the Regulations' criteria) is
not applied: the criteria are not stated on a household. -/
def establishmentTax (profit : Int) : Int := divR .down (1500 * pos profit) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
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

/-- Universal Childhood Benefit (منفعة الطفولة), tax year 2026.

Official source verified:
- Social Protection Law (Royal Decree No. 52/2023, issued 19 July 2023, Official Gazette No. 1503 of 23 July 2023;
  in force 1 January 2024 per Decree Art. 6; Art. 37 unchanged for 2026 — RD 60/2025 OG 1604 amended only Decree Art. 6
  items (2), (3), (5)):
  - Official MJLA page (HTTP 200): `https://www.mjla.gov.om/laws/1/show/198`
  - Held official MJLA PDF: `global/R5/om/law/mjla_rd52_2023.pdf`
    (SHA-256 `e9a2ca778f4287622d6fc89ca4808fc03896266ab748fb200de83bae9b12bfc5`)
  - Held extracted text: `global/R5/om/law/mjla_rd52_2023.txt`
    (SHA-256 `3a133700a9569d31f514a7d4493c1936430e4a0d0ed6e08ddca492d7624bad52`)
- Executive Regulation (SPF Decision R/2023/7, 31 December 2023, OG 1526):
  `https://www.mjla.gov.om/decisions/1159/show/1830`

Operative text (RD 52/2023, Part II, Chapter 5):
- Article 37: «تستحق منفعة الطفولة بواقع (10) عشرة ريالات عمانية شهريا لكل طفل، وذلك إذا توافرت الشروط الآتية:
  1 - أن يكون الطفل عمانيا. 2 - ألا يكون الطفل قد بلغ (18) الثامنة عشرة من العمر. 3 - أن يكون مقيما في سلطنة عمان،
  وفقا لحكم المادة (8) من هذا القانون. وتبين اللائحة ضوابط صرف منفعة الطفولة.»
- Article 38: «يجوز الجمع بين منفعة الطفولة وكافة المنافع والمعاشات الأخرى فيما عدا منفعة الأشخاص ذوي الإعاقة،
  وفي حال استحقاق الطفل منفعة الأشخاص ذوي الإعاقة تصرف الأعلى بينهما.»

Year in force: 2026 (OMR 10/month = OMR 120/year per eligible child; non-means-tested; in force since 1 Jan 2024,
applied here to the 2026 key while leaving the released 2025 model untouched).

Conditions (RD 52/2023 Arts. 37-38):
1. Child is Omani (Art. 37(1)): modelled via `nationalityOm g == "national"` (input flag `nationality`,
   default `"national"`, matching `OmTax.nationality` / `OmGlobal.nationalityOm`).
2. Child has not reached age 18 (Art. 37(2)): modelled via `g.household.childrenUnder 18` (`age < 18`).
3. Child is resident in Oman per Art. 8 (Art. 37(3)): input flag (`resident: false` or `nonResident: true`
   excludes; default resident when unstated, matching existing OM household defaults).
4. Non-accumulation with Persons with Disabilities Benefit (Art. 38): not modelled (no child disability flag
   or disability benefit in `HouseholdLine`).
5. Company-only entity: excluded (`g.companyOnly` yields `[]` in `withBenefits`). -/
def childhoodBenefitAnnualPerChild26 : Int := 120

def boolFieldOm (g : CanonGlobal) (k : String) : Option Bool :=
  match g.raw.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => g.household.bool? k

def isResidentOm (g : CanonGlobal) : Bool :=
  match boolFieldOm g "nonResident", boolFieldOm g "resident" with
  | some true, _ => false
  | _, some false => false
  | _, _ => true

def childhoodBenefitAmount26 (g : CanonGlobal) : Option Int :=
  if g.companyOnly || nationalityOm g != "national" || !isResidentOm g then none
  else
    let n : Int := Int.ofNat (g.household.childrenUnder 18)
    if n ≤ 0 then none else some (n * childhoodBenefitAnnualPerChild26)

def childhoodBenefitRule26 : BenefitRule :=
  { name := "Childhood Benefit (منفعة الطفولة)",
    statute := "Social Protection Law (RD 52/2023) art. 37: OMR 10/month (OMR 120/year) per resident Omani child under age 18; non-means-tested",
    amount := childhoodBenefitAmount26 }

def model : GlobalModel :=
  ({ OmGlobal.model.forYear plan with
    families := (OmGlobal.model.forYear plan).families ++ [establishmentFamily26],
    unsupported := fun args g => (OmGlobal.model.forYear plan).unsupported args g ++ establishmentNotes26 g }).withBenefits
    [childhoodBenefitRule26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (OmGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

/-- OM 6: a home bought for OMR 100 000 pays 3 000 registration fee in 2026 as in 2025. -/
def regCase : CanonGlobal := { id := "t", household := { id := "t" }, purchases := [{ kind := .home, price := 100000 }] }
def regDues (m : GlobalModel) : List Int :=
  ((m.families.filter ((·.id == some OmGlobal.FamilyIds.fam4400))).flatMap fun f => f.run [] regCase []).map (·.due)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regDues model == [3000]
#guard regDues OmGlobal.model == [3000]

-- Childhood Benefit (RD 52/2023 art. 37) checks: 2026 vs 2025, boundaries, nationality, residency, company, spouse swap
def childCase26 (w : Int) (ages : List Nat) (raw : Lean.Json := Lean.Json.mkObj []) : CanonGlobal :=
  let h : HouseholdLine :=
    { id := "t", year := 2026, adults := [{ age := 35, wages := w }],
      children := ages.map fun a => { age := a }, raw := raw }
  { id := "t", year := 2026, household := h, raw := raw }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (childCase26 18000 [])).benefits == 0
#guard (let o := model.computeGlobal [] (childCase26 18000 []); o.net o.gross) == 16560
#guard (model.computeGlobal [] (childCase26 18000 [4, 8, 12])).benefits == 360
#guard (let o := model.computeGlobal [] (childCase26 18000 [4, 8, 12]); o.net o.gross) == 16920
-- 2025 base model untouched
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (OmGlobal.model.computeGlobal [] (childCase26 18000 [4, 8, 12])).benefits == 0
#guard (let o := OmGlobal.model.computeGlobal [] (childCase26 18000 [4, 8, 12]); o.net o.gross) == 16560
-- age boundary: 17 eligible, 18 ineligible
#guard (model.computeGlobal [] (childCase26 18000 [17])).benefits == 120
#guard (model.computeGlobal [] (childCase26 18000 [18])).benefits == 0
#guard (model.computeGlobal [] (childCase26 18000 [10, 18])).benefits == 120
-- nationality & residency guards
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] (childCase26 18000 [4, 8, 12] (Lean.Json.mkObj [("nationality", Lean.Json.str "expatriate")]))).benefits == 0
#guard (model.computeGlobal [] (childCase26 18000 [4, 8, 12] (Lean.Json.mkObj [("nationality", Lean.Json.str "gcc")]))).benefits == 0
#guard (model.computeGlobal [] (childCase26 18000 [4, 8, 12] (Lean.Json.mkObj [("resident", Lean.Json.bool false)]))).benefits == 0
#guard (model.computeGlobal [] (childCase26 18000 [4, 8, 12] (Lean.Json.mkObj [("nonResident", Lean.Json.bool true)]))).benefits == 0
-- company-only excluded
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] { childCase26 0 [4, 8] with entity := .company }).benefits == 0
-- married couple spouse-swap invariance
def coupleA26 : CanonGlobal :=
  let h : HouseholdLine :=
    { id := "t", year := 2026, married := true,
      adults := [{ age := 35, wages := 18000 }, { age := 33, wages := 12000 }],
      children := [{ age := 4 }, { age := 8 }, { age := 12 }],
      raw := Lean.Json.mkObj [] }
  { id := "t", year := 2026, household := h, raw := Lean.Json.mkObj [] }
def coupleB26 : CanonGlobal :=
  let h : HouseholdLine :=
    { id := "t", year := 2026, married := true,
      adults := [{ age := 33, wages := 12000 }, { age := 35, wages := 18000 }],
      children := [{ age := 4 }, { age := 8 }, { age := 12 }],
      raw := Lean.Json.mkObj [] }
  { id := "t", year := 2026, household := h, raw := Lean.Json.mkObj [] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (model.computeGlobal [] coupleA26).benefits == 360
#guard (model.computeGlobal [] coupleB26).benefits == 360
#guard (let oa := model.computeGlobal [] coupleA26; let ob := model.computeGlobal [] coupleB26; oa.net oa.gross == ob.net ob.gross)

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard OmGlobal.model.families.all fun f => (f.name == "4400 رسوم تسجيل التصرفات العقارية") == (f.id == some OmGlobal.FamilyIds.fam4400)
#guard model.families.all fun f => (f.name == "4400 رسوم تسجيل التصرفات العقارية") == (f.id == some OmGlobal.FamilyIds.fam4400)
end OmGlobal.Y2026

namespace OmGlobal
open TaxKernel TaxKernel.Global

/-- Oman with its tax years: 2025 (the released model, unchanged) and 2026. -/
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

end OmGlobal

-- B6 statute tests: begin (rials, 2026; expected values by arithmetic from the anchored amount (OmGlobal/Anchors.lean) and the quoted provision; not the model's output)
/- Social Protection Law (RD 52/2023) art. 37: 10 rials a month (120 a year) for each resident Omani child under 18.
   children 3 and 10: 240; one child of 17 and one of 18: 120; non-resident household: none. -/
-- provenance: statute (RD 52/2023 art. 37, via anchor anchor_OmGlobal_Y2026_childhoodBenefitAnnualPerChild26)
#guard OmGlobal.Y2026.childhoodBenefitAmount26 { id := "o", year := 2026, household := { id := "o", children := [{ age := 3 }, { age := 10 }] } } == some 240
#guard OmGlobal.Y2026.childhoodBenefitAmount26 { id := "o", year := 2026, household := { id := "o", children := [{ age := 17 }, { age := 18 }] } } == some 120
#guard OmGlobal.Y2026.childhoodBenefitAmount26 { id := "o", year := 2026, household := { id := "o", children := [{ age := 3 }] }, raw := Lean.Json.mkObj [("nonResident", true)] } == none
-- B6 statute tests: end
