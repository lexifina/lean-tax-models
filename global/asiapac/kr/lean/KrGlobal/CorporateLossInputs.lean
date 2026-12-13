import KrGlobal.Y2026.Corporate
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import KrGlobal.FamilyIds
import KrGlobal.ChargeIds

/-! # Corporate losses brought forward, 2025 and 2026

법인세법 제13조(1): "각 사업연도 소득의 100분의 80", with
"중소기업 ... 회생계획을 이행 중인 기업 등 대통령령으로 정하는 법인의 경우는 100분의 100".
Both dated acts: global/owners/KR/sources/corporate_loss_act_2025.json and _2026.json.
The separately fetched in-force decree art.10 lists the qualifying categories; see
corporate_decree_articles_2025.json and _2026.json. 지방세법 제103조의19(1):
"법인세의 과세표준 ... 과 동일한 금액" (both years, corporate_loss_local_*.json).

`company.lossesForward` supplies the qualified, previously unused loss balance:
art.13(1)(1) dates and filing/determination requirements, art.14(3) and decree10(2)-(5).
`company.krFullLossOffset` declares qualification for the year's art.13 full-offset
category, including every condition of the applicable SME or decree10 category.
No company is classified from its turnover or profit alone.
Optional positive `company.krLossLimitIncome` supplies art.14 annual income before art.13's
subsequent non-taxable-income/deduction steps. Absent: the existing adjusted charge
base is used as annual income, as in the country model's ordinary-income profile.
Loss vintages, return records and statutory classification are supplied facts,
not independently determined. No loss carryback or balance across years is computed.

The wrapper uses the already adjusted corporate family's base, after existing
participation and company-concept adjustments; it does not reconstruct raw profit.
It reuses the year's existing tax schedules, retains credits and local base differences,
and touches only the national and local ordinary corporate-income charges.
-/
namespace KrGlobal.CorporateLossInputs
open TaxKernel TaxKernel.Global Lean

def coRaw (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name

def national (cs : List Charge) : Option Charge :=
  cs.find? fun c => c.tax == Corporate.cit.name && c.level == .central && c.bearer == .entity

def taxBase (g : CanonGlobal) (n : Charge) : Int :=
  let co := coRaw g
  let stated := TaxKernel.K.«krLossLimitIncome».int co
  let income := if 0 < stated then stated else n.base
  -- 법인세법 제13조 제1항 제1호 (2025 lsiSeq=267551 sha256 39b9ef1b..., 2026 lsiSeq=280349 sha256 e9c7db86...):
  -- 중소기업(entityKind="smallCompany")·회생기업 등은 각 사업연도 소득의 100분의 100, 일반법인은 100분의 80 한도
  let share := if TaxKernel.K.«krFullLossOffset».bool co || TaxKernel.K.«entityKind».str co == "smallCompany" || TaxKernel.K.«entityKind».str g.raw == "smallCompany" then 10000 else 8000
  pos (n.base - min (pos g.company.lossesForward) (divR .down (pos income * share) BP))

def grossNational (year : Nat) (b : Int) : Int :=
  (if year == 2026 then Y2026.Corporate.cit else Corporate.cit).sched.tax {} b

def grossLocal (year : Nat) (b : Int) : Int :=
  ((if year == 2026 then Y2026.Corporate.localIncome else Corporate.localIncome)
    { profit := b }).gross

def revise (g : CanonGlobal) (n : Charge) (b : Int) (c : Charge) : Charge :=
  let isNational := c.tax == Corporate.cit.name && c.level == .central
  let isLocal := c.isId KrGlobal.ChargeIds.localIncomeTax && c.level == .local
  if !(isNational || isLocal) || c.bearer != .entity then c else
  let localBase := pos (b - pos (n.relieved - c.base))
  let rb := if isNational then b else localBase
  let gross := if isNational then grossNational g.year rb else grossLocal g.year rb
  let credit := appliedCredit false c.credit gross
  { c with
    base := (if isNational then c.base else rb),
    relieved := rb,
    gross := gross,
    credit := credit,
    due := gross - credit,
    statute := c.statute ++ "; 법인세법 제13조 제1항ㆍ제14조 제3항, 시행령 제10조; 지방세법 제103조의19 제1항; qualified loss balance, ordinary 80 % / declared qualifying category 100 %" }

def adjust (g : CanonGlobal) (cs : List Charge) : List Charge :=
  if g.entity != .company || !(g.year == 2025 || g.year == 2026) || g.company.lossesForward <= 0 then cs else
  match national cs with
  | none => cs
  | some n =>
    let b := taxBase g n
    if b == n.relieved then cs else cs.map (revise g n b)

def wrapFamily (f : Family) : Family :=
  if f.id != some KrGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding then f else
    { f with run := fun args g previous => adjust g (f.run args g previous) }

def wrap (m : GlobalModel) : GlobalModel := { m with families := m.families.map wrapFamily }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.CorporateLossInputs
