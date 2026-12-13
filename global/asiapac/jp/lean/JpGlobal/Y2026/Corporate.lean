import JpGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import JpGlobal.FamilyIds

/-!
# Japan 2026: 1200 法人税, 地方法人税 and the new 防衛特別法人税

Sources: `y2026/research/jp.json` (e-Gov texts as of 2025-07-01 and 2026-07-01).
* **法人税法 66**, **租税特別措置法 42の3の2**: identical on both dates (23.2 %; 15 % on the first 8 m yen for an SME).
* **地方法人税法 10**: identical (10.3 %).
* **防衛特別法人税** (我が国の防衛力の抜本的な強化等のために必要な財源の確保に関する特別措置法 13, 14 as inserted by
  令和7年法律第13号): 4 % of the 課税標準法人税額 = 基準法人税額 less a basic deduction of 5,000,000 yen a year, for
  課税事業年度 beginning on or after 2026-04-01. The company of a 2026 line is taken to have the usual April-March
  business year (FY 2026 = April 2026 - March 2027); a calendar-year company pays it only from 2027 (noted).
  Base and tax truncated as 国税 (国税通則法 118 (1), 119 (1)).
* **Withholding on payments to non-residents** (所得税法 161, 212, 213; 復興財源確保法 28): identical in the e-Gov texts as of
  2025-07-01 and 2026-11-22 (research reviewer H errata, A): the 2025 `wht` charged as in 2025, its statute citing 2026
  (builder 4).
-/

namespace JpGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global JpGlobal.Corporate

-- Y2026: 防衛特別法人税, 4 % of (基準法人税額 − 5,000,000) (防衛財源確保法 13, 14; 令和7年法律第13号)
def defenceTax (co : Company) : Int :=
  (Rule.downTo 100).apply (divR .down (400 * base1000 (pos (citTaxJ co - 5000000))) BP)

def defenceCharge (co : Company) : Charge :=
  charge .cit "防衛特別法人税 (defence special corporation tax)" (citTaxJ co) (fun x => base1000 (pos (x - 5000000)))
    (fun _ => defenceTax co)
    (statute := "防衛財源確保法 13, 14 (令和7年法律第13号): 4 % of 基準法人税額 less 5,000,000 yen, 課税事業年度 from 2026-04-01; 国税通則法 118 (1), 119 (1)")

/-- 中小企業者等の賃上げ促進税制 (2 Dec 2026). 租税特別措置法 42条の12の5 第2項 (e-Gov text as of 2026-07-01, read
2 Dec 2026): a blue-return 中小企業者等 whose 雇用者給与等支給額 exceeds its 比較雇用者給与等支給額 by «百分の一・五以上»
deducts from the 調整前法人税額 the increase times «百分の十五», plus «百分の十五» where the increase is «百分の二・五以上»
and plus «百分の五» with a 次世代育成支援 or 女性活躍推進 certification, limited to «百分の二十» of the 調整前法人税額.
Inputs: `company.payThisYear` and `company.payLastYear` (pay to domestic employees, this business year and the
one before; both must be positive: with a prior-year figure of 0 the test is not met, 国税庁 No. 5927-2), and
`company.jpChildcareOrWomenCertified` for the 5 points. The company is taken to file a blue return and is a
中小企業者等 exactly where this model gives it the 中小法人 rate. The credit also lowers the bases that follow the
corporation tax (地方法人税, 防衛特別法人税, 法人住民税 法人税割). Not modelled: the five-year carry-forward of the excess
(第3項), the 10 points for training costs (business years beginning before 2026-04-01 only), the deduction of
employment subsidies from both pay totals, and the credit of 第1項 for other companies. -/
def wageCredit (g : CanonGlobal) : Int :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let now := TaxKernel.K.«payThisYear».int j
  let last := TaxKernel.K.«payLastYear».int j
  let co := g.company
  if now ≤ 0 || last ≤ 0 || now ≤ last then 0 else
  if !co.flags.contains "sme" || co.flags.contains "nationalSmallExcluded" then
    -- 第1項 (Act No. 12 of 2026), 特定法人: 2,000 or fewer regular employees (10,000 with the companies it controls);
    -- continuing-employee pay up 4 % or more: 10 % of the rise in total pay, 15 % from 5 %, 25 % from 6 %, + 5 %
    -- certified; at most 20 % of the tax; business years beginning 1 April 2026 to 31 March 2027. Larger companies:
    -- no credit (the general measure is repealed). `continuingPayThisYear` / `continuingPayLastYear` when given,
    -- else the total pay figures; `regularEmployees` (else `employees`), `controlledCompaniesEmployees`; a company
    -- with capital of 1,000,000,000 yen or more and 1,000 or more employees needs `multiStakeholderPublished`.
    let start := measureStart g
    let emp := TaxKernel.K.«regularEmployees».int j (TaxKernel.K.«employees».int j (-1))
    let cap := TaxKernel.K.«paidUpCapital».int j (TaxKernel.K.«capital».int j 0)
    let cNow := TaxKernel.K.«continuingPayThisYear».int j now
    let cLast := TaxKernel.K.«continuingPayLastYear».int j last
    if start < 20260401 || start > 20270331 || emp < 0 || emp > 2000
        || emp + pos (TaxKernel.K.«controlledCompaniesEmployees».int j) > 10000 || cLast ≤ 0 then 0 else
    if cap ≥ 1000000000 && emp ≥ 1000 && !TaxKernel.K.«multiStakeholderPublished».bool j then 0 else
    let r1 : Int := if cNow * 100 ≥ cLast * 106 then 25 else if cNow * 100 ≥ cLast * 105 then 15 else if cNow * 100 ≥ cLast * 104 then 10 else 0
    if r1 == 0 then 0 else
    let rate1 := r1 + (if TaxKernel.K.«jpChildcareOrWomenCertified».bool j then 5 else 0)
    min (divR .down (rate1 * (now - last)) 100) (divR .down (20 * citTaxJ co) 100)
  else
  let inc := now - last
  if 1000 * inc < 15 * last then 0 else
  let rate : Int := (if 1000 * inc ≥ 25 * last then 30 else 15) + (if TaxKernel.K.«jpChildcareOrWomenCertified».bool j then 5 else 0)
  min (divR .down (rate * inc) 100) (divR .down (20 * citTaxJ co) 100)

/-- The wage-increase credit and the research credit of 租税特別措置法 42条の4 (`JpGlobal.Corporate.rdCredit`:
`company.rdSpend`, `rdEntrustedAbroad` at 70 %, `rdComparison`, `averageSales`), together at most the tax. -/
def creditsTotal (g : CanonGlobal) : Int :=
  let t := citTaxJ g.company
  min t (wageCredit g + rdCredit g t)

def citChargeWithCredit (co : Company) (c : Int) : Charge :=
  let ch := citChargeJ co
  { ch with credit := c, due := ch.gross - c,
            statute := ch.statute ++ "; 租税特別措置法 42条の12の5 第2項: wage-increase credit of 15 % (30 % from a 2.5 % rise, +5 % certified) of the rise in pay, limited to 20 % of the tax; 第1項 (特定法人, 2,000 or fewer employees): 10 / 15 / 25 % from a 4 / 5 / 6 % rise of continuing-employee pay; 42条の4: research credit, research entrusted abroad at 70 %" }

/-- A levy on the corporation tax, recomputed on the tax after the credit. -/
def reTax (ch : Charge) (n rate : Int) : Charge :=
  charge ch.oecd ch.tax n base1000 (fun x => (Rule.downTo 100).apply (divR .down (rate * x) BP)) (level := ch.level) (statute := ch.statute)

def wageCreditNotes (g : CanonGlobal) : List String :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity == .company && TaxKernel.K.«payThisYear».int j > 0 && wageCredit g == 0 then
    ["1200 賃上げ促進税制 (租税特別措置法 42条の12の5): no credit computed (needs payLastYear > 0 and a rise of 1.5 % or more; only the 中小企業者等 credit of 第2項 is modelled)"] else []

/-- DefenceFinancialResourcesAct11,13(3)(1),13(8)-(9),14 (2026-04-01 revision):
ordinary non-group years begin on/after2026-04-01; JPY5m annual deduction is
prorated by the supplied statutory calendar-month count (partial month counts one).
The declared group branch retains the existing baseline, not group-law validation.
Invalid dates retain the existing April-start fallback rather than removing tax. -/
def defenceChargeFor (g : CanonGlobal) : Charge :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«groupConsolidated».bool j then defenceCharge g.company else
  let start := businessYearStart g
  let active := start == 0 || start >= 20260401
  let months := min 12 (max 1 (TaxKernel.K.«accountingPeriodMonths».int j 12))
  let deduction := 5000000 * months / 12
  let reference := citTaxJ g.company - creditsTotal g
  let taxable := if active then base1000 (pos (reference - deduction)) else 0
  charge .cit "防衛特別法人税 (defence special corporation tax)" reference (fun _ => taxable)
    (fun _ => (Rule.downTo 100).apply (divR .down (400 * taxable) BP))
    (statute := "防衛財源確保法 11,13(3)(1),(8)-(9),14 (e-Gov 2026-04-01 revision): ordinary non-group business years starting from2026-04-01; 4 % of 基準法人税額 less5,000,000yen × statutory calendar months/12; 国税通則法118(1),119(1)")

def whtEvidence26 : String :=
  "; 2026: unchanged (e-Gov texts as of 2025-07-01 and 2026-11-22: 所得税法 161, 212, 213 and 復興財源確保法 28 identical; research reviewer H, A)"

/-- 法人住民税均等割 (per-capita levy), due whatever the result: 地方税法第52条 (道府県民税, standard rates by 資本金等の額:
10 million yen or less 20,000; to 100 million 50,000; to 1 billion 130,000; to 5 billion 540,000; above 800,000) and
第312条 (市町村民税, by 資本金等の額 and 従業者数 in the municipality, 50 or fewer / more: 10 million or less 50,000 /
120,000; to 100 million 130,000 / 150,000; to 1 billion 160,000 / 400,000; above 410,000, with more than 50 employees to
5 billion 1,750,000 and above 3,000,000), e-Gov text read 3 Dec 2026. Standard rates (標準税率); an ordinance may raise
them to 1.2 times. `company.employees` is read as the employees in one municipality. -/
def kintoPref (cap : Int) : Int :=
  if cap ≤ 10000000 then 20000 else if cap ≤ 100000000 then 50000 else if cap ≤ 1000000000 then 130000
  else if cap ≤ 5000000000 then 540000 else 800000

def kintoMuni (cap emp : Int) : Int :=
  let big := emp > 50
  if cap ≤ 10000000 then (if big then 120000 else 50000)
  else if cap ≤ 100000000 then (if big then 150000 else 130000)
  else if cap ≤ 1000000000 then (if big then 400000 else 160000)
  else if !big then 410000 else if cap ≤ 5000000000 then 1750000 else 3000000

def kintoCharges (g : CanonGlobal) : List Charge :=
  let cap := shihonkintou g
  let emp : Int := g.company.employees
  [flatCharge .cit "道府県民税 均等割 (corporate per-capita levy)" (kintoPref cap) (level := .local) (base := cap)
     (statute := "地方税法第52条 (standard rate by 資本金等の額)"),
   flatCharge .cit "市町村民税 均等割 (corporate per-capita levy)" (kintoMuni cap emp) (level := .local) (base := cap)
     (statute := "地方税法第312条 (standard rate by 資本金等の額 and 従業者数)")]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard kintoPref 15000000 + kintoMuni 15000000 25 == 180000

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some JpGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       let enterpriseCo := enterpriseFacts g
       kintoCharges g ++ (paymentWithholding g).map (fun ch => { ch with statute := ch.statute ++ whtEvidence26 })
       -- f29 correction (2026-11-26): the 2025 enterprise tax (ot5) was not on the 2026 key. 地方税法 72条の24の7 第1項
       -- and 特別法人事業税法 7条 as returned by the e-Gov API on 2026-11-26 (the text in force in 2026) carry the same rates
       -- as the 2025 family (3.5 / 5.3 / 7 % and 37 %; size-based 1.0 % and 260 %): the 2025 charges are used.
       ++ (let c := creditsTotal g; let n := citTaxJ g.company - c; [if c == 0 then citChargeJ g.company else citChargeWithCredit g.company c, if c == 0 then localCorp g.company else reTax (localCorp g.company) n 1030, defenceChargeFor g, jigyozeiCharge enterpriseCo, tokubetsuJigyozeiCharge enterpriseCo, if c == 0 then prefecturalInhabitants g.company else reTax (prefecturalInhabitants g.company) n 100, if c == 0 then municipalInhabitants g.company else reTax (municipalInhabitants g.company) n 600]) ++ gaikeiCharges g enterpriseCo }]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  JpGlobal.Corporate.unsupported args g
  ++ wageCreditNotes g
  ++ (if g.entity == .company then ["1200 防衛特別法人税: company.businessYearStart overrides the April-start convention; invalid dates retain that fallback. accountingPeriodMonths must be the statutory calendar-month count, counting any partial month as one (default12). The dated/prorated rule is conditional on ordinary non-group status and the existing corporation-tax reference; declared groupConsolidated retains an unvalidated baseline. Group-parent commencement/allocation, retained-earnings additions, special credits, foreign PE classification and refund/history cases are not computed."] else [])

-- profit 1 000 000 000 yen: 法人税 232 000 000; 防衛特別法人税 4 % × 227 000 000 = 9 080 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard defenceTax { profit := 1000000000 } == 9080000
-- 法人税 of 5 000 000 or less: none
#guard defenceTax { profit := 20000000 } == 0

-- non-resident withholding as in 2025: 20.42 % (20 % + 2.1 % of it) on 10 000 of interest or royalties
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wht.amount { kind := .interest, amount := 10000 } == 2042
#guard wht.amount { kind := .royalty, amount := 10000 } == 2042

end JpGlobal.Y2026.Corporate
