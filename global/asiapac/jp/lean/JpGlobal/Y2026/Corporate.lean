import JpGlobal.Corporate

/-!
# Japan 2026: 1200 法人税, 地方法人税 and the new 防衛特別法人税

Sources: (e-Gov texts as of 2025-07-01 and 2026-07-01).
* **法人税法 66**, **租税特別措置法 42の3の2**: identical on both dates (23.2 %; 15 % on the first 8 m yen for an SME).
* **地方法人税法 10**: identical (10.3 %).
* **防衛特別法人税** (我が国の防衛力の抜本的な強化等のために必要な財源の確保に関する特別措置法 13, 14 as inserted by
  令和7年法律第13号): 4 % of the 課税標準法人税額 = 基準法人税額 less a basic deduction of 5,000,000 yen a year, for
  課税事業年度 beginning on or after 2026-04-01. The company of a 2026 line is taken to have the usual April-March
  business year (FY 2026 = April 2026 - March 2027); a calendar-year company pays it only from 2027 (noted).
  Base and tax truncated as 国税 (国税通則法 118 (1), 119 (1)).
* **Withholding on payments to non-residents** (所得税法 161, 212, 213; 復興財源確保法 28): identical in the e-Gov texts as of
  2025-07-01 and 2026-11-22: the 2025 `wht` charged as in 2025, its statute citing 2026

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

/-- DefenceFinancialResourcesAct11,13(3)(1),13(8)-(9),14 (2026-04-01 revision):
ordinary non-group years begin on/after2026-04-01; JPY5m annual deduction is
prorated by the supplied statutory calendar-month count (partial month counts one).
The declared group branch retains the existing baseline, not group-law validation.
Invalid dates retain the existing April-start fallback rather than removing tax. -/
def defenceChargeFor (g : CanonGlobal) : Charge :=
  let j := g.raw.getObjValD "company"
  if boolField j "groupConsolidated" then defenceCharge g.company else
  let start := businessYearStart g
  let active := start == 0 || start >= 20260401
  let months := min 12 (max 1 (intField j "accountingPeriodMonths" 12))
  let deduction := 5000000 * months / 12
  let reference := citTaxJ g.company
  let taxable := if active then base1000 (pos (reference - deduction)) else 0
  charge .cit "防衛特別法人税 (defence special corporation tax)" reference (fun _ => taxable)
    (fun _ => (Rule.downTo 100).apply (divR .down (400 * taxable) BP))
    (statute := "防衛財源確保法 11,13(3)(1),(8)-(9),14 (e-Gov 2026-04-01 revision): ordinary non-group business years starting from2026-04-01; 4 % of 基準法人税額 less5,000,000yen × statutory calendar months/12; 国税通則法118(1),119(1)")

def whtEvidence26 : String :=
  "; 2026: unchanged (e-Gov texts as of 2025-07-01 and 2026-11-22: 所得税法 161, 212, 213 and 復興財源確保法 28 identical)"

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       let enterpriseCo := enterpriseFacts g
       (paymentWithholding g).map (fun ch => { ch with statute := ch.statute ++ whtEvidence26 })
       -- f29 correction (2026-11-26): the 2025 enterprise tax (ot5) was not on the 2026 key. 地方税法 72条の24の7 第1項
       -- and 特別法人事業税法 7条 as returned by the e-Gov API on 2026-11-26 (the text in force in 2026) carry the same rates
       -- as the 2025 family (3.5 / 5.3 / 7 % and 37 %; size-based 1.0 % and 260 %): the 2025 charges are used.
       ++ [citChargeJ g.company, localCorp g.company, defenceChargeFor g, jigyozeiCharge enterpriseCo, tokubetsuJigyozeiCharge enterpriseCo, prefecturalInhabitants g.company, municipalInhabitants g.company] ++ gaikeiCharges g enterpriseCo }]

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  JpGlobal.Corporate.unsupported args g
  ++ (if g.entity == .company then ["1200 防衛特別法人税: company.businessYearStart overrides the April-start convention; invalid dates retain that fallback. accountingPeriodMonths must be the statutory calendar-month count, counting any partial month as one (default12). The dated/prorated rule is conditional on ordinary non-group status and the existing corporation-tax reference; declared groupConsolidated retains an unvalidated baseline. Group-parent commencement/allocation, retained-earnings additions, special credits, foreign PE classification and refund/history cases are not computed."] else [])

-- profit 1 000 000 000 yen: 法人税 232 000 000; 防衛特別法人税 4 % × 227 000 000 = 9 080 000
#guard defenceTax { profit := 1000000000 } == 9080000
-- 法人税 of 5 000 000 or less: none
#guard defenceTax { profit := 20000000 } == 0

-- non-resident withholding as in 2025: 20.42 % (20 % + 2.1 % of it) on 10 000 of interest or royalties
#guard wht.amount { kind := .interest, amount := 10000 } == 2042
#guard wht.amount { kind := .royalty, amount := 10000 } == 2042

end JpGlobal.Y2026.Corporate
