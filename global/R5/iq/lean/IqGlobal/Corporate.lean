import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Iraq 2025 & 2026: income tax on companies (1200)

Sources:
* Income Tax Law No. 113 of 1982 as amended (`law/itl113.html.txt`, `owners/IQ/law/iq_itl113_1982_gct.pdf`):
  - art. 13(2) ج-هـ: limited liability, private joint-stock and mixed joint-stock companies «بنسبة ثابتة مقدارها 15%» (confirmed for 2026 in GCT Assessment Year 2026 Guidelines `owners/IQ/law/gct_guidelines_2026.pdf`, p. 9);
  - art. 2(2), art. 15(1): «بشرط أن لا تكون حصة الربح بالرغم مما جاء في هذه المادة دخلا خاضعا للضريبة إذا كانت أية شركة قد نزلت أو يحق لها تنزيل الضريبة منها بموجب المادة الخامسة عشرة من هذا القانون» — domestic dividends paid by Iraqi-registered companies out of taxed profits are 100 % excluded from taxable income (any stake), whereas foreign dividends (`foreignDividendsReceived`) remain taxable under arts. 2(2), 5(1), 15(1);
  - art. 8(1): «الفوائد المدفوعة لإقتراض مبالغ تستثمر لإنتاج الدخل أو زيادته» — interest on borrowings invested to produce or increase income is deductible (no thin-capitalisation or EBITDA ratio cap);
  - art. 11(1)-(2): «لا يسمح بتنزيل اكثر من نصف الدخل الخاضع للضريبة في كل سنة من السنين الخمس» — losses carried forward up to 5 consecutive years, offset capped at 50 % of taxable income per year from the same source;
  - art. 19(1)(a): 15 % withholding tax on interest due to a non-resident (banks exempt); art. 21(5): 0 % on taxed-profit dividends.
* Foreign Contract Tax Instructions No. 2 of 2008 (*Al-Waqai' Al-Iraqiyya* 4094, `owners/IQ/law/iq_instr2_2008_foreign_contracts.pdf`).
-/

namespace IqGlobal
open TaxKernel TaxKernel.Global R5Common

/-- ITL 113/1982 art. 13(2) (15 % flat CIT); art. 11(1) loss carry-forward offset capped at 50 % of taxable profit. -/
def it : CorpRegime := { name := "ضريبة الدخل (الشركات)", sched := Schedule.flat 1500, lossFull := 0, lossExcessBp := 5000 }

-- provenance: property (well-formedness of the parameter record)
theorem it_valid : TaxKernel.Global.CorpRegime.wf it = true := by decide

def foreignDivOf (g : CanonGlobal) : Int :=
  pos (TaxKernel.K.«foreignDividendsReceived».int (g.raw.getObjValD TaxKernel.K.«company».name) 0)

def adjDomDiv (g : CanonGlobal) : Company :=
  let domDiv := pos (g.company.dividendsReceived - foreignDivOf g)
  if domDiv == 0 then g.company else { g.company with exemptIncome := g.company.exemptIncome + domDiv }

/-- ITL 113/1982 art. 19(1)(a): tax at 15 % on interest due to a person outside Iraq (banks exempt); art. 2(2): a dividend
share is not taxable income where the company has deducted the tax under art. 15 (also art. 21(5)). -/
def iqWht : Wht :=
  { name := "ضريبة الاستقطاع",
    rules := [{ kind := .interest, rateBp := 1500, statute := "ITL 113/1982 art. 19(1)(a) (15 %)" },
              WhtRule.zero .dividend "ITL 113/1982 art. 2(2), 21(5): dividends paid out of taxed income are not taxable"] }

-- provenance: property (well-formedness of the parameter record)
theorem iqWht_valid : TaxKernel.Global.Wht.wf iqWht = true := by decide

def corporate : Family :=
  { name := "1200 ضريبة الدخل", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := adjDomDiv g
      [it.citCharge co "ITL 113/1982 arts. 2(2), 8(1), 11(1) (50 % loss cap), 13(2) (15 %), 15(1) (domestic taxed-profit dividends excluded)"]
        ++ iqWht.charges g.company }

def corporateUnsupported (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.lossesForward > 0 then
    ["1200 losses brought forward: ITL 113/1982 art. 11(1)-(2) 50 % annual cap applied; 5-year window and same-source requirement assumed met on `lossesForward`"] else [])
  ++ (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .royalty || p.kind == .services) then
    ["royalties and services paid abroad: ITL 113/1982 art. 21 and Foreign Contract Instructions 2/2008 arts. 2 Third, 4 First (a) (offshore supply/services outside Iraq exempt; onshore Iraqi contract payments subject to variable retention deposits set annually by GCT pending net-profit assessment, not a fixed final WHT rate)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard it.citTax { profit := 1000000 } == 150000
#guard it.citTax { profit := 1000000, lossesForward := 800000 } == 75000
#guard iqWht.amount { kind := .interest, amount := 100000 } == 15000

end IqGlobal

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/itl113.html: "ر وذلك بالأضافة الى الأعفاءات من الضريبة الممنوحة له في اقسام اخرى من هذه المادة. 6- 0% على المبالغ التي تتجاوز (500) الف د.ع وحتى مليون د.ع. – بنسبة 15% على المبالغ التي تتجاوز مليون د.ع. ج", quoted): 15 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 150,000 / 1,500,000
#guard IqGlobal.it.citTax { profit := 1000000, turnover := 0 } == 150000
#guard IqGlobal.it.citTax { profit := 10000000, turnover := 0 } == 1500000
-- B3 statute tests: end
