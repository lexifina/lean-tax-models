import TaxKernel.Global
import R5Common
import TaxKernel.WellFormed

/-!
# Oman 2025: income tax on companies (1200) and withholding on payments to foreign persons

Income Tax Law (Royal Decree 28/2009; Qanoon.om text `law/om_itl.html`) as amended by Royal Decree 9/2017 (Qanoon.om
as archived 2026-04-21, `law/om_rd2017009.html`, ARCHIVE_INDEX.tsv; art. 112 and 159 bis (15) apply from the tax
year beginning 1 January 2017, RD art. 2(3)):
* art. 112 (RD 9/2017): "بتطبيق معدل (١٥٪) خمسة عشر بالمائة من الدخل الخاضع للضريبة لأي مؤسسة أو شركة عمانية أو منشأة
  مستقرة" (no exempt slice since 2017);
* art. 159 bis (15) (Part 5 bis, small establishments meeting the Regulations' criteria: company flag
  `smallEstablishment`): 3 % of taxable income; exempt when the owner manages it full-time or it employs at least two
  Omanis (flag `smallExempt`);
* art. 69-71: losses carried forward up to five years (the input `lossesForward` is taken as within the five years);
* art. 52 (with item 5 added by RD 9/2017: dividends or interest) and art. 113: 10 % of the gross amount paid to a
  foreign person for royalties, research and development, software and management fees. Dividends and interest:
  current Tax Authority tax-rate guidance lists interest at 10 %. CMA Circular 11/2022 and the official CMA statement
  of 11 January 2023 confirm suspension for share dividends and foreign-investor bond and sukuk returns; the flag
  `capitalMarketDebtIncome` states that every interest payment is in those capital-market categories. The full Royal
  directive is unpublished. Official sources read: https://tms.taxoman.gov.om/portal/documents/20126/1455220/income+tax+law+english.pdf ;
  https://fsa.gov.om/Home/SearchNews/1?newsId=9555&year=2023 ; https://fsa.gov.om/Home/SearchNews/1?newsId=9524&year=2023 .
-/

namespace OmGlobal
open TaxKernel TaxKernel.Global R5Common

def omRegime (co : Company) : CorpRegime :=
  { name := "ضريبة الدخل",
    sched := if co.flags.contains "smallEstablishment" then
      (if co.flags.contains "smallExempt" then Schedule.flat 0 else Schedule.flat 300) else Schedule.flat 1500 }

def omWht : Wht :=
  { name := "ضريبة الاستقطاع",
    rules := [{ kind := .royalty, rateBp := 1000, statute := "ITL art. 52(1)-(3), 113 (10 %)" },
              { kind := .services, rateBp := 1000, statute := "ITL art. 52(4) management fees, 113 (10 %)" },
              WhtRule.zero .dividend "ITL art. 52(5), 113; official CMA statement 11 Jan 2023 and Circular 11/2022: share-dividend collection suspended permanently; full Royal directive unpublished",
              { kind := .interest, rateBp := 1000, statute := "ITL art. 40, 52(5), 53, 113: ordinary non-resident interest, 10 % gross; bond and sukuk suspension requires capitalMarketDebtIncome" }] }

-- provenance: property (well-formedness of the parameter record)
theorem omWht_valid : TaxKernel.Global.Wht.wf omWht = true := by decide

/-- The flag states that all interest payments abroad are bond or sukuk returns to foreign investors. -/
def omWhtFor (co : Company) : Wht :=
  if co.flags.contains "capitalMarketDebtIncome" then
    { omWht with rules := omWht.rules.map (fun r => if r.kind == .interest then
      { r with rateBp := 0, statute := "ITL art. 52(5), 113; CMA Circular 11/2022 and official CMA statement 11 Jan 2023: foreign-investor bond and sukuk returns, collection suspended permanently; full Royal directive unpublished" }
      else r) }
  else omWht

def corporate : Family :=
  { name := "1200 ضريبة الدخل", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      [(omRegime g.company).citCharge g.company
        (if g.company.flags.contains "smallEstablishment" then "ITL art. 159 bis (15) (3 %; RD 9/2017)" else "ITL art. 112 (15 %; RD 9/2017), 69-71 (losses)")]
      ++ (omWhtFor g.company).charges g.company }

def corporateUnsupported (g : CanonGlobal) : List String :=
  (if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .dividend || p.kind == .interest) then
    ["Non-resident share dividends use the suspension confirmed in the official CMA statement of 11 Jan 2023; ordinary interest uses ITL art. 52(5), 53, 113 at 10 %. capitalMarketDebtIncome asserts all interest payments are foreign-investor bond or sukuk returns covered by that suspension. The full Royal directive is unpublished; other executive exemptions are not certified"] else [])
  ++ corpInputsUnread g false true true false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (omRegime {}).citTax { profit := 1000000 } == 150000
#guard (omRegime { flags := ["smallEstablishment"] }).citTax { profit := 100000 } == 3000
#guard omWht.amount { kind := .royalty, amount := 50000 } == 5000
-- provenance: statute (Income Tax Law RD 28/2009 art. 113: "بواقع 10 % من إجمالي المبلغ"; 123450 x 10 % = 12345)
#guard omWht.amount { kind := .services, amount := 123450 } == 12345
#guard omWht.amount { kind := .interest, amount := 123450 } == 12345

end OmGlobal
