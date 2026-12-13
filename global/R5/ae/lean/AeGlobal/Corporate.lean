import TaxKernel.Global
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# United Arab Emirates 2025 and 2026: Corporate Tax (1200)

shared by 2025 and 2026 (`Y2026/Model.lean` `.same`).
Level: federal (United Arab Emirates).

Sources:
* Ministry of Finance consolidated Arabic text of Federal Decree-Law No. 47 of 2022 and its amendments
  (`law/fdl47-2022-mof-ar-consolidated-mof-2026-01-12.pdf`, URL
  `https://mof.gov.ae/wp-content/uploads/2026/01/federal-decree-law-no.-47-of-2022-and-its-amendments-ar-v13.1.26.pdf`,
  version date 2026-01-12, SHA-256 `a23da0e5b164157adc4e646337327a893162a35da9186d32570e8b43b65e4725`), in force for
  2025 and 2026:
  - art. 22(1): «لا يدخل في احتساب الدخل الخاضع للضريبة الدخل والنفقات المرتبطة بالآتي: 1. أرباح الأسهم أو الحصص وغيرها من
    توزيعات الأرباح المحصلة من شخص اعتباري والذي يكون شخصاً مقيماً.» -> 100 % (`10000` bp) unconditional exemption (`0` bp
    minimum ownership stake, no holding period, no minimum acquisition cost) for dividends and profit distributions from
    a resident juridical person.
  - art. 22(2) and art. 23(2), (5)(a), (11): «2. أرباح الأسهم أو الحصص وغيرها من توزيعات الأرباح المحصلة من حصص المشاركة في
    شخص اعتباري أجنبي المنصوص عليها في المادة (23) من هذا المرسوم بقانون.» -> foreign juridical person dividends require a
    Participating Interest (`500` bp = 5 % ownership «تملك حصص ملكية بنسبة (%5) خمسة بالمائة أو أكثر» or AED 4,000,000
    acquisition cost under art. 23(11), held 12 months under art. 23(2)(a), foreign tax rate at least 9 % = `900` bp
    «وبنسبة لا تقل عن النسبة المحددة في البند (1) من المادة (3) من هذا المرسوم بقانون» under art. 23(2)(b)); enforced on
    `foreignDividendsReceived` in `AeGlobal/CxeConcepts.lean` (`fdiv` with `divAlways := true`). Conditions status:
    resident vs foreign juridical payer modelled via `dividendsReceived` less `foreignDividendsReceived`; ownership
    share, acquisition cost, holding days and foreign tax rate modelled on `foreignDividendsReceived` in `CxeConcepts`;
    art. 23(2)(c)-(d) liquidation-entitlement and asset-composition sub-conditions not modelled.
* Federal Decree-Law No. 47 of 2022 (`law/fdl47-2022_ct_en.pdf`):
  - art. 3(1): 0 % up to Cabinet threshold (AED 375,000, Cabinet Decision 116/2022, not read: grade B), 9 % above.
  - art. 37(2): losses used cannot exceed 75 % of Taxable Income before Tax Loss relief.
  - art. 45(1) (as replaced by FDL 40/2024) and art. 13(2): 0 % withholding tax on non-resident State Sourced Income.
-/

namespace AeGlobal
open TaxKernel TaxKernel.Global R5Common Lean

def ct : CorpRegime :=
  { name := "Corporate Tax", sched := Schedule.ofList [(0, 0), (375000, 900)], lossFull := 0, lossExcessBp := 7500,
    participationBp := 10000, participationMinBp := 0,
    -- F3 (2026-11-25): general interest deduction limitation. Federal Decree-Law No. 47 of 2022 art. 30 (1) (net
    -- interest expenditure deductible up to 30 % of EBITDA), art. 30 (3) with Ministerial Decision No. 126 of 2023
    -- art. 8 (the limitation does not bite below AED 12,000,000: the higher of the two is deductible). Carry-forward
    -- of disallowed interest (art. 30 (4)), banks and insurers (art. 30 (6)) and the related-party rule of art. 31 are
    -- not modelled. Written from the provisions' terms; not read against tax.gov.ae in this session (grade B).
    interestCapBp := 3000, interestSafe := 12000000 }

-- provenance: property (well-formedness of the parameter record)
theorem ct_valid : TaxKernel.Global.CorpRegime.wf ct = true := by decide

def aeWht : Wht :=
  { name := "Withholding Tax", rules := Wht.zeroOn [.dividend, .interest, .royalty, .services]
      "FDL 47/2022 art. 45(1) (by FDL 40/2024): State Sourced Income of a non-resident 0 %; art. 13" }

-- provenance: property (well-formedness of the parameter record)
theorem aeWht_valid : TaxKernel.Global.Wht.wf aeWht = true := by decide

/-! Ministerial Decision No. 115 of 2023, art. 5(1)-(2), applies to tax periods in 2025 and 2026. Operative Arabic:
`يجوز لصاحب العمل الخاضع للضريبة خصم القيمة الإجمالية للاشتراكات التي يدفعها إلى صندوق المعاشات الخاص عن العاملين لديه من أعضاء نظام المعاشات في الفترة الضريبية التي يتم فيها دفع هذه الاشتراكات.`
`يجب ألا تتجاوز قيمة الاشتراكات التي يجوز خصمها بموجب البند (1) من هذه المادة عن كل عضو في نظام المعاشات نسبة (%15) خمسة عشر بالمائة من إجمالي أجر عضو نظام المعاشات القابل للخصم لأغراض ضريبة الشركات في الفترة الضريبية المعنية.`

The company input may supply `employerPensionContributions`, with one entry per member and a unique opaque
`memberKey`, containing: `privateFund`, `employee`, `pensionMember`, `paid` (paid in this tax period),
`deductibleRemuneration` (member's remuneration deductible for CT in this period), `bookedExpense` (the amount
included as an expense in this period's accounting profit), `businessPurpose`, `nonCapital`, and
`relatedPartyConditionMet` (true if the payment is not to a connected person or satisfies the connected-person market
value condition). These statutory facts and the per-member amounts are input flags. Taxable employer status is
represented by company entity; the paid-period rule and 15% per-member cap are modelled. Where Article 28 or 36
conditions fail, the booked expense is added back and no special deduction is allowed. Ineligible fund/member records
are left unadjusted and reported as unsupported. The tax-base adjustment handles both a book expense above the cap
and an allowed payment not yet reflected in profit. Malformed or duplicate member records are left unadjusted and
reported as unsupported. Decision art. 7 says it takes effect the day after publication; the MoF
catalogue search on 2026-11-26 returned Decision 115 as the pension-related entry, with no amendment surfaced.
No fund-level exemption condition is inferred from arts. 2-4 for this employer deduction in art. 5.
Official sources: MoF, MD 115/2023 Arabic PDF, created 2023-05-18,
`../law/md115-2023-mof-ar-pension-funds-2023-05-18.pdf`, SHA-256
`93ad0e922ae26848b6c12c357f2b3a7d122a10b355b0f59f6f17f8349f5213f7`; and MoF's current Arabic FDL 47/2022
consolidation modified 2026-01-12, `../law/fdl47-2022-mof-ar-consolidated-mof-2026-01-12.pdf`, SHA-256
`a23da0e5b164157adc4e646337327a893162a35da9186d32570e8b43b65e4725`. FDL 47/2022 art. 28(1) requires expenditure to be wholly and exclusively for the taxable person's business and
not capital in nature; arts. 28 and 36 conditions are input flags. The rule stores whole AED and floors the 15%
calculation to the kernel's whole-unit precision; no sub-dirham rounding rule was established. Decision URL: https://mof.gov.ae/wp-content/uploads/2023/05/قرار-وزاري-رقم-115-لسنة-2023-في-شأن-صناديق-المعاشات-الخاصة-وصناديق-التأمينات-الاجتماعية-الخاصة-لأغراض-ضريبة-الشركات.pdf .
-/

def pensionCompanyRaw (g : CanonGlobal) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | .error _ => Json.null

def pensionRows (g : CanonGlobal) : List Json :=
  (TaxKernel.K.«employerPensionContributions».arr (pensionCompanyRaw g)).toList

def pensionStringField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok (.str _) => true | _ => false

def pensionBoolField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok (.bool _) => true | _ => false

def pensionNumberField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok (.num _) => true | _ => false

def pensionRowValid (j : Json) : Bool :=
  pensionStringField j "memberKey" && TaxKernel.K.«memberKey».str j != "" &&
  pensionBoolField j "privateFund" && pensionBoolField j "employee" && pensionBoolField j "pensionMember" &&
  pensionBoolField j "businessPurpose" && pensionBoolField j "nonCapital" && pensionBoolField j "relatedPartyConditionMet" &&
  pensionNumberField j "paid" && pensionNumberField j "bookedExpense" && pensionNumberField j "deductibleRemuneration" &&
  0 ≤ TaxKernel.K.«paid».int j && 0 ≤ TaxKernel.K.«bookedExpense».int j && 0 ≤ TaxKernel.K.«deductibleRemuneration».int j

def pensionKeyCount (key : String) : List Json → Nat
  | [] => 0
  | j :: js => (if TaxKernel.K.«memberKey».str j == key then 1 else 0) + pensionKeyCount key js

def pensionRowUnique (rows : List Json) (j : Json) : Bool :=
  pensionRowValid j && pensionKeyCount (TaxKernel.K.«memberKey».str j) rows == 1

def pensionRowAdjustment (j : Json) : Int :=
  let cap := divR .down (1500 * pos (TaxKernel.K.«deductibleRemuneration».int j)) BP
  pos (TaxKernel.K.«bookedExpense».int j) - min (pos (TaxKernel.K.«paid».int j)) cap

-- provenance: statute (Ministerial Decision No. 115 of 2023 (law/md115-2023-mof-ar-pension-funds-2023-05-18.pdf.txt): employer contribution deductible up to «(%15» of the deductible remuneration. Row: paid 50,000, booked 60,000, remuneration 287,345: cap = floor(1500 * 287,345 / 10,000) = floor(43,101.75) = 43,101; adjustment = 60,000 - min(50,000, 43,101) = 16,899)
#guard pensionRowAdjustment (Json.mkObj [("paid", toJson (50000 : Int)), ("bookedExpense", toJson (60000 : Int)), ("deductibleRemuneration", toJson (287345 : Int))]) == 16899

def pensionAdjustment (g : CanonGlobal) : Int :=
  let rows := pensionRows g
  rows.foldl (fun total j =>
    if pensionRowUnique rows j && TaxKernel.K.«privateFund».bool j && TaxKernel.K.«employee».bool j && TaxKernel.K.«pensionMember».bool j
    then
      let delta := if TaxKernel.K.«businessPurpose».bool j && TaxKernel.K.«nonCapital».bool j && TaxKernel.K.«relatedPartyConditionMet».bool j
        then pensionRowAdjustment j else pos (TaxKernel.K.«bookedExpense».int j)
      total + delta
    else total) 0

def pensionInputIncomplete (g : CanonGlobal) : Bool :=
  let company := pensionCompanyRaw g
  match company.getObjVal? TaxKernel.K.«employerPensionContributions».name with
  | .error _ => false
  | .ok (.arr _) => (pensionRows g).any fun j =>
      !pensionRowValid j || pensionKeyCount (TaxKernel.K.«memberKey».str j) (pensionRows g) != 1 ||
      (0 < TaxKernel.K.«paid».int j && !(TaxKernel.K.«privateFund».bool j && TaxKernel.K.«employee».bool j && TaxKernel.K.«pensionMember».bool j))
  | .ok _ => true

-- Federal Decree-Law No. 47/2022 art. 1 and art. 3(3) (as amended by FDL 60/2023) and Cabinet Decision No. 142/2024
-- (effective for financial years starting on or after 1 Jan 2025, confirmed for 2026 by Ministerial Decision No. 133/2026):
-- Domestic Minimum Top-up Tax (UAE DMTT) bringing effective tax rate to 15 % on Excess Profit for MNE groups with
-- consolidated global revenues >= EUR 750m in at least two of the four preceding financial years.
def dmttCharge (g : CanonGlobal) (co : Company) : List Charge :=
  let rawCo := pensionCompanyRaw g
  if !TaxKernel.K.«aeDmttInScope».bool rawCo then [] else
  let base := ct.taxableProfit co
  let citDue := ct.citTax co
  let sbie := pos (TaxKernel.K.«aeDmttSubstanceExclusion».int rawCo)
  let excess := pos (base - sbie)
  let topUp :=
    if base ≤ 0 || excess ≤ 0 then 0
    else pos (divR .down (pos (divR .down (base * 1500) BP - citDue) * excess) base)
  if topUp == 0 then [] else
  [flatCharge .cit "Domestic Minimum Top-up Tax (UAE DMTT)" topUp
    (statute := "FDL 47/2022 art. 1, art. 3(3) (by FDL 60/2023); Cabinet Decision No. 142/2024 (15 % minimum effective tax rate for MNEs >= EUR 750m, effective FY >= 1 Jan 2025)")
    (base := excess)]

def corporate : Family :=
  { name := "1200 Corporate Tax", covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let delta := pensionAdjustment g
      let co := { g.company with addBacks := g.company.addBacks + delta }
      let baseStatute := "FDL 47/2022 art. 3(1) (0 % to AED 375,000 [Cabinet decision, not read], 9 % above), art. 22(1)-(2), art. 23, art. 37(2) (75 %)"
      let pensionStatute := if delta == 0 then "" else
        "; Ministerial Decision 115/2023 art. 5(1)-(2) (نسبة (%15) خمسة عشر بالمائة per member of CT-deductible remuneration)"
      [ct.citCharge co (baseStatute ++ pensionStatute)] ++ dmttCharge g co ++ aeWht.charges g.company }

def corporatePensionUnsupported (g : CanonGlobal) : List String :=
  if g.entity == .company && pensionInputIncomplete g then
    ["private pension contribution entries incomplete or duplicated; affected entries left unadjusted"]
  else []

def corporateUnsupported (g : CanonGlobal) : List String :=
  corpInputsUnread g false true false false
  ++ corporatePensionUnsupported g
  ++ (if g.entity == .company then
        [if TaxKernel.K.«aeDmttInScope».bool (pensionCompanyRaw g)
         then "small business relief (Ministerial Decision 73/2023) and free-zone 0 % not modelled"
         else "small business relief (Ministerial Decision 73/2023), free-zone 0 % and DMTT not modelled"]
      else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ct.citTax { profit := 375000 } == 0
#guard aeWht.amount { kind := .royalty, amount := 100000 } == 0
#guard ct.citTax { profit := 1000000, dividendsReceived := 1000000, participationBp := 100 } == 0
#guard ct.citTax { profit := 1000000, dividendsReceived := 400000, participationBp := 0 } == 20250
#guard (aeWht.ruleFor { kind := .dividend, amount := 1, toCompany := false }).isSome
#guard ct.citTax { profit := 1375000 } == 90000
-- 75 % cap: 1 000 000 profit, 2 000 000 losses: 250 000 remain taxable
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ct.taxableProfit { profit := 1000000, lossesForward := 2000000 } == 250000

end AeGlobal

-- B2 statute tests: begin (expected values hand-computed from the provisions quoted in this module; not the model's output)
-- provenance: statute (FDL 47/2022 art. 3(1): 0 % on Taxable Income up to the amount set by Cabinet Decision 116/2022 (AED 375,000) and 9 % above, as quoted in this module's docstring): taxable income 374,999 / 375,000 / 375,100 / 10,375,000
#guard AeGlobal.ct.citTax { profit := 374999 } == 0
#guard AeGlobal.ct.citTax { profit := 375000 } == 0
#guard AeGlobal.ct.citTax { profit := 375100 } == 9
#guard AeGlobal.ct.citTax { profit := 10375000 } == 900000
-- provenance: statute (FDL 47/2022 art. 37(2): "Tax Loss ... shall not exceed 75%" of the Taxable Income before Tax Loss relief, quoted): income 1,000,000 with losses 749,999 / 750,000 / 750,001 brought forward
#guard AeGlobal.ct.taxableProfit { profit := 1000000, lossesForward := 749999 } == 250001
#guard AeGlobal.ct.taxableProfit { profit := 1000000, lossesForward := 750000 } == 250000
#guard AeGlobal.ct.taxableProfit { profit := 1000000, lossesForward := 750001 } == 250000
-- provenance: statute (FDL 47/2022 art. 30(1): net interest expenditure deductible up to 30 % of EBITDA; Ministerial Decision 126/2023 art. 8: not below AED 12,000,000, as quoted in this module): EBITDA 10,000,000 with interest 12,000,000 / 12,000,001; EBITDA 50,000,000 (cap 15,000,000) with interest 20,000,000
#guard AeGlobal.ct.interestDisallowed { interestExpense := 12000000, ebitda := 10000000 } == 0
#guard AeGlobal.ct.interestDisallowed { interestExpense := 12000001, ebitda := 10000000 } == 1
#guard AeGlobal.ct.interestDisallowed { interestExpense := 20000000, ebitda := 50000000 } == 5000000
-- provenance: statute (FDL 47/2022 art. 22(1): dividends from a resident juridical person not included in Taxable Income, quoted): profit 1,375,000 of which 1,000,000 resident dividends -> taxable 375,000 -> 0
#guard AeGlobal.ct.citTax { profit := 1375000, dividendsReceived := 1000000 } == 0
-- B2 statute tests: end
