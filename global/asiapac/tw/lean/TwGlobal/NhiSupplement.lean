import TwGlobal.Retirement

/-!
Taiwan employer supplementary NHI: Act34 monthly salary-income excess.
「每月支付之薪資所得總額逾其受僱者當月投保金額總額」; 「按月繳納」.
2026 MOHW1140158518 (2026-01-06): 「維持2.11%，不予調整」.
Rules52: 「以元為單位，角以下四捨五入」. 2025 official Council annual report p104: 「110～114年度為2.11%」.
2025 source/conditions:; updated by generate_nhi_supplement25.py.
Sources, dates, hashes and conditions
Generated from owner inputs.
-/
namespace TwGlobal.NhiSupplement
open TaxKernel TaxKernel.Global Lean

def declaration (g : CanonGlobal) : Json :=
  (g.raw.getObjVal? "twEmployerNhiSupplement").toOption.getD .null

def present (g : CanonGlobal) : Bool :=
  g.entity == .company && declaration g != .null && declaration g != Json.mkObj []

def months (g : CanonGlobal) : Array Json := arrField (declaration g) "months"

def amount (j : Json) (field : String) : Int :=
  (j.getObjValAs? Int field).toOption.getD (-1)

def complete (g : CanonGlobal) : Bool :=
  let d := declaration g
  let ms := months g
  g.entity == .company &&
    (d.getObjValAs? Nat "year").toOption == some g.year &&
    (d.getObjValAs? Bool "article34Unit").toOption == some true &&
    (d.getObjValAs? Bool "completeAnnualSalaryAndInsuredTotals").toOption == some true &&
    (d.getObjValAs? Bool "noSpecialEmployerRelief").toOption == some true &&
    ms.size == 12 &&
    (List.range 12).all (fun i =>
      (ms.filter (fun j => (j.getObjValAs? Nat "month").toOption == some (i + 1))).size == 1) &&
    ms.all (fun j => amount j "salaryIncome" >= 0 && amount j "employeeInsuredTotal" >= 0) &&
    ms.foldl (fun total j => total + amount j "salaryIncome") 0 == g.company.payroll

def assessed (g : CanonGlobal) : Bool := (g.year == 2025 || g.year == 2026) && complete g

-- 2025: 「110～114年度為2.11%」; 2026 letter: 「維持2.11%，不予調整」.
def rate (g : CanonGlobal) : Int := if g.year == 2025 then 211 else 211
def excess (j : Json) : Int := pos (amount j "salaryIncome" - amount j "employeeInsuredTotal")

def family : Family :=
  { name := "2200 employer supplementary NHI", covers := [.sscEmployer],
    run := fun _ g _ =>
      if !assessed g then [] else
      let base := (months g).foldl (fun total j => total + excess j) 0
      let due := (months g).foldl (fun total j => total + divR .halfUp (excess j * rate g) 10000) 0
      [charge .sscEmployer "全民健康保險 (employer supplementary monthly assessment)"
        g.company.payroll (fun _ => base) (fun _ => due) (event := "monthly salary income")
        (level := .social) (bearer := .entity)
        (statute := if g.year == 2025 then
          "2025 NHIAct33/34; Rules52. MOHW National Health Insurance Committee113annual report, published2025-07-10, printed104: supplementary rate110-114years2.11%. Ordinary Article34 unit; complete twelve-month salary and employee insured totals reconciled to payroll; no special relief. Monthly positive excess with whole-NTD half-up before annual sum. General premium and individual withholding separate. https://service.mohw.gov.tw/ebook/nhic/%E5%B9%B4%E5%A0%B1/113/ebook/2024/files/basic-html/page106.html SHA2566c4eb11370f1189947c8aca2377d4f90c84f2b5e17b1877d17d6edbb57f39534; owners/TW/NHI_SUPPLEMENT_2025_REVIEW.md."
        else "2026 NHIAct33/34; Rules52. MOHW1140158518,2026-01-06: supplementary rate2.11%. Ordinary Article34 insured unit; complete twelve-month salary income and established employee insured totals, reconciled to payroll; no special employer relief. Positive excess and whole-NTD half-up rounding each month before annual sum. General premium and individual withholding are separate. https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=L0060001 ; https://www.mohw.gov.tw/dl-98957-3f8f2540-113a-401b-8a48-5750d10242c6.html SHA2561eeecf73b04164adf7f7457d74cc270cb13ab695758aa39ab6cff64b93fd9166; owners/TW/NHI_SUPPLEMENT_REVIEW.md.")] }

def notes (g : CanonGlobal) : List String :=
  if !present g then []
  else if !complete g then
    ["Employer supplementary NHI: assessment unresolved. Declare the matching year, ordinary Article34 insured-unit status, no special employer relief and a complete salary/employee-insured ledger. Supply each month1-12 exactly once with nonnegative integral amounts; annual salary income must equal company payroll. Missing facts do not establish exemption or zero liability."]
  else if g.year != 2025 && g.year != 2026 then
    ["Employer supplementary NHI: this year's annual supplementary-rate publication has not been established. No later-year rate is carried into this ledger; the Article34 component remains unresolved."]
  else
    ["Employer supplementary NHI: Article34 is assessed from complete monthly salary and insured totals. Monthly negative differences cannot offset positive months. General NHI, individual supplementary withholding, occupational insurance, pensions and late-payment balances require their separate assessments."]

def existingNote (g : CanonGlobal) (s : String) : String :=
  if !assessed g then s else
  ((s.replace "Company NHI, occupational insurance and private pension remain uncomputed."
      "Company general NHI, occupational insurance and private pension remain uncomputed.").replace
      "the general and supplementary employer components remain unresolved."
      "the general employer component remains unresolved; the declared Article34 monthly ledger is assessed separately.")

def cashDividendDeclaration (g : CanonGlobal) : Json :=
  (g.raw.getObjVal? "twNhiCashDividendPayment").toOption.getD .null

def cashDividendEligible (g : CanonGlobal) : Bool :=
  let payment := cashDividendDeclaration g
  g.entity == .household && (g.year == 2025 || g.year == 2026) &&
    -- BL-TW-02: 全民健康保險法 第31條 第1項 (law.moj.gov.tw, read 2 Dec 2026): 「第一類至第四類及第六類保險對象有下列各類所得，
    -- 應依規定之補充保險費率計收補充保險費」: categories 1 to 4 as well as 6 (was 6 only).
    [1, 2, 3, 4, 6].contains ((payment.getObjValAs? Nat "insuredCategory").toOption.getD 0) &&
    boolField payment "noIndividualPremiumExemption" &&
    boolField payment "domesticCorporateShareholderDividend" &&
    boolField payment "singleCashOnlyRecordDatePayment" &&
    (payment.getObjValAs? Bool "includedInInsuredBase").toOption == some false &&
    amount payment "grossAmount" >= 0

def individualPaymentBase (gross : Int) : Int :=
  if gross < 20000 then 0 else min gross 10000000 -- 扣取及繳納補充保險費辦法第4條：「單次給付金額達新臺幣二萬元」；「單次給付金額逾新臺幣一千萬元之部分」。

def cashDividendFamily : Family :=
  { name := "2100 supplementary NHI on cash dividend", covers := [.sscEmployee],
    run := fun _ g _ =>
      if !cashDividendEligible g then [] else
      [charge .sscEmployee "全民健康保險 (supplementary premium on cash dividend)"
        (amount (cashDividendDeclaration g) "grossAmount") individualPaymentBase
        (fun base => divR .halfUp (base * rate g) BP) (event := "cash dividend payment")
        (level := .social)
        (statute := "全民健康保險法第31條第1項第4款、第33條；全民健康保險扣取及繳納補充保險費辦法第4、7條；全民健康保險法施行細則第52條。2025/2026: 2.11%." )] }

def cashDividendNotes (g : CanonGlobal) : List String :=
  if cashDividendDeclaration g == .null || cashDividendEligible g then [] else
  ["Individual supplementary NHI: cash dividend payment not assessed. Supply supported year, category 6 coverage, exemption and insured-base facts, and one domestic corporate cash-only distribution for a single record date with its gross amount."]

def bankInterestDeclaration (g : CanonGlobal) : Json :=
  (g.raw.getObjVal? "twNhiBankInterestPayment").toOption.getD .null

def bankInterestEligible (g : CanonGlobal) : Bool :=
  let payment := bankInterestDeclaration g
  g.entity == .household && (g.year == 2025 || g.year == 2026) &&
    boolField payment "insuredInArticle31Category" && -- 全民健康保險法第31條第1項：「第一類至第四類及第六類保險對象」。
    boolField payment "noIndividualPremiumExemption" &&
    boolField payment "domesticBankDepositInterest" && boolField payment "singlePayment" &&
    amount payment "grossAmount" >= 0

def bankInterestFamily : Family :=
  { name := "2100 supplementary NHI on bank deposit interest", covers := [.sscEmployee],
    run := fun _ g _ =>
      if !bankInterestEligible g then [] else
      [charge .sscEmployee "全民健康保險 (supplementary premium on bank deposit interest)"
        (amount (bankInterestDeclaration g) "grossAmount") individualPaymentBase
        (fun base => divR .halfUp (base * rate g) BP) (event := "bank deposit interest payment")
        (level := .social)
        (statute := "全民健康保險法第31條第1項第5款、第33條；全民健康保險扣取及繳納補充保險費辦法第3、4條；全民健康保險法施行細則第52條。2025/2026: 2.11%.")] }

def bankInterestNotes (g : CanonGlobal) : List String :=
  if bankInterestDeclaration g == .null || bankInterestEligible g then [] else
  ["Individual supplementary NHI: bank deposit interest payment not assessed. Declare one domestic bank interest payment, its gross amount, coverage in category 1–4 or 6 at payment and no applicable exemption."]

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family, cashDividendFamily, bankInterestFamily]
    unsupported := fun args g =>
      (m.unsupported args g).map (existingNote g) ++ notes g ++ cashDividendNotes g ++ bankInterestNotes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end TwGlobal.NhiSupplement
