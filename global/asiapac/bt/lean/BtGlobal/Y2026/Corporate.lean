import BtGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Bhutan 2026: corporate income tax and tax deducted at source from non-residents (1200; builder B15)

Research `y2026/research/bt.json` entries 3 and 4 (reviewer R18, grade A). Income Tax Act of Bhutan 2025, in force
1 January 2026 (`research/src/bt/r18/Income-Tax-Act-of-Bhutan-2025.pdf`), and the DRC public notification of
16.12.2025 on the new Act (`research/src/bt/r18/Public-Notification-on-new-Income-Tax-Act.docx-1.pdf`):
* para 1.2: "Company 22% Applies to all companies registered under applicable laws" (ITA 2001: 25 %, state enterprises 30 %). Trusts (30 %) and
  the significant-economic-presence option (5 % of turnover) are not in the input: not modelled.
* para 2 (Chapter 11 of the Act), TDS table: item 2 contractual income and service fees "5% for non-residents"
  (ITA 2001: 3 %); item 3 royalty income 5 % (unchanged) and rental income 5 % "for resident and non-resident" (no
  rule in the 2025 model); item 4 interest income "10% for resident and non-resident" (ITA 2001: 5 %); item 5 dividend
  income "10% for resident and non-resident individuals only" (ITA 2001: 10 % for every recipient). A dividend paid to a
  company abroad has no row in the table: it matches no rule and is listed as not read (grade C), as any other payment.
-/

namespace BtGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global

/-- ITA 2025 s.36 and Schedule 3 para.12: "Dividends received or paid by a resident
company in respect of shareholding in another company." Full exemption, no positive
holding threshold; amounts are already included in company.profit. Source, URL/hash,
year and conditions: owners/BT/CORPORATE_DIVIDENDS.md. -/
def cit26 : CorpRegime :=
  { BtGlobal.Corporate.cit with
    sched := Schedule.flat 2200
    participationBp := 10000
    participationMinBp := 0 }

-- provenance: property (well-formedness of the parameter record)
theorem cit26_valid : TaxKernel.Global.CorpRegime.wf cit26 = true := by decide

def explicitNonresident (co : Company) : Bool :=
  co.flags.any fun f => f.toLower == "nonresident"

def citStatute26 : String :=
  "Income Tax Act of Bhutan 2025 ss.28(1),36,193-194,229; Schedule 1 para.4: company 22%; Schedule 3 para.12: resident-company dividends from shareholdings exempt (2026)"

def notif : String := "Income Tax Act of Bhutan 2025 ch. 11; DRC public notification 16.12.2025 para 2, TDS table"

def wht26 : Wht :=
  { name := "Tax deducted at source from persons under limited tax liability (ITA 2025)", rules := [
      { kind := .dividend, toCompany := some false, rateBp := 1000,
        statute := notif ++ " item 5: dividend income 10 % for resident and non-resident individuals only" },
      { kind := .interest, rateBp := 1000, statute := notif ++ " item 4: interest income 10 % for resident and non-resident" },
      { kind := .royalty, rateBp := 500, statute := notif ++ " item 3: royalty income 5 % for resident and non-residents" },
      { kind := .rent, rateBp := 500, statute := notif ++ " item 3: rental income 5 % for resident and non-resident" },
      { kind := .services, rateBp := 500, statute := notif ++ " item 2: service fees and contractual income 5 % for non-residents" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht26_valid : TaxKernel.Global.Wht.wf wht26 = true := by decide

/-- National Bhutan, Income Tax Act 2025 ss.45-50, operative 1 January 2026.
Official bilingual edition: https://www.drc.gov.bt/wp-content/uploads/2025/09/Income-Tax-Act-of-Bhutan-2025.pdf
Held PDF SHA256 d264ef946ff736fdacf46b9779851c9f1993a5f31237145b6bbbb29a5be4baa8.
s.46: "the debt obligation is assumed in the name of the person"; lender must be
"a recognized financial institution" or associated registered companies with
"arm’s length standard" and interest "taxable as income of the recipient company".
All these conditions are explicit company flags; no eligibility inferred from the cap. -/
def interestEligible26 (co : Company) : Bool :=
  co.flags.contains "btDebtBorrowerNamed" && co.flags.contains "btDebtIncomePurpose" &&
  (co.flags.contains "btRecognizedFinancialLender" ||
    (co.flags.contains "btAssociatedCompanyLender" && co.flags.contains "btDebtCompaniesRegistered" &&
      co.flags.contains "btDebtArmsLength" && co.flags.contains "btDebtRecipientTaxable"))

/-- s.47: "not exceed 30 per cent of the EBITDA"; s.48 permits indefinite carryforward
only of interest disallowed under s.47; s.49: cap "does not apply to a bank or an insurance entity".
Annual interestExpense must represent the total interest/equivalent amount deducted in
accounting profit. btInterestForward is a prior s.47 balance, positively identified by
btInterestForwardSection47; it is not a balance of s.46-ineligible interest. -/
/- National Bhutan, 2026: Income Tax Act2025 s.42:
"No deduction is allowed under section 40 for an expense of a capital nature".
s.43 includes an expense that "secures a benefit lasting longer than 12 months".
Official bilingual edition, in force1 January2026:
https://www.drc.gov.bt/wp-content/uploads/2025/09/Income-Tax-Act-of-Bhutan-2025.pdf
SHA256 d264ef946ff736fdacf46b9779851c9f1993a5f31237145b6bbbb29a5be4baa8.
btCapitalInterest asserts that the entire positive interestExpense is legally an
expense of a capital nature. It is a classification input, not inferred from
the 2025 pre-commissioning timing flag. No asset depreciation is imputed here. -/
def interestAdjusted26 (g : CanonGlobal) : Company :=
  let co := g.company
  let current := pos co.interestExpense
  let eligible := if interestEligible26 co && !co.flags.contains "btCapitalInterest" then current else 0
  let raw := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD (Lean.Json.mkObj [])
  let forward := if co.flags.contains "btInterestForwardSection47" then
    pos ((raw.getObjValAs? Int "btInterestForward").toOption.getD 0) else 0
  let limit := if co.flags.contains "btBank" || co.flags.contains "btInsuranceEntity" then
    eligible + forward else divR .down (3000 * pos co.ebitda) BP
  let allowed := min (eligible + forward) limit
  { co with interestExpense := 0, addBacks := co.addBacks + current - allowed }

/-- Section50(1) requires statutory EBITDA, including depreciation/amortization.
An explicit zero is zero; missing EBITDA is not inferred from accounting profit.
Only a borrower within the s.49 exception can dispense with this input. -/
def interestNeedsEbitda26 (g : CanonGlobal) : Bool :=
  let co := g.company
  let raw := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD (Lean.Json.mkObj [])
  !co.flags.contains "btBank" && !co.flags.contains "btInsuranceEntity" &&
  ((interestEligible26 co && !co.flags.contains "btCapitalInterest" && co.interestExpense > 0) ||
    (co.flags.contains "btInterestForwardSection47" &&
      ((raw.getObjValAs? Int "btInterestForward").toOption.getD 0) > 0)) &&
  (raw.getObjValAs? Int "ebitda").toOption.isNone

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       (if explicitNonresident g.company || interestNeedsEbitda26 g then [] else [cit26.citCharge (interestAdjusted26 g) (citStatute26 ++ "; ss.45-50: interest eligibility before 30% EBITDA limit; eligible s.47 carryforward; bank/insurance cap exception" ++ (if g.company.flags.contains "btCapitalInterest" then "; s.42: classified capital interest excluded from current deduction" else ""))])
       ++ wht26.charges g.company }]

def notes26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  if explicitNonresident g.company then
    ["1200 annual corporate income tax: explicit nonresident company needs source/PE/SEP treatment; not computed; resident participation exemption not applied"] else
    ["1200 ITA 2025: trusts (30 %) and the significant-economic-presence option (5 % of turnover) not modelled; the company rate 22 % applied", "1200 interest ss.45-50: company.flags must establish btDebtBorrowerNamed, btDebtIncomePurpose and btRecognizedFinancialLender OR btAssociatedCompanyLender/btDebtCompaniesRegistered/btDebtArmsLength/btDebtRecipientTaxable. Unestablished current interest is added back. interestExpense is total interest/equivalent expenses already deducted in profit; ebitda must be explicit statutory tax EBITDA; zero remains zero, and eligible interest without EBITDA leaves annual CIT uncomputed (s.50). btBank/btInsuranceEntity removes only the s.47 cap. btInterestForward with btInterestForwardSection47 identifies prior eligible cap-disallowed amounts; year-to-year balance tracking is an input"] ++ (if g.company.flags.contains "btCapitalInterest" then ["1200 BT2026 ss.42-43: btCapitalInterest identifies the entire positive interestExpense as an expense of a capital nature; it receives no current interest deduction. The ordinary CIT remains calculated without EBITDA when no eligible current/prior capped interest remains. Asset capitalization/depreciation is not calculated; the 2025 timing flag alone does not establish the 2026 legal classification"] else [])

-- every changed value, 2026 and 2025 (the 2025 definitions in BtGlobal.Corporate)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit26.citTax { profit := 1000000 } == 220000
#guard BtGlobal.Corporate.cit.citTax { profit := 1000000 } == 250000   -- ITA 2001 s. 45.1A (2025-fix MC6)
#guard BtGlobal.Corporate.citState.citTax { profit := 1000000 } == 300000   -- ITA 2001 s. 45.1
#guard wht26.amount { kind := .services, amount := 100000 } == 5000
#guard BtGlobal.Corporate.wht.amount { kind := .services, amount := 100000 } == 3000
#guard wht26.amount { kind := .interest, amount := 100000 } == 10000
#guard BtGlobal.Corporate.wht.amount { kind := .interest, amount := 100000 } == 5000
#guard wht26.amount { kind := .dividend, amount := 100000, toCompany := false } == 10000
#guard (wht26.ruleFor { kind := .dividend, amount := 100000 }).isNone
#guard BtGlobal.Corporate.wht.amount { kind := .dividend, amount := 100000 } == 10000
#guard wht26.amount { kind := .royalty, amount := 100000 } == 5000
#guard BtGlobal.Corporate.wht.amount { kind := .royalty, amount := 100000 } == 5000
#guard wht26.amount { kind := .rent, amount := 100000 } == 5000
#guard (BtGlobal.Corporate.wht.ruleFor { kind := .rent, amount := 100000 }).isNone

end BtGlobal.Y2026.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/ita2025_drc_20261211.txt: "an Income Year is taxed at the rate of 22 per cent. Rate for trusts 3. The taxa", quoted): 22 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 220,000 / 2,200,000
#guard BtGlobal.Y2026.Corporate.cit26.citTax { profit := 1000000, turnover := 0 } == 220000
#guard BtGlobal.Y2026.Corporate.cit26.citTax { profit := 10000000, turnover := 0 } == 2200000
-- B3 statute tests: end
