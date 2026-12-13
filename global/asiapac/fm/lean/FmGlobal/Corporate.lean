import FmGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Micronesia (FSM): national gross-revenue and major-corporation income taxes, 2025 and 2026

Source: FSM Code Title 54 ch. 1 (2014 codification, `world/B14-pacific/fm/law/T54_Ch01_SubChpII_2014.txt`).
* **§ 141 (1)**: "a tax of $80 per year upon that portion of the amount of taxable gross revenues … [that] does not exceed
  $10,000 per year"; **(2)**: "a tax of three percent per year upon that portion … " above $10,000 (`grt`). OECD treats
  a gross-receipts tax under 5113 (general taxes on goods and services): booked as `.salesTax`.
* **§ 141 (3)**: "Businesses which earn gross revenues of not more than $2,000 per year are exempt";
  "The deduction shall be claimed by the business by filing for a refund". This computes annual final
  liability after that refund; quarterly remittances and filing are not modelled. The same fixed amount
  applies in 2025 and 2026: official amendment and Congress tables reviewed in owners/FM/LAW_REVIEW.md.
  Company turnover is read as statutory gross revenue. §112(8), as replaced by PL 21-250 (effective 1 January
  2021), deducts qualifying reported wages/benefits, employer social security, business utilities and communications,
  and employee MiCare contributions: "the following expenses of the business for the period". The explicit company
  input `statutoryIncomeDeduction`, when positive, is their aggregate qualifying amount and replaces the ordinary
  reported business payroll deduction from `company.payroll`; it is not added to that payroll a second time.
  Absent or zero leaves ordinary payroll deductible under §112(8)(a). The exception flag `fmPayrollNotDeductible`
  states that payroll fails that provision's reasonableness, business-service or reporting conditions.
  Gross receipts still control the exemption; deductions reduce only the taxable base of ordinary §141 tax.
* Gap-closing session (lexifina/micronesia-law, enrolled public laws from cfsm.gov.fm): **54 FSMC ch. 3 taxes Major
  Corporations on taxable income**. Public Law No. 21-09 (approved 5 July 2019) s. 1 rewrote **§ 321**: for taxable years
  ending on or after 31 March 2020, 21 % on the first $300,000,000, 25 % above that and below $500,000,000, 30 % above;
  PL 20-158 (§ 352: annual return, no interim payments) and PL 23-23 (§ 325: 0 % of the tax to the FSM Trust Fund, 2023)
  confirm the tax is in force. The session-1 cited absence ("no tax on business profits") was wrong and is withdrawn.
  Current §312(2), PL 18-103 (19 December 2014), defines a Major Corporation; the existing `majorCorporation`
  flag attests its incorporation-date, non-bank and capital/group-capital/licensed-insurer conditions. These are
  input qualifications, not inferred from generic current equity. The official amendment chain is documented in
  owners/FM/CHAPTER3_REVIEW.md for 2025 and 2026.
* **§323**, PL 13-71: a qualifying major corporation that "remits tax pursuant to section 321" is exempt from
  gross-revenue tax "for each taxable year that the major corporation has remitted tax". **§360**, PL 18-103,
  covers an FSM-incorporated major corporation that "only holds, buys, sell, transfers or otherwise transacts with
  overseas Assets". The additional flags `fmSection360Qualified` and `fmCorporateTaxRemitted` attest those exact
  conditions for the relevant year. All three flags are required; ordinary GRT remains when any is absent.
  Branch qualification and other nonbusiness routes are not inferred.
* Section112(5), PL21-250: "Gross revenue shall not include the following". fmGrossReceiptsExcluded is
  the fully qualified subset already included in turnover; it reduces gross receipts before141(3).
  Existing112(8) deductions then reduce the taxable base. Invalid subsets get no GRT charge and a notice.
  No general export/foreign-payment exemption is inferred. Every condition: owners/FM/RECEIPTS_REVIEW.md.

* Positive prior losses against positive major-company profit have unresolved eligibility under322,342,352,370. No CIT is computed for that input class; this is not an exemption. Ordinary no-loss CIT and GRT remain active in both years. Sources, conditions and limits: owners/FM/LOSS_SCOPE_REVIEW.md.

Detailed company income/disposal records do not independently feed the aggregate turnover/profit calculations. Their relation to those bases and statutory classification needs reconciliation under112(5),(8),141,322. Both-year scope and sources: owners/FM/COMPANY_RECORD_SCOPE_REVIEW.md.
-/

namespace FmGlobal.Corporate
open TaxKernel TaxKernel.Global

def wht : Wht :=
  { name := "No withholding on payments abroad (FSMC Title 54)", rules := [
      { kind := .dividend, rateBp := 0, statute := "FSMC Title 54 ch. 1 (2014 codification): the national taxes are on wages and salaries (§ 121, withheld by employers § 131) and on business gross revenues (§ 141); no tax is withheld from payments abroad" },
      { kind := .interest, rateBp := 0, statute := "FSMC Title 54 ch. 1 (2014 codification): the national taxes are on wages and salaries (§ 121, withheld by employers § 131) and on business gross revenues (§ 141); no tax is withheld from payments abroad" },
      { kind := .royalty, rateBp := 0, statute := "FSMC Title 54 ch. 1 (2014 codification): the national taxes are on wages and salaries (§ 121, withheld by employers § 131) and on business gross revenues (§ 141); no tax is withheld from payments abroad" },
      { kind := .services, rateBp := 0, statute := "FSMC Title 54 ch. 1 (2014 codification): the national taxes are on wages and salaries (§ 121, withheld by employers § 131) and on business gross revenues (§ 141); no tax is withheld from payments abroad" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- § 141(3): "gross revenues of not more than $2,000 per year are exempt";
    annual final liability after refund; §141(1)-(2) applies above that limit. -/
def grtTaxable (t : Int) : Int := 80 + divR .down (300 * pos (t - 10000)) BP
def grt (t : Int) : Int := if t ≤ 2000 then 0 else grtTaxable t
/-- §§323,360: qualified FSM-incorporated major corporation, overseas-asset activities only,
    with §321 tax remitted for this taxable year. Each flag states the named legal condition. -/
def grtExempt323 (co : Company) : Bool :=
  co.flags.contains "majorCorporation" && co.flags.contains "fmSection360Qualified"
    && co.flags.contains "fmCorporateTaxRemitted"
/-- §112(8), PL 21-250: the explicit deduction is the amount satisfying that section's conditions.
    §141(3) tests gross receipts, before this deduction. -/
def grtDeduction (co : Company) (declared : Int) : Int :=
  if declared > 0 then declared
  else if co.flags.contains "fmPayrollNotDeductible" then 0 else pos co.payroll

/-- Section112(5), PL21-250: "Gross revenue shall not include the following".
    excluded is the qualified subset already included in turnover; no double subtraction.
    Source words, every condition and both-year applicability: owners/FM/RECEIPTS_REVIEW.md. -/
def grtCharge (co : Company) (deduction : Int := 0) (excluded : Int := 0) : Charge :=
  let revenue := pos (co.turnover - pos excluded)
  charge .salesTax "Tax on gross revenues (§ 141)" co.turnover (fun _ => pos (revenue - grtDeduction co deduction))
    (fun b => if grtExempt323 co || revenue ≤ 2000 then 0 else grtTaxable b)
    (statute := "FSMC Title 54 § 141 (1)-(3); §112(5),(8) as amended by PL 21-250 (effective 1 January 2021); §§323,360 (PL 13-71; PL 18-103)")
/-- 54 FSMC § 321 as amended by PL 21-09: 21 % to $300 m, 25 % to $500 m, 30 % above (taxable years ending from 31 Mar 2020). -/
def mcRegime : CorpRegime :=
  { name := "Major corporations tax", sched := Schedule.ofList [(0, 2100), (300000000, 2500), (500000000, 3000)] }

-- provenance: property (well-formedness of the parameter record)
theorem mcRegime_valid : TaxKernel.Global.CorpRegime.wf mcRegime = true := by decide
def grtExcluded (g : CanonGlobal) : Int :=
  pos (intField ((g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null) "fmGrossReceiptsExcluded")

def grtCharges (g : CanonGlobal) : List Charge :=
  if grtExcluded g > pos g.company.turnover then [] else
    [grtCharge g.company
      (intField ((g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null) "statutoryIncomeDeduction")
      (grtExcluded g)]

/-- Prior-loss eligibility is unresolved; omit this taxable-base calculation instead of applying
    the generic full-balance deduction. Both years: owners/FM/LOSS_SCOPE_REVIEW.md. -/
def lossBasisUnresolved (co : Company) : Bool :=
  co.flags.contains "majorCorporation" && co.profit > 0 && co.lossesForward > 0


def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit, .salesTax],
     run := fun _ g _ => if g.entity != .company then [] else
       wht.charges g.company
       ++ grtCharges g
       ++ (if g.company.flags.contains "majorCorporation" && !lossBasisUnresolved g.company then [mcRegime.citCharge g.company "54 FSMC § 321 as amended by PL 21-09 (2019): 21 % / 25 % / 30 %"] else []) }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["1200 major corporations tax: majorCorporation attests §312(2) qualification (PL 18-103); §§323,360 gross-revenue exemption additionally requires fmSection360Qualified (FSM incorporation and only overseas-asset activities) and fmCorporateTaxRemitted for the relevant taxable year; branch qualification and other routes are not inferred"] else [])
  ++ (if grtExcluded g > 0 then ["fmGrossReceiptsExcluded is the qualified 54FSMC112(5) subset already included in turnover, counted once; it reduces gross revenue before the section141 exemption test and is separate from section112(8) expense deductions; qualification and no-double-subtraction are caller facts"] else [])
  ++ (if grtExcluded g > pos g.company.turnover then ["GRT not computed: fmGrossReceiptsExcluded exceeds supplied nonnegative turnover, so the qualified-subset input is inconsistent"] else [])
  ++ (if lossBasisUnresolved g.company then ["Major corporations tax not computed: positive lossesForward against positive current profit requires prior-loss eligibility, accounting/regulatory treatment and balance facts not established for FM under 54FSMC322,342,352,370; no full-balance deduction or tax exemption is inferred"] else [])
  ++ (if g.incomes.any (fun i => i.amount ≠ 0) || (TaxKernel.K.«incomes».arr g.raw).any (fun i => TaxKernel.K.«amount».int i ≠ 0) || g.disposals.any (fun d => d.proceeds ≠ 0 || d.gain ≠ 0) then ["company income/disposal records: these records are not reconciled with company.turnover or company.profit for FM under 54 FSMC112(5),(8),141,322; no additional company tax is computed from them; verify the statutory base and whether amounts are already included in the aggregates"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grt 5000 == 80
#guard grt 110000 == 3080
#guard grt 0 == 0
#guard grt 1999 == 0
#guard grt 2000 == 0
#guard grt 2001 == 80
#guard grt 10000 == 80
#guard grt 20000 == 380
#guard (grtCharge { turnover := 100000 } 20000).due == 2180
#guard (grtCharge { turnover := 2001 } 1).due == 80
#guard (grtCharge { turnover := 2001 } 2001).due == 80
#guard (grtCharge { turnover := 2000 } 0).due == 0
#guard mcRegime.citTax { profit := 400000000 } == 88000000
#guard mcRegime.citTax { profit := 1000000 } == 210000
-- provenance: statute (54 FSMC 321 as amended by PL 21-09: 300m x 21% + 200m x 25% + 112345678 x 30% = 63000000 + 50000000 + 33703703.4 -> 146703703)
#guard mcRegime.citTax { profit := 612345678 } == 146703703
#guard (grtCharge { turnover := 100000, payroll := 20000 }).due == 2180
#guard (grtCharge { turnover := 100000, payroll := 20000 } 25000).due == 2030
#guard (grtCharge { turnover := 100000, payroll := 20000, flags := ["fmPayrollNotDeductible"] }).due == 2780
#guard (grtCharge { turnover := 2001, payroll := 2001 }).due == 80
#guard grtExempt323 { flags := ["majorCorporation", "fmSection360Qualified", "fmCorporateTaxRemitted"] } == true
#guard grtExempt323 { flags := ["majorCorporation", "fmSection360Qualified"] } == false
#guard grtExempt323 { flags := ["majorCorporation", "fmCorporateTaxRemitted"] } == false
#guard grtExempt323 { flags := ["fmSection360Qualified", "fmCorporateTaxRemitted"] } == false

end FmGlobal.Corporate
