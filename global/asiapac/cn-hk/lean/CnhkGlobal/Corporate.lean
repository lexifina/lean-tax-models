import CnhkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import CnhkGlobal.FamilyIds

/-!
# Hong Kong 2025/26: profits tax on corporations and the royalty charge on non-residents (1200)

Inland Revenue Ordinance (Cap. 112): text not fetched (elegislation.gov.hk is script-driven); rates from IRD tables (B).
* **s. 14, Sch. 8 Part 1**: two-tiered rates for corporations, 8.25 % on the first HK$2 m of assessable profits, 16.5 %
  above (from 2018/19; one entity per connected group).
* **s. 15 (1) (a)-(b), s. 21A**: royalties to non-residents deemed 30 % profit, so 4.95 % of the gross. No withholding
  on dividends or interest.
-/

namespace CnhkGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Profits tax (corporations)",
    sched := Schedule.ofList [(0, 825), (2000000, 1650)] }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "IRO (Cap. 112) s. 14 (1), (3) (b); Sch. 8B s. 2 (a): 8.25 % on assessable profits up to $2,000,000, 16.5 % above"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 0, statute := "IRO (Cap. 112) s. 26 (a): a dividend from a corporation chargeable to profits tax is not included in any other person's profits; no other charge on dividends" },
      { kind := .interest, rateBp := 0, statute := "IRO s. 14 (1) (profits tax only on persons carrying on business in Hong Kong), s. 15 (1) (f), (g), (i) (interest deemed a receipt only for persons carrying on business in Hong Kong): none on a non-resident lender" },
      { kind := .services, rateBp := 0, statute := "IRO s. 14 (1): profits tax only on profits arising in or derived from Hong Kong from a business carried on in Hong Kong; s. 20B (1) (b) covers only entertainers and sportsmen performing in Hong Kong" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide


/-- IRO (Cap. 112, HKLII version of 25 Jul 2025) s. 15 (1) (b), s. 20B (charged in the payer's name, deducted from the
payment), s. 21A (1) (assessable profits 30 % of the sum; 100 % from an associate), Sch. 8A s. 2 (persons other than
corporations: 7.5 % to $2,000,000, 15 % above), Sch. 8B s. 2 (a) (corporations: 8.25 % / 16.5 %). -/
def sch8A : Schedule := Schedule.ofList [(0, 750), (2000000, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem sch8A_valid : TaxKernel.Schedule.wf sch8A = true := by decide
def sch8B : Schedule := Schedule.ofList [(0, 825), (2000000, 1650)]

-- provenance: property (well-formedness of the parameter record)
theorem sch8B_valid : TaxKernel.Schedule.wf sch8B = true := by decide
def royaltyProfit (p : Payment) : Int := if p.stakeBp > 5000 then pos p.amount else pos p.amount * 3 / 10
/-- IRO s. 20B (3): retain sufficient tax when paying a non-resident. IRD two-tier FAQ Q15-16
(https://www.ird.gov.hk/eng/faq/2tr.htm, fetched 26 November 2026) distinguishes this retention
from the final two-tier assessment: "the Hong Kong payer should retain the amount of tax payable
assuming that the non-resident person is not chargeable at two-tiered rates" where other payers
may also report profits. No recipient-wide election or remaining first-tier limit is supplied.
Normal rates from 2008/09 onwards: corporations 16.5 %, unincorporated businesses 15 %
(IRD Profits Tax page; IRO s. 14, Sch. 1 and Sch. 8). Both 2025/26 and 2026/27 use this rule. -/
def royaltyRetentionSchedule (p : Payment) : Schedule := Schedule.flat (if p.toCompany then 1650 else 1500)
def royaltyTax (p : Payment) : Int := (royaltyRetentionSchedule p).tax {} (royaltyProfit p)

/-- IRO s. 21A (1) (a) proviso; official IRD DIPN22 para. 29 (18 September 2020):
"where the Commissioner is satisfied that no person carrying on a trade, profession or business
in Hong Kong has at any time wholly or partly owned the property in respect of which the sum
is paid". Then s. 21A (1) (b) (ii) applies "30%" (receipts on or after 1 April 2003).
The held 2025 and 2026 s. 21A texts are identical. The input records that statutory finding;
it is an exception, and does not confirm the general royalty rule or a private ownership claim. -/
def royaltyNoHKOwnershipFinding (g : CanonGlobal) (i : Nat) : Bool :=
  let ps := TaxKernel.K.«paymentsAbroad».arr (Salaries.jget g.raw "company")
  let p := (ps[i]?).getD Lean.Json.null
  Salaries.jflag p "commissionerSatisfiedNoHKOwnership" == some true

def royaltyProfitAt (g : CanonGlobal) (i : Nat) (p : Payment) : Int :=
  if royaltyNoHKOwnershipFinding g i then pos p.amount * 3 / 10 else royaltyProfit p

def royaltyCharges (g : CanonGlobal) : List Charge :=
  g.company.paymentsAbroad.zipIdx.filterMap fun (p, i) =>
    if p.kind == .royalty then
      some (charge (if p.toCompany then .cit else .pit) "Profits tax on royalties of non-residents (charged in the payer's name)" p.amount
        (fun _ => royaltyProfitAt g i p) (fun b => (royaltyRetentionSchedule p).tax {} b)
        (event := s!"payment {i + 1} ({p.kind.name})") (bearer := .withheld)
        (statute := "IRO (Cap. 112) s. 15 (1) (b), s. 20B, s. 21A (1) (30 %; associate rule), s. 14 and Sch. 1 / 8 ordinary rates retained on payment; IRD two-tier FAQ Q15-16: recipient-wide election and first-tier allocation not determined" ++ (if royaltyNoHKOwnershipFinding g i then "; s. 21A (1) (a) proviso: Commissioner satisfied no prior ownership by a Hong Kong business; 30 % deemed profit under (b) (ii)" else "")))
    else none


/-- IRO (Cap. 112) s. 100 (2) and Sch. 43, the year of assessment 2025/26 (added by the Inland Revenue (Amendment) Ordinance
2026, No. 2 of 2026 s. 6, gazetted 22.5.2026; HKLII version 2026-05-22): profits tax reduced by the lesser of 100 % of the tax
and $3,000. Sch. 43 lists no later year: the key labelled 2025 (YA 2025/26) only (2025 fix, builder 6). -/
def sch43Cut (t : Int) : Int := min (pos t) 3000
def sch43 (g : CanonGlobal) (ch : Charge) : Charge :=
  if g.year != 2025 then ch else
  let r := sch43Cut ch.due
  { ch with credit := ch.credit + r, due := ch.due - r,
            statute := ch.statute ++ "; s. 100 (2), Sch. 43 (2025/26): reduced by the lesser of 100 % and $3,000 (Ord. 2 of 2026)" }

/-- IRO s. 17 (1) (h), (i), (k), unchanged on both year keys; official IRD
MPF FAQ Q17: "restricted to 15% of the total emoluments of the employee" and
prior allowed provisions "cannot be deducted again in the year of payment".
Each record aggregates all regular MPF payments/provisions for one employee/period.
Fractional caps and the joint positive-prior/over-cap allocation are not priced. -/
def employeeMpfExpenseAdjustment (r : Lean.Json) : Option (Int × Int) :=
  match (Salaries.jget r "emolumentsInPeriod").getNat?,
      (Salaries.jget r "regularContributionsPaid").getNat?,
      (Salaries.jget r "provisionsForRegularContributions").getNat?,
      (Salaries.jget r "paidAmountsPreviouslyAllowedAsProvision").getNat? with
  | .ok emoluments, .ok paid, .ok provision, .ok prior =>
      let gross := paid + provision
      let cap := emoluments * 15 / 100
      if Salaries.jstr (Salaries.jget r "employeeId") == "" || emoluments % 20 != 0 || prior > paid then none
      else if prior == 0 then some (Int.ofNat gross, Int.ofNat (gross - cap))
      else if gross <= cap then some (Int.ofNat gross, Int.ofNat prior)
      else none
  | _, _, _, _ => none

/-- Actual already-expensed regular MPF costs, reconciled to this company's profit.
Only the supplied full assessment/basis year, no prior duplicate add-back and one
distinct aggregate per employee are supported. No deduction is made a second time. -/
def employerMpfExpenseAdjustment (g : CanonGlobal) : Option Int :=
  let co := Salaries.jget g.raw "company"
  let r := Salaries.jget co "regularMpfEmployerExpenses"
  let ya := if g.year == 2025 then "2025/26" else if g.year == 2026 then "2026/27" else ""
  match (Salaries.jget r "profitAfterTheseExpenses").getNat?,
      (Salaries.jget r "amountChargedInProfit").getNat?,
      (Salaries.jget r "amountAlreadyAddedBackForTheseExpenses").getNat?,
      Salaries.jget r "employees" with
  | .ok profit, .ok charged, .ok already, .arr employees =>
      let rs := employees.toList
      let ids := rs.map (fun e => Salaries.jstr (Salaries.jget e "employeeId"))
      let parsed := rs.map employeeMpfExpenseAdjustment
      let costs := parsed.filterMap id
      if ya == "" || Salaries.jstr (Salaries.jget r "yearOfAssessment") != ya ||
          Salaries.jstr (Salaries.jget r "periodStart") != s!"{g.year}-04-01" ||
          Salaries.jstr (Salaries.jget r "periodEnd") != s!"{g.year + 1}-03-31" ||
          Int.ofNat profit != g.company.profit || already != 0 ||
          Salaries.jnum (Salaries.jget co "addBacks") != 0 ||
          ids.eraseDups.length != ids.length || parsed.any (fun p => p.isNone) ||
          costs.foldl (fun total p => total + p.1) 0 != Int.ofNat charged then none
      else some (costs.foldl (fun total p => total + p.2) 0)
  | _, _, _, _ => none

def employerMpfAdjustedCompany (g : CanonGlobal) : Company :=
  { g.company with profit := g.company.profit + (employerMpfExpenseAdjustment g).getD 0 }

def employerMpfStatute (g : CanonGlobal) : String :=
  if (employerMpfExpenseAdjustment g).isSome then
    "; s. 17 (1) (h), (i), (k): per-employee same-period regular MPF payment/provision 15% cap and actual prior-allowed payment exclusion; reconciled already-expensed costs; whole-dollar-cap and disjoint history/excess subset" else ""

/-- For a partly allowed original block, positive booked principal is priced only
when actual accounting/history identifies all of it as previously allowed principal.
No booked unallowed principal is excluded from company profit by this subset. -/
def rorAllowedInclusionIdentified (r : Lean.Json) (allowed included : Nat) : Bool :=
  if included == 0 then true else
    match (Salaries.jget r "previouslyAllowedContributionRefundIncludedInProfit").getNat? with
    | .ok actual => actual == included && included <= allowed
    | _ => false

/-- IRO s. 15 (1) (h), unchanged on both year keys; official IRD MPF FAQ Q13:
"any employer's contributions that are repaid to the employer are taxable" if
previously allowed. The statute limits the deemed receipt to sums allowed under Part 4.
A fully allowed identified original contribution block supports any actual principal
refund within that block. Partial prior allowance requires full original repayment and
zero book inclusion or actual identification of all booked principal as previously
allowed principal; unidentified allocation and booked investment excess are unpriced. -/
def rorEmployerRefundAggregateAdjustment (g : CanonGlobal) : Option Int :=
  let co := Salaries.jget g.raw "company"
  let r := Salaries.jget co "recognisedRorMpfTransitionWindUpReceipt"
  let ya := if g.year == 2025 then "2025/26" else if g.year == 2026 then "2026/27" else ""
  match (Salaries.jget r "profitAfterTheseReceipts").getNat?,
      (Salaries.jget r "contributionsRefunded").getNat?,
      (Salaries.jget r "originalContributionsRepresentedByRefund").getNat?,
      (Salaries.jget r "originalContributionsAllowedUnderPart4").getNat?,
      (Salaries.jget r "contributionRefundIncludedInProfit").getNat?,
      (Salaries.jget r "excessRecoupmentReceived").getNat?,
      (Salaries.jget r "excessRecoupmentIncludedInProfit").getNat?,
      (Salaries.jget r "totalReceived").getNat?,
      (Salaries.jget r "theseReceiptsAlreadyAdjustedForTax").getNat? with
  | .ok profit, .ok refunded, .ok original, .ok allowed, .ok included,
      .ok excess, .ok excessIncluded, .ok total, .ok adjusted =>
      if ya == "" || Salaries.jstr (Salaries.jget r "yearOfAssessment") != ya ||
          Salaries.jstr (Salaries.jget r "schemeType") != "recognisedOccupationalRetirement" ||
          Salaries.jstr (Salaries.jget r "schemeJurisdiction") != "HK" ||
          Salaries.jstr (Salaries.jget r "windUpContext") != "mpfTransition" ||
          Int.ofNat profit != g.company.profit || refunded > original || allowed > original ||
          (allowed < original && (refunded != original || !rorAllowedInclusionIdentified r allowed included)) ||
          included > refunded || excessIncluded != 0 || total != refunded + excess || adjusted != 0 ||
          Salaries.jnum (Salaries.jget co "addBacks") != 0 ||
          Salaries.jnum (Salaries.jget co "exemptIncome") != 0 then none
      else some (Int.ofNat ((if allowed == original then refunded else allowed) - included))
  | _, _, _, _, _, _, _, _, _ => none

/-- Actual historical contribution blocks, no proportional allocation of allowances.
IRO s. 15 (1) (h): "but only to the extent that the sums are allowed as deductions".
A partly allowed original block is supported only on full repayment with identified
previously allowed booked principal, or zero inclusion; partial returned allocation is unpriced. -/
structure RorContributionBlock where
  original : Nat
  allowed : Nat
  refunded : Nat
  included : Nat
  additional : Int

def rorContributionBlock (r : Lean.Json) : Option RorContributionBlock :=
  match (Salaries.jget r "originalContributions").getNat?,
      (Salaries.jget r "originalContributionsAllowedUnderPart4").getNat?,
      (Salaries.jget r "contributionsRefunded").getNat?,
      (Salaries.jget r "contributionRefundIncludedInProfit").getNat? with
  | .ok original, .ok allowed, .ok refunded, .ok included =>
      if refunded > original || allowed > original || included > refunded ||
          (allowed == 0 && included != 0) ||
          (allowed != 0 && allowed != original &&
            (refunded != original || !rorAllowedInclusionIdentified r allowed included)) then none
      else some { original := original, allowed := allowed, refunded := refunded, included := included, additional := if allowed == 0 then 0 else Int.ofNat ((if allowed == original then refunded else allowed) - included) }
  | _, _, _, _ => none

def rorEmployerRefundBlocksAdjustment (g : CanonGlobal) : Option Int :=
  let co := Salaries.jget g.raw "company"
  let r := Salaries.jget co "recognisedRorMpfTransitionWindUpReceipt"
  let ya := if g.year == 2025 then "2025/26" else if g.year == 2026 then "2026/27" else ""
  match (Salaries.jget r "profitAfterTheseReceipts").getNat?,
      (Salaries.jget r "contributionsRefunded").getNat?,
      (Salaries.jget r "originalContributionsRepresentedByRefund").getNat?,
      (Salaries.jget r "originalContributionsAllowedUnderPart4").getNat?,
      (Salaries.jget r "contributionRefundIncludedInProfit").getNat?,
      (Salaries.jget r "excessRecoupmentReceived").getNat?,
      (Salaries.jget r "excessRecoupmentIncludedInProfit").getNat?,
      (Salaries.jget r "totalReceived").getNat?,
      (Salaries.jget r "theseReceiptsAlreadyAdjustedForTax").getNat?,
      Salaries.jget r "originalContributionBlocks" with
  | .ok profit, .ok refunded, .ok original, .ok allowed, .ok included,
      .ok excess, .ok excessIncluded, .ok total, .ok adjusted, .arr entries =>
      let rs := entries.toList
      let ids := rs.map (fun e => Salaries.jstr (Salaries.jget e "originalContributionBlockId"))
      let parsed := rs.map rorContributionBlock
      let blocks := parsed.filterMap id
      if ya == "" || Salaries.jstr (Salaries.jget r "yearOfAssessment") != ya ||
          Salaries.jstr (Salaries.jget r "schemeType") != "recognisedOccupationalRetirement" ||
          Salaries.jstr (Salaries.jget r "schemeJurisdiction") != "HK" ||
          Salaries.jstr (Salaries.jget r "windUpContext") != "mpfTransition" ||
          Int.ofNat profit != g.company.profit || refunded > original || allowed > original ||
          included > refunded || excessIncluded != 0 || total != refunded + excess || adjusted != 0 ||
          Salaries.jnum (Salaries.jget co "addBacks") != 0 ||
          Salaries.jnum (Salaries.jget co "exemptIncome") != 0 ||
          rs.isEmpty || ids.any (fun k => k == "") || ids.eraseDups.length != ids.length ||
          parsed.any (fun p => p.isNone) ||
          blocks.foldl (fun n b => n + b.original) 0 != original ||
          blocks.foldl (fun n b => n + b.allowed) 0 != allowed ||
          blocks.foldl (fun n b => n + b.refunded) 0 != refunded ||
          blocks.foldl (fun n b => n + b.included) 0 != included then none
      else some (blocks.foldl (fun n b => n + b.additional) 0)
  | _, _, _, _, _, _, _, _, _, _ => none

/-- Independently sufficient aggregate facts keep their original treatment.
Detailed history is used only where the aggregate cannot identify the refunded allowance. -/
def rorEmployerRefundAdjustment (g : CanonGlobal) : Option Int :=
  match rorEmployerRefundAggregateAdjustment g with
  | some amount => some amount
  | none => rorEmployerRefundBlocksAdjustment g

def companyAfterRetirementRecords (g : CanonGlobal) : Company :=
  let co := employerMpfAdjustedCompany g
  { co with profit := co.profit + (rorEmployerRefundAdjustment g).getD 0 }

def rorEmployerRefundStatute (g : CanonGlobal) : String :=
  if (rorEmployerRefundAggregateAdjustment g).isNone && (rorEmployerRefundBlocksAdjustment g).isSome then
    "; s. 15 (1) (h): distinct original employer ROR contribution histories reconcile the receipt; only actual refunded previously allowed principal not already in profit added; no proportional allowance allocation or booked unallowed-principal exclusion"
  else if (rorEmployerRefundAdjustment g).isSome then
    let r := Salaries.jget (Salaries.jget g.raw "company") "recognisedRorMpfTransitionWindUpReceipt"
    if Salaries.jnum (Salaries.jget r "contributionsRefunded") < Salaries.jnum (Salaries.jget r "originalContributionsRepresentedByRefund") then
      "; s. 15 (1) (h): actual partial employer ROR principal refund from a fully previously allowed identified original block; only refunded principal not already included in company profit added; partial-allowance allocation and booked investment excess unpriced"
    else if Salaries.jnum (Salaries.jget r "originalContributionsAllowedUnderPart4") < Salaries.jnum (Salaries.jget r "contributionsRefunded") then
      if Salaries.jnum (Salaries.jget r "contributionRefundIncludedInProfit") > 0 then
        "; s. 15 (1) (h): full original employer ROR contribution refund with actual partial prior Part 4 allowance; only previously allowed principal not already in profit added; actual history identifies all booked principal as previously allowed; unallowed principal is not excluded from profit"
      else "; s. 15 (1) (h): full original employer ROR contribution block refunded; only actual prior Part 4 allowance is a deemed additional receipt when refund not in book profit; partial principal/inclusion allocation and booked investment excess unpriced"
    else "; s. 15 (1) (h): actual fully allowed employer ROR contribution block fully refunded on MPF-transition wind-up; only the principal not already included in company profit added; partial history/refunds and investment excess in profit unpriced" else ""

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", id := some CnhkGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [sch43 g (cit.citCharge (companyAfterRetirementRecords g) (citStatute ++ employerMpfStatute g ++ rorEmployerRefundStatute g))]
       ++ wht.charges g.company
       ++ royaltyCharges g }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["global minimum tax (Cap. 112 Part 4AA, from 2025) not modelled"] else [])
  ++ (if Salaries.jget (Salaries.jget g.raw "company") "regularMpfEmployerExpenses" == Lean.Json.null then []
    else match employerMpfExpenseAdjustment g with
      | some amount => [s!"IRO s. 17 regular MPF employer expenses: {amount} added back from already-expensed employee/period costs; actual book-profit, expense inclusion, payment/provision and prior-allowed history supplied; fractional caps, joint positive-prior/over-cap allocation, other basis periods and special contributions not computed"]
      | none => ["IRO s. 17 regular MPF employer expense record unpriced: exact current year/full period, nonnegative amounts and matched book profit, charged-total reconciliation, zero prior duplicate add-back, distinct employee aggregates and whole-dollar caps required; joint positive-prior/over-cap, other basis periods and special/nonregular contributions not computed; ordinary profits tax retained"])


  ++ (if Salaries.jget (Salaries.jget g.raw "company") "recognisedRorMpfTransitionWindUpReceipt" == Lean.Json.null then []
    else match rorEmployerRefundAdjustment g with
      | some amount =>
          if (rorEmployerRefundAggregateAdjustment g).isNone then
            [s!"IRO s. 15 (1) (h) employer ROR identified contribution histories: {amount} previously allowed refunded principal not already in profit added; distinct original/allowance/refund/inclusion histories reconcile actual outer totals; a partly allowed block requires full original refund with zero inclusion or actual identification of all booked principal as previously allowed; partly allowed partial-refund allocation and booked unallowed principal/investment excess not computed"]
          else
            let r := Salaries.jget (Salaries.jget g.raw "company") "recognisedRorMpfTransitionWindUpReceipt"
            if Salaries.jnum (Salaries.jget r "contributionsRefunded") < Salaries.jnum (Salaries.jget r "originalContributionsRepresentedByRefund") then
              [s!"IRO s. 15 (1) (h) employer ROR partial principal refund: {amount} actual refunded principal not already in profit added; whole identified original contribution block was previously allowed; no proportional allocation of partial prior allowance; booked investment excess not computed"]
            else if Salaries.jnum (Salaries.jget r "originalContributionsAllowedUnderPart4") < Salaries.jnum (Salaries.jget r "contributionsRefunded") then
              if Salaries.jnum (Salaries.jget r "contributionRefundIncludedInProfit") > 0 then
                [s!"IRO s. 15 (1) (h) employer ROR full original refund: {amount} actual previously allowed principal not already in profit added; supplied accounting/history identifies all booked principal as previously allowed; no unallowed principal removed from profit; unidentified mixed inclusion, partial refund allocation and booked investment excess not computed"]
              else [s!"IRO s. 15 (1) (h) employer ROR full original refund: actual prior Part 4 allowance {amount} added as deemed receipt, refund currently not in book profit; unallowed principal is not deducted from profit; partial principal/refund-inclusion allocation and booked investment excess not computed"]
            else [s!"IRO s. 15 (1) (h) employer ROR contribution refund: actual previously allowed full principal receipt {amount} not already included in profit added; same contribution block/full prior allowance and actual receipt/inclusion reconciliation supplied; accrued unpaid, partial refunds/history and investment excess already in profit not computed"]
      | none => ["IRO s. 15 (1) (h) employer ROR refund record unpriced: exact current year, actual recognised HK MPF-transition wind-up, matched nonnegative book profit, actual refund within the identified original contribution block and prior allowance within that block; partial refunds require full prior allowance, partial prior allowance requires full original refund with zero book inclusion or actual identification of all booked principal as previously allowed; receipt/inclusion/zero prior adjustment reconciliation required; otherwise distinct complete originalContributionBlocks with actual reconciled histories required; unidentified mixed inclusion, partial-refund allocation within a partly allowed detailed block and investment excess in profit not computed; ordinary profits tax retained"])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 3000000 } == 330000
-- Sch. 43 (2025/26): $330,000 -> reduced by $3,000; $1,000 -> nil; nothing below zero
#guard sch43Cut (cit.citTax { profit := 3000000 }) == 3000
#guard sch43Cut 1000 == 1000
#guard sch43Cut 0 == 0
#guard sch43Cut (cit.citTax { profit := 36000 }) == 2970
#guard sch43Cut (cit.citTax { profit := 40000 }) == 3000
#guard royaltyTax { kind := .royalty, amount := 1000000 } == 49500
#guard royaltyTax { kind := .royalty, amount := 1000000, toCompany := false } == 45000
#guard royaltyTax { kind := .royalty, amount := 10000000 } == 495000
#guard wht.amount { kind := .dividend, amount := 1000 } == 0

-- O3C literal pins: begin
-- provenance: statute (IRO Cap. 112 s. 21A (1) (a), (b) (ii): royalty to an associate: 100 %; otherwise "30%" deemed profit)
-- 1,000,003 * 3 / 10 = 300,000.9 -> 300,000; stake 50.00 % is not "more than 50 %" (model rule), 50.01 % is
#guard royaltyProfit { kind := .royalty, amount := 1000003, stakeBp := 5000 } == 300000
#guard royaltyProfit { kind := .royalty, amount := 1000003, stakeBp := 5001 } == 1000003
-- provenance: statute (IRO s. 21A (1) (a) proviso, DIPN22 para. 29: Commissioner's finding -> 30 % even for an associate)
#guard royaltyProfitAt { id := "c", entity := .company, household := { id := "c" }, raw := Lean.Json.mkObj [("company", Lean.Json.mkObj [("paymentsAbroad", Lean.Json.arr #[Lean.Json.mkObj [("commissionerSatisfiedNoHKOwnership", Lean.Json.bool true)]])])] } 0 { kind := .royalty, amount := 1000003, stakeBp := 6000 } == 300000
-- provenance: statute (IRO s. 17 (1) (h)-(k), IRD MPF FAQ Q17: deduction "restricted to 15% of the total emoluments")
-- emoluments 1,000,020: cap 1,000,020 * 15 / 100 = 150,003; paid 200,000 -> excess 200,000 - 150,003 = 49,997
-- emoluments 1,000,040: cap 150,006 -> excess 49,994; emoluments 1,000,010 (not a multiple of 20) -> none
#guard employeeMpfExpenseAdjustment (Lean.Json.mkObj [("employeeId", Lean.Json.str "e1"), ("emolumentsInPeriod", Lean.toJson (1000020 : Nat)), ("regularContributionsPaid", Lean.toJson (200000 : Nat)), ("provisionsForRegularContributions", Lean.toJson (0 : Nat)), ("paidAmountsPreviouslyAllowedAsProvision", Lean.toJson (0 : Nat))]) == some (200000, 49997)
#guard employeeMpfExpenseAdjustment (Lean.Json.mkObj [("employeeId", Lean.Json.str "e1"), ("emolumentsInPeriod", Lean.toJson (1000040 : Nat)), ("regularContributionsPaid", Lean.toJson (200000 : Nat)), ("provisionsForRegularContributions", Lean.toJson (0 : Nat)), ("paidAmountsPreviouslyAllowedAsProvision", Lean.toJson (0 : Nat))]) == some (200000, 49994)
#guard employeeMpfExpenseAdjustment (Lean.Json.mkObj [("employeeId", Lean.Json.str "e1"), ("emolumentsInPeriod", Lean.toJson (1000010 : Nat)), ("regularContributionsPaid", Lean.toJson (200000 : Nat)), ("provisionsForRegularContributions", Lean.toJson (0 : Nat)), ("paidAmountsPreviouslyAllowedAsProvision", Lean.toJson (0 : Nat))]) == none
-- O3C literal pins: end

end CnhkGlobal.Corporate
