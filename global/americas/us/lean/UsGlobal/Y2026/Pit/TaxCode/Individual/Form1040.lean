import UsGlobal.Y2026.Pit.TaxCode.Individual.A.AGI
import UsGlobal.Y2026.Pit.TaxCode.Individual.A.SelfEmployment
import UsGlobal.Y2026.Pit.TaxCode.Individual.B.Deductions
import UsGlobal.Y2026.Pit.TaxCode.Individual.C.AMT
import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Ordering
import Lean.Data.Json

/-!
# The whole return, in Form 1040 order (tax year 2025)

Groups A–D each copied one part of the Code. This file joins them in the order the Code and the form compute:
adjusted gross income (A), deductions and taxable income (B), the tax and the alternative minimum tax (C), credits
(D), then the other taxes on Schedule 2 (self-employment tax, additional Medicare tax, net investment income tax).
Nothing here changes a provision; where a group needs a fact the shared `Household` does not carry, the default the
group documents is used and noted below.

Assumptions made only here:
* §25B contributions are split evenly between spouses on a joint return, and none were distributed.
* Social Security and Medicare taxes for §24(d)(2) are the employee's 7.65% of wages (up to the wage base) plus half the
  self-employment tax.
* §36B household income is AGI plus tax-exempt interest plus untaxed Social Security benefits (§36B(d)(2)(B)).
* No advance premium tax credit, foreign tax credit, or excluded foreign income.
-/

namespace TaxCode26.Individual

open Lean

structure Line where
  agi : Int
  taxableSocialSecurity : Int
  standardDeduction : Int
  itemized : Int
  deduction : Int
  belowTheLine : Int
  qbiDeduction : Int
  taxableIncome : Int
  regularTax : Int
  amt : Int
  taxBeforeCredits : Int
  nonrefundableCredits : Int
  incomeTaxAfterCredits : Int   -- Form 1040 line 22
  seTax : Int
  additionalMedicare : Int
  niit : Int
  totalTax : Int                -- line 24
  refundableCredits : Int
  netTax : Int                  -- line 24 minus refundable credits (negative: a refund beyond withholding)
  ctc : Int
  odc : Int
  actc : Int
  eitc : Int
  cdcc : Int
  aotc : Int
  llc : Int
  saver : Int
  ptc : Int
  deriving Repr, ToJson

def ficaEmployee (h : Household) : Int :=
  -- Y2026: contribution and benefit base 184,500 (SSA, FR 2025-19763)
  bp (min (A.headWages h) 184500) 620 + bp (min h.wagesSpouse 184500) 620 + bp h.wages 145

/-- Schedule C profit counts as qualified business income, less the deductible part of self-employment tax
(Reg. §1.199A-3(b)(1)(vi)). The business is assumed not to be a specified service business; `h.qbi` carries any other QBI. -/
def withScheduleCQbi (h : Household) : Household :=
  if h.seIncome = 0 && h.seIncomeSpouse = 0 then h else
    { h with
      qbi := h.qbi + (h.seIncome - A.halfSeTax h),
      activeQbi := h.activeQbi.map (fun q => q + (h.seIncome - A.halfSeTax h)) } -- IRC199A(i)(2)(B), active ScheduleC

def form1040With (f : B.Facts) (h0 : Household) : Line :=
  let h := withScheduleCQbi h0
  let agi := A.agi h
  let ss := A.taxableSocialSecurity h
  let std := B.standardDeduction h f
  let itm := B.itemized h agi f
  let ded := B.deduction h agi f
  -- Y2026: the standard path includes the 170(p) deduction
  let itemizing := match f.electItemize with | some e => e | none => decide (itm > std + B.nonItemizerCharity26 h agi)
  let btl := B.belowTheLine h agi f
  let tbq := B.taxableBeforeQbi h agi f
  let qbi := B.qbiDeduction h tbq (B.netCapitalGain h) f
  let ti := B.taxableIncome h agi f
  let qdcg := B.netCapitalGain h
  let regular := C.regularTax h.filing ti qdcg
  let salt := if itemizing then B.saltDeduction h (B.magi agi f) else 0
  let senior := B.seniorDeduction h (B.magi agi f) f
  let amt := C.amtForReturn h.filing ti salt (if itemizing then 0 else std) senior qdcg
  let before := regular + amt
  let se := A.seTax h
  let half := A.halfSeTax h
  let earned := h.wages + h.seIncome - half
  -- §25B(c): only eligible individuals (age 18+, not claimed as a dependent; `Person` does not track student status).
  let saverPeople : List (Int × Int) :=
    let raw : List (Int × Nat) :=
      if h.filing == .mfj then
        [(h.retirementContributions / 2, h.head.age),
         (h.retirementContributions - h.retirementContributions / 2, (h.spouse.map (·.age)).getD 0)]
      else [(h.retirementContributions, h.head.age)]
    raw.filterMap fun (c, age) =>
      if D.saverEligible age h.canBeClaimedAsDependent false then some (c, 0) else none
  let ctx : D.CreditContext :=
    { agi := agi, magiCtc := agi, magiEducation := agi, agiSaver := agi,
      householdIncome := agi + h.taxExemptInterest + (h.socialSecurity - ss),
      earnedIncome := earned,
      earnedHead := A.headWages h + A.headSeIncome h - A.halfSeTaxHead h,
      earnedSpouse := h.wagesSpouse + h.seIncomeSpouse - A.halfSeTaxSpouse h,
      taxBeforeCredits := before, socialSecurityTaxes := ficaEmployee h + half, saverPeople := saverPeople }
  let cr := D.credits2025 h ctx
  let addl := A.additionalMedicare h
  let niit := A.niit h agi
  let after := before - cr.nonrefundableCredits
  let total := after + se + addl + niit
  { agi := agi, taxableSocialSecurity := ss, standardDeduction := std, itemized := itm, deduction := ded,
    belowTheLine := btl, qbiDeduction := qbi, taxableIncome := ti, regularTax := regular, amt := amt,
    taxBeforeCredits := before, nonrefundableCredits := cr.nonrefundableCredits, incomeTaxAfterCredits := after,
    seTax := se, additionalMedicare := addl, niit := niit, totalTax := total, refundableCredits := cr.refundableCredits,
    netTax := total - cr.refundableCredits, ctc := cr.ctc, odc := cr.odc, actc := cr.actc, eitc := cr.eitc,
    cdcc := cr.cdcc, aotc := cr.aotcNonref + cr.aotcRef, llc := cr.llc, saver := cr.saver, ptc := cr.ptc }

/-- The tax a return finally owes or is refunded: total tax less refundable credits (`netTax`). -/
def Line.net (l : Line) : Int := l.netTax

/-- §63(e): the taxpayer may elect to itemize even when itemized deductions are smaller than the standard deduction
(Form 1040 instructions: "you may benefit from itemizing ... if you are subject to the AMT"). The return is computed
both ways and the cheaper one kept; on a tie, the larger deduction. -/
def form1040 (h : Household) : Line :=
  let byDefault := form1040With {} h
  let other := form1040With { electItemize := some (byDefault.itemized ≤ byDefault.standardDeduction) } h
  if other.net < byDefault.net then other else byDefault

-- §25B(c): Saver's credit requires age 18+ and not claimed as a dependent.
-- provenance: statute (26 U.S.C. § 25B(c))
#guard (form1040 { filing := .single, head := { age := 17 }, wages := 30000, retirementContributions := 2000 }).saver == 0
#guard (form1040 { filing := .single, head := { age := 20 }, canBeClaimedAsDependent := true, wages := 30000, retirementContributions := 2000 }).saver == 0
#guard (form1040 { filing := .single, head := { age := 18 }, wages := 30000, retirementContributions := 2000 }).saver == 200
#guard (form1040 { filing := .mfj, head := { age := 22 }, spouse := some { age := 17 }, wages := 45000, retirementContributions := 4000 }).saver == 1000

end TaxCode26.Individual
