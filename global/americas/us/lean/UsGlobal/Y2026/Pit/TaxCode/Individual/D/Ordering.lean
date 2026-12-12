import UsGlobal.Y2026.Pit.TaxCode.Individual.D.ChildTaxCredit
import UsGlobal.Y2026.Pit.TaxCode.Individual.D.EarnedIncome
import UsGlobal.Y2026.Pit.TaxCode.Individual.D.DependentCare
import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Education
import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Saver
import UsGlobal.Y2026.Pit.TaxCode.Individual.D.PremiumTaxCredit

/-!
# Ordering credits against tax (Form 1040 lines 19–21, 27–31), tax year 2025

§26(a): "The aggregate amount of credits allowed by this subpart [A: nonrefundable personal credits] ... shall not
exceed" regular tax (less the foreign tax credit) plus the AMT. The statute fixes only the aggregate; the order in
which the individual credits use up the limit comes from the forms, and it matters for the CTC because the unused
part of the CTC is what becomes refundable (§24(d)(1)).

The forms' order (2025):
1. foreign tax credit (Schedule 3 line 1; the CDCC's Credit Limit Worksheet subtracts it);
2. child and dependent care credit (Schedule 3 line 2; Form 2441 Credit Limit Worksheet: Form 1040 line 18 minus
   Schedule 3 line 1);
3. education credits (Schedule 3 line 3; Form 8863 Credit Limit Worksheet: line 18 minus Schedule 3 lines 1, 2,
   6d, 6l);
4. saver's credit (Schedule 3 line 4);
5. CTC and ODC (Form 1040 line 19; Schedule 8812 Credit Limit Worksheet A: line 18 minus Schedule 3 lines 1, 2,
   3, 4, 5b, 6d, 6f, 6l, 6m).
So although the CTC sits on line 19, ABOVE the Schedule 3 total on line 20, it is computed LAST.
Refundable (lines 27–31): EIC (27), ACTC (28), AOTC refundable part (29), net PTC (Schedule 3 line 9 → 31). Excess
advance PTC is a tax (Schedule 2 line 1a), returned separately.
-/

namespace TaxCode26.Individual.D
open TaxCode26.Individual

/-- Credits before the §26(a) limit. -/
structure CreditInputs where
  foreignTax : Int := 0     -- §27 (Schedule 3 line 1), outside this group; an input
  cdcc : Int := 0
  educationNonref : Int := 0
  saver : Int := 0
  /-- §22 credit for the elderly (Schedule 3 line 6d; harness copy, round 12) -/
  elderly : Int := 0
  ctc : Int := 0            -- §24 after the phase-out (Schedule 8812 line 12)
  actcCap : Int := 0        -- §24(d)(1)(A) with (h)(5) (statute) — or n × $1,700 for the form's version
  actcX : Int := 0          -- §24(d)(1)(B)
  eic : Int := 0
  aotcRefundable : Int := 0
  ptcNet : Int := 0         -- credit minus advance payments, if positive (§36B(f)(1))
  deriving Repr

structure CreditResult where
  foreignTax : Int
  cdcc : Int
  education : Int
  saver : Int
  ctcUsed : Int
  actc : Int
  nonrefundable : Int       -- Form 1040 line 21
  refundable : Int          -- lines 27 + 28 + 29 + 31 (this group's)
  deriving Repr, DecidableEq

/-- One nonrefundable credit against the tax left: the amount used. -/
def used (left credit : Int) : Int := min (pos credit) (pos left)

/-- Several nonrefundable credits in order: the total used. -/
def useAll : Int → List Int → Int
  | _, [] => 0
  | l, c :: cs => used l c + useAll (l - used l c) cs

def othersOf (c : CreditInputs) : List Int := [c.foreignTax, c.cdcc, c.educationNonref, c.saver, c.elderly]

/-- The forms' order: foreign tax credit, CDCC, education, saver's, then CTC/ODC. -/
def applyCreditsDetail (tax : Int) (c : CreditInputs) : CreditResult :=
  let f := used tax c.foreignTax
  let d := used (tax - f) c.cdcc
  let e := used (tax - f - d) c.educationNonref
  let s := used (tax - f - d - e) c.saver
  let o := useAll tax (othersOf c)
  let k := used (tax - o) c.ctc
  let actc := pos (min c.actcCap (min c.actcX (pos c.ctc - k)))
  { foreignTax := f, cdcc := d, education := e, saver := s, ctcUsed := k, actc := actc,
    nonrefundable := o + k,
    refundable := actc + pos c.eic + pos c.aotcRefundable + pos c.ptcNet }

/-- `applyCredits tax c = (nonrefundable credits used, refundable credits)`. -/
def applyCredits (tax : Int) (c : CreditInputs) : Int × Int :=
  ((applyCreditsDetail tax c).nonrefundable, (applyCreditsDetail tax c).refundable)

/-- The other order (CTC first, as the line numbers would suggest), for comparison. -/
def applyCreditsCtcFirst (tax : Int) (c : CreditInputs) : Int × Int :=
  let k := used tax c.ctc
  let o := useAll (tax - k) (othersOf c)
  let actc := pos (min c.actcCap (min c.actcX (pos c.ctc - k)))
  (o + k, actc + pos c.eic + pos c.aotcRefundable + pos c.ptcNet)

/-! ## Everything from one household -/

/-- What this group takes as given: AGI and the MAGI variants (computed by other groups), earned income, tax before
credits (Form 1040 line 18), and facts `Household` does not record. -/
structure CreditContext where
  agi : Int
  magiCtc : Int              -- §24(b)(1): AGI + §§911, 931, 933 exclusions
  magiEducation : Int        -- §25A(d)(2): same additions
  agiSaver : Int             -- §25B(e): AGI without §§911, 931, 933
  householdIncome : Int      -- §36B(d)(2)
  earnedIncome : Int         -- §32(c)(2) (also §24(d))
  earnedHead : Int           -- §21(d) per spouse
  earnedSpouse : Int
  taxBeforeCredits : Int     -- Form 1040 line 18
  taxpayerSSN : Bool := true -- §24(h)(7)(A)(i)
  socialSecurityTaxes : Int := 0  -- §24(d)(2)
  foreignTaxCredit : Int := 0
  dependentCareExcluded : Int := 0  -- §129
  llcExpenses : Int := 0
  saverPeople : List (Int × Int) := []  -- (contributions, distributions) per eligible individual
  aptc : Int := 0
  kiddieTax : Bool := false

/-- **IRC §22 credit for the elderly** (harness copy, round 12; unindexed): 15 % of $5,000 ($7,500 for a joint return
with two individuals aged 65 or over) less one-half of AGI over $7,500 / $10,000; no nontaxable pensions or
disability in the household model (§22(c)(3)); taken with the other Schedule 3 credits before the CTC (Credit Limit
Worksheet A). Whole dollars, half up. -/
def elderly2025 (h : Household) (agi : Int) : Int :=
  let q : Nat := (if h.head.age ≥ 65 then 1 else 0) + (match h.spouse with | some s => if s.age ≥ 65 then 1 else 0 | none => 0)
  if q = 0 || h.filing == .mfs then 0 else
  let joint := h.filing == .mfj || h.filing == .qss
  let initial : Int := if joint && q = 2 then 7500 else 5000
  let red := pos (agi - (if joint then 10000 else 7500))
  roundDollar (15 * pos (2 * initial - red)) 200

/-- All the group's credits for a household, filled into `Return`'s credit fields. -/
def credits2025 (h : Household) (x : CreditContext) : Return :=
  let counts := householdCtcCounts h x.taxpayerSSN
  let ctc := ctcAfterPhaseout h.filing x.magiCtc counts
  let eic := eic2025 h x.earnedIncome x.agi
  -- 26 U.S.C. § 21(a)(2) as amended by Pub. L. 119-21 § 70405(a) (taxable years beginning after 31 Dec 2025): 50 %
  -- reduced to 35 % above $15,000 and to 20 % above $75,000 ($150,000 joint); was cdcc2025 (35 %/20 %) until 11 Dec 2026
  let cd := cdcc2026 h.filing (careIndividuals h) h.childCareExpenses x.dependentCareExcluded x.earnedHead
    x.earnedSpouse x.agi
  let edu := education2025 h.filing x.magiEducation h.qualifiedTuition x.llcExpenses x.kiddieTax
  let sv := saverCredit h.filing x.agiSaver x.saverPeople
  let size := h.persons + h.dependents.length
  -- §36B(c)(1)(C): a married taxpayer is an applicable taxpayer only on a joint return (the Treas. Reg.
  -- §1.36B-2(b)(2)(ii) abuse/abandonment relief is not modelled); §36B(c)(1)(D): no credit to an individual for
  -- whom a §151 deduction is allowable to another taxpayer.
  let ptc := if h.filing = .mfs ∨ h.canBeClaimedAsDependent then 0 else
    ptc2026 (fpl2025 size) h.benchmarkPremium h.marketplacePremium x.householdIncome
  let r := applyCreditsDetail x.taxBeforeCredits
    { foreignTax := x.foreignTaxCredit, cdcc := cd, educationNonref := edu.aotcNonrefundable + edu.llc,
      saver := sv, elderly := elderly2025 h x.agi, ctc := ctc, actcCap := actcCapA h.filing x.magiCtc counts,
      actcX := actcEarnedAmount counts x.earnedIncome x.socialSecurityTaxes eic,
      eic := eic, aotcRefundable := edu.aotcRefundable, ptcNet := pos (ptc - x.aptc) }
  let childPart := min r.ctcUsed (pos (ctcPerChild * counts.children - ctcReduction h.filing x.magiCtc))
  { nonrefundableCredits := r.nonrefundable, refundableCredits := r.refundable,
    ctc := childPart, odc := r.ctcUsed - childPart, actc := r.actc, eitc := eic, cdcc := r.cdcc,
    aotcNonref := min r.education edu.aotcNonrefundable, aotcRef := edu.aotcRefundable,
    llc := r.education - min r.education edu.aotcNonrefundable, saver := r.saver, ptc := ptc }

/-! ## Tests -/

-- A family the size of Form 8962's examples is not given numerically; these check the mechanics.
-- $3,000 of tax, $600 CDCC, $4,400 CTC for two children, $6,000 earned-income amount: CDCC first ($600), then
-- $2,400 of CTC; $2,000 of CTC unused, refundable up to the $3,400 cap: ACTC $2,000.
-- End to end (consistency, not an IRS example): head of household, children 5 and 8, wages $30,000, $4,000 of
-- child care, $1,000 of tax before credits. CDCC 27% × $4,000 = $1,080 uses the whole $1,000 of tax, so none of
-- the $4,400 CTC is used and $3,400 (2 × $1,700) is refundable; EIC: Pub. 596 (2025) row $30,000–$30,050, single/
-- HOH, 2 children, "5,746".
def exampleHousehold : Household :=
  { filing := .hoh, head := ⟨34, false⟩, dependents := [{ age := 5 }, { age := 8 }], wages := 30000,
    childCareExpenses := 4000 }
def exampleContext : CreditContext :=
  { agi := 30000, magiCtc := 30000, magiEducation := 30000, agiSaver := 30000, householdIncome := 30000,
    earnedIncome := 30000, earnedHead := 30000, earnedSpouse := 0, taxBeforeCredits := 1000 }
-- (Review) §36B(c)(1)(C)/(D): no PTC on a separate return or for someone another taxpayer can claim.
def ptcSeparateReturn : Household :=
  { filing := .mfs, head := ⟨40, false⟩, spouse := some ⟨40, false⟩, benchmarkPremium := 8000,
    marketplacePremium := 8000 }
def ptcSingleReturn : Household :=
  { filing := .single, head := ⟨40, false⟩, benchmarkPremium := 8000, marketplacePremium := 8000 }
/-! ## Properties -/

end TaxCode26.Individual.D
