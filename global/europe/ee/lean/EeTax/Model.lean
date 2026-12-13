import TaxKernel
import EeTax.Params
import TaxKernel.WellFormed

/-!
# Estonia 2025: one resident's annual income tax (TuMS), in cents

Composition from kernel parts: `Taper` (§ 23 basic exemption withdrawn between 14 400 and 25 200 euro of "tulu"),
`Schedule.flat` (§ 4(1) 22 %), `Contribution` (unemployment insurance and II pillar, deductible under § 28^1),
`cappedDeduction`-style caps (§ 28^2, § 28(2)), `Rounding` (half-up to the cent).
-/

namespace EeTax
open TaxKernel

/-- 22 % of a base in cents, half-up to the cent. -/
def tax22 (base : Int) : Int := Rule.unitHalfUp.ofTicks (sched.ticks base)

/-- The § 4(1) tax of a year (20 % to 2024, 22 % from 2025), half-up to the cent. -/
def taxAt (y : Nat) (base : Int) : Int := Rule.unitHalfUp.ofTicks ((Schedule.flat (rateFor y)).ticks base)

/-- `x × num / den` rounded half-up (cents). -/
def mulDiv (x num den : Int) : Int := divR .halfUp (x * num) den

/-- bp share of x, half-up to the cent. -/
def pct (r x : Int) : Int := mulDiv x r BP

/-- Employee unemployment-insurance premium on wages (TKindlS § 40(1) p1, regulation § 1(1)). -/
def uiContribution : Contribution := { name := "töötuskindlustusmakse", sched := Schedule.flat uiEmployee, round := Rule.unitHalfUp }

-- provenance: property (well-formedness of the parameter record)
theorem uiContribution_valid : TaxKernel.Contribution.wf uiContribution = true := by decide

/-- One person's inputs (cents). `rent` is residential rent received; `dividendsEE` are dividends from Estonian
companies that paid the distribution CIT (§ 50), not taxed again (§ 12(2)) but counted in § 23(3) "tulu". -/
structure PIn where
  pensionAge : Bool := false
  fieFullYearStatePensioner : Option Bool := none  -- SMS § 2(5) p2: some b overrides default (pension > 0)
  fieReducedWorkAbility : Bool := false            -- SMS § 2(5) p2: partial or absent work ability
  fieCreditableSocialTaxPaidCents : Int := 0  -- SMS § 2(7): employer or § 6 social tax paid for this person in the year
  boardMember : Bool := false   -- pay is a management-board fee: no unemployment insurance (TKindlS § 3, § 40)
  wages : Int := 0
  business : Int := 0           -- FIE profit after business expenses (§ 14, § 32), before social tax
  pension : Int := 0            -- state pension (§ 19(2))
  interest : Int := 0
  gains : Int := 0
  rent : Int := 0
  dividendsEE : Int := 0
  gifts : Int := 0              -- § 27 (and § 26 training) claims
  pillar3 : Int := 0            -- § 28 III-pillar contributions
  p2Rate : Int := pillar2Default
  year2026 : Bool := false      -- versioned law: the flat 8 400 euro exemption of 2026
  year : Nat := 2025            -- tax year (2022-2025 modelled; round 2)
  extraEx : Int := 0            -- § 23^1 / § 23^4 extra exemptions (2022-2023), set by the household
  deriving Repr, Inhabited

structure POut where
  ui : Int
  p2 : Int
  fieSocial : Int
  fieBase : Int
  bizTaxable : Int
  incomeTaxable : Int   -- taxable income before deductions (no Estonian dividends)
  tulu : Int            -- § 23(2)-(3) income for the taper
  exemption : Int
  dedGifts : Int
  dedP3 : Int
  taxable : Int
  tax : Int
  deriving Repr, Inhabited

/-- FIE (sole trader) social tax and the business income left for income tax: TuMS § 14(5^3)-(5^5), SMS § 2(1) p5
(ceiling 10 × 12 minimum wages), § 2(5) (floor 12 × kuumäär; full-year state pensioner exception in p2), and
§ 2(7) (eligible tax already paid counts toward the floor, not against tax on the actual business base). Returns
(social tax, SMS base, business income for income tax). -/
def fie (noMinimum : Bool) (profit : Int) (y : Nat := 2025) (creditablePaid : Int := 0) : Int × Int × Int :=
  if profit ≤ 0 then (0, 0, 0) else -- TuMS § 35(1): excess expenses carry forward against business income.
  let base0 := profit * fieDivNum / fieDivDen
  let minimumTax := if noMinimum then 0 else pos (pct socialTax (12 * kuumaarFor y) - pos creditablePaid)
  let floorB := mulDiv minimumTax BP socialTax
  let ceilB := fieCeilFor y
  let base := min ceilB (max floorB base0)
  let st := pct socialTax base
  -- § 14(5^4): social tax above the business income is carried forward (§ 35), not set against other income
  let biz := if base = base0 then base0 else pos (profit - st)
  (st, base, biz)

/-- The FIE's II-pillar base: the SMS § 2(1) p5 income itself (KoPS § 11(2^1)), capped, not the § 2(5) minimum. -/
def fieP2Base (profit : Int) (y : Nat := 2025) : Int :=
  if profit ≤ 0 then 0 else min (fieCeilFor y) (profit * fieDivNum / fieDivDen)

/-- The annual computation for one resident (TuMS §§ 12, 23, 23^5, 26-28^2, 4(1)). -/
def person (p : PIn) : POut :=
  let effYear := if p.year2026 then max 2026 p.year else p.year
  let ui := if p.pensionAge || p.boardMember then 0 else uiContribution.amount p.wages
  -- SMS § 2(5) p2: full-year state pension recipient (defaulted from state pension > 0 unless overridden)
  -- or person with partial/absent work ability is exempt from the 12 × kuumäär annual FIE floor.
  let isFullYearStatePensioner := p.fieFullYearStatePensioner.getD (p.pension > 0)
  let noFieMinimum := if effYear ≥ 2025 then isFullYearStatePensioner || p.fieReducedWorkAbility else p.pensionAge
  let fieCredit := if effYear ≥ 2025 then p.fieCreditableSocialTaxPaidCents else 0
  let (fst, fbase, biz) := fie noFieMinimum p.business effYear fieCredit
  let p2rate := if p.pensionAge then 0 else p.p2Rate
  let p2 := pct p2rate p.wages + pct p2rate (fieP2Base p.business effYear)
  let rent80 := p.rent - pct rentDeductionPct p.rent
  let incT := p.wages + biz + p.pension + p.interest + p.gains + rent80
  let tulu := incT + p.dividendsEE
  let ex := if p.pensionAge then pensionAgeExemption
    else if p.year2026 then exemption2026 else (exemptionFor p.year).amount tulu
  let dG := min (pos p.gifts) (min dedCap (pct dedPct (pos incT)))
  let dP := min (pos p.pillar3) (min p3Cap (pct p3Pct (pos incT)))
  let taxable := pos (incT - ui - p2 - dG - dP - ex - pos p.extraEx)
  { ui, p2, fieSocial := fst, fieBase := fbase, bizTaxable := biz, incomeTaxable := incT, tulu,
    -- the exemption actually deducted (never more than the income it is set against; round 2: a non-earning
    -- spouse's unused § 23 amount was reported as an exemption)
    exemption := min (ex + pos p.extraEx) (pos (incT - ui - p2 - dG - dP)), dedGifts := dG, dedP3 := dP, taxable,
    tax := taxAt p.year taxable }

/-- Employee-side compulsory payments of the person (unemployment insurance, II pillar, FIE social tax). -/
def POut.social (o : POut) : Int := o.ui + o.p2 + o.fieSocial

/-- Distribution CIT paid by the company on a net dividend (§ 4(1^1), § 50(1)): D × 22/78. -/
def citOnDividend (d : Int) : Int := mulDiv d citNum citDen

-- SMS § 2(5) p2 & § 7(1), TuMS § 14(5^3): 2025 and 2026 FIE floor and state-pensioner / reduced-work-ability exception
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person { pension := 783500, business := 78400, year := 2025 }).fieSocial == 19453
#guard (person { pension := 783500, business := 78400, year := 2026, year2026 := true }).fieSocial == 19453
#guard (person { business := 78400, year := 2025 }).fieSocial == 324720
#guard (person { business := 78400, year := 2026, year2026 := true }).fieSocial == 350856
#guard (person { pension := 783500, business := 78400, fieFullYearStatePensioner := some false, year := 2025 }).fieSocial == 324720
#guard (person { pension := 783500, business := 78400, fieFullYearStatePensioner := some false, year := 2026, year2026 := true }).fieSocial == 350856
#guard (person { business := 78400, fieReducedWorkAbility := true, year := 2025 }).fieSocial == 19453
#guard (person { business := 78400, fieReducedWorkAbility := true, year := 2026, year2026 := true }).fieSocial == 19453

end EeTax

-- B5 statute tests: begin (cents; expected values by arithmetic from the anchored rate (Anchors.lean) and the quoted provision; not the model's output)
-- provenance: statute (TuMS § 50 (1): income tax on distributed profit "22/78" of the net dividend (rate 22 % from 2025), via anchor anchor_EeTax_cit): net dividends 78,00 / 7 800,00 / 780 000,00 eur
#guard EeTax.citOnDividend 7800 == 2200
#guard EeTax.citOnDividend 780000 == 220000
#guard EeTax.citOnDividend 78000000 == 22000000
-- B5 statute tests: end
