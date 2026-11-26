import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Basic

/-!
# §21 Child and dependent care credit, tax year 2025 (and the 2026 rule)

Source: 26 U.S.C. §21 (OLRC 119-138). The OLRC text of §21(a)(2) is the 2025 Act's version (50%, stepping to 35%,
then to 20%), but Pub. L. 119-21 §70405(b): "shall apply to taxable years beginning after December 31, 2025". For
2025 the prior text applies, quoted in the OLRC amendment note: "35 percent reduced (but not below 20 percent) by 1
percentage point for each $2,000 (or fraction thereof) by which the taxpayer's adjusted gross income for the taxable
year exceeds $15,000." Neither text is indexed. Dollar limits §21(c): $3,000 (one qualifying individual) / $6,000
(two or more), reduced by §129 exclusions; earned-income limit §21(d).

Rates are whole percentage points here (the statute steps by whole points).
-/

namespace TaxCode26.Individual.D
open TaxCode26.Individual

/-- §21(a)(2) as in force for 2025. -/
def cdccPercent2025 (agi : Int) : Int := max 20 (35 - ceilDiv (pos (agi - 15000)) 2000)

/-- §21(a)(2) as amended by Pub. L. 119-21 §70405 (2026 on): "50 percent— (A) reduced (but not below 35 percent) by 1
percentage point for each $2,000 or fraction thereof by which ... adjusted gross income ... exceeds $15,000, and (B)
further reduced (but not below 20 percent) by 1 percentage point for each $2,000 ($4,000 in the case of a joint
return) or fraction thereof by which ... adjusted gross income ... exceeds $75,000 ($150,000 in the case of a joint
return)." -/
def cdccPercent2026 (joint : Bool) (agi : Int) : Int :=
  let a := max 35 (50 - ceilDiv (pos (agi - 15000)) 2000)
  max 20 (a - ceilDiv (pos (agi - (if joint then 150000 else 75000))) (if joint then 4000 else 2000))

/-- §21(c): "$3,000 if there is 1 qualifying individual", "$6,000 if there are 2 or more", "reduced by the aggregate
amount excludable from gross income under section 129". -/
def cdccDollarLimit (qualifying : Nat) (excluded129 : Int) : Int :=
  pos ((if qualifying = 0 then 0 else if qualifying = 1 then 3000 else 6000) - pos excluded129)

/-- §21(c) and (d)(1): expenses taken into account. Married: "the lesser of such individual's earned income or the
earned income of his spouse" (§21(d)(2) deemed income for a student/incapable spouse is folded into `earnedSpouse`). -/
def cdccExpenses (qualifying : Nat) (expenses excluded129 earnedHead earnedSpouse : Int) (married : Bool) : Int :=
  pos (min (min expenses (cdccDollarLimit qualifying excluded129))
    (if married then min earnedHead earnedSpouse else earnedHead))

/-- The 2025 credit. §21(e)(2): married taxpayers must file jointly (the living-apart exception of §21(e)(4) is not
modelled). Form 2441 line 11 multiplies by the decimal; we round to the nearest dollar. -/
def cdcc2025 (f : Filing) (qualifying : Nat) (expenses excluded129 earnedHead earnedSpouse agi : Int) : Int :=
  if f = .mfs then 0 else
  roundDollar (cdccExpenses qualifying expenses excluded129 earnedHead earnedSpouse (f == .mfj) *
    cdccPercent2025 agi) 100

def cdcc2026 (f : Filing) (qualifying : Nat) (expenses excluded129 earnedHead earnedSpouse agi : Int) : Int :=
  if f = .mfs then 0 else
  roundDollar (cdccExpenses qualifying expenses excluded129 earnedHead earnedSpouse (f == .mfj) *
    cdccPercent2026 (f == .mfj) agi) 100

/-- §21(b)(1)(A)/(B): a dependent under 13, or one incapable of self-care living with the taxpayer more than half
the year. (A spouse incapable of self-care, §21(b)(1)(C), is not in `Household`.) -/
def isCareIndividual (d : Dependent) : Bool := d.age < 13 || (d.disabled && d.monthsWithTaxpayer > 6)

def careIndividuals (h : Household) : Nat := (h.dependents.filter isCareIndividual).length

/-! ## Tests -/

-- Form 2441 instructions (2025), Worksheet A line 12 table ("2024 adjusted gross income ... decimal amount", the
-- same §21(a)(2) text): "$0 — $15,000 0.35", "15,000 — 17,000 0.34", "17,000 — 19,000 0.33", ... "41,000 — 43,000
-- 0.21", "43,000 — No limit 0.20" (each band "Over ... But not over").
-- §21(c): one child, $5,000 paid, AGI $50,000, both spouses working: $3,000 × 20% = $600.
-- Form 2441 instructions (2025) Credit Limit Worksheet: the credit is limited to tax minus the foreign tax credit;
-- that ordering is in `Ordering.lean`.

/-! ## Properties -/

end TaxCode26.Individual.D
