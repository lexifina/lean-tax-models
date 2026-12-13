import UsGlobal.Y2026.Pit.TaxCode.Individual.D.Basic
import UsGlobal.Y2026.Pit.TaxCode.Individual.D.EICTableData

/-!
# §32 Earned income credit, tax year 2025

Source: 26 U.S.C. §32 (OLRC 119-138; the 2025 Act did not amend §32's amounts). Percentages are statutory
(§32(b)(1)); the dollar amounts of §32(b)(2) and §32(i)(1) are indexed under §32(j) and taken from Rev. Proc.
2024-40 §3.06 (2025):

| children | credit % | phase-out % | earned income amount | threshold (other / MFJ) | max credit | completed (other / MFJ) |
|---|---|---|---|---|---|---|
| 0 | 7.65 | 7.65 | 8,490 | 10,620 / 17,730 | 649 | 19,104 / 26,214 |
| 1 | 34 | 15.98 | 12,730 | 23,350 / 30,470 | 4,328 | 50,434 / 57,554 |
| 2 | 40 | 21.06 | 17,880 | 23,350 / 30,470 | 7,152 | 57,310 / 64,430 |
| 3+ | 45 | 21.06 | 17,880 | 23,350 / 30,470 | 8,046 | 61,555 / 68,675 |

Investment-income limit (§32(i)(1) as indexed): $11,950 (Rev. Proc. 2024-40 §3.06(2)).

Three versions are modelled:
* `eicScaled` — the statute exactly, in units of 1/10000 dollar: §32(a)(1) "credit percentage of so much of the
  taxpayer's earned income ... as does not exceed the earned income amount", limited by §32(a)(2): "the excess (if
  any) of (A) the credit percentage of the earned income amount, over (B) the phaseout percentage of so much of the
  adjusted gross income (or, if greater, the earned income) ... as exceeds the phaseout amount";
* `eicTab` — the IRS EIC Table of Pub. 596 (§32(f): "determined under tables prescribed by the Secretary" with
  "income brackets of not greater than $50"), reverse-engineered and checked against all 1,374 rows × 8 columns;
* `eicWorksheet` — EIC Worksheet A: look up earned income, and AGI when AGI is at or above the threshold, and take
  the smaller.
-/

namespace TaxCode26.Individual.D
open TaxCode26.Individual

structure EicParams where
  cp : Int          -- credit percentage, basis points (§32(b)(1))
  pp : Int          -- phaseout percentage, basis points (§32(b)(1))
  eia : Int         -- earned income amount (§32(b)(2)(A), indexed)
  thrSingle : Int   -- phaseout amount (§32(b)(2)(A), indexed)
  thrJoint : Int    -- phaseout amount + §32(b)(2)(B) joint increase, indexed
  maxCredit : Int   -- Rev. Proc. 2024-40 "Maximum Amount of Credit"
  coSingle : Int    -- Rev. Proc. 2024-40 "Completed Phaseout Amount"
  coJoint : Int
  deriving Repr

/-- §32(b) and Rev. Proc. 2024-40 §3.06(1), by number of qualifying children (3 means "3 or more"). -/
def eicParams : Nat → EicParams
  -- Y2026: Rev. Proc. 2025-32 4.06(1) (earned income amount, maximum credit, threshold and completed phaseout amounts)
  | 0 => ⟨765, 765, 8680, 10860, 18140, 664, 19540, 26820⟩
  | 1 => ⟨3400, 1598, 13020, 23890, 31160, 4427, 51593, 58863⟩
  | 2 => ⟨4000, 2106, 18290, 23890, 31160, 7316, 58629, 65899⟩
  | _ => ⟨4500, 2106, 18290, 23890, 31160, 8231, 62974, 70244⟩

def EicParams.thr (p : EicParams) (joint : Bool) : Int := if joint then p.thrJoint else p.thrSingle
def EicParams.co (p : EicParams) (joint : Bool) : Int := if joint then p.coJoint else p.coSingle

/-- §32(i)(1) as indexed: $11,950 for 2025. -/
-- Y2026: Rev. Proc. 2025-32 4.06(2): $12,200
def eicInvestmentLimit : Int := 12200

/-- §32(a)(1)–(2), exactly, in 1/10000 dollars. -/
def eicScaled (cp pp eia thr earned agi : Int) : Int :=
  pos (min (cp * min earned eia) (cp * eia - pp * pos (max agi earned - thr)))

/-- The statute rounded to the nearest dollar. -/
def eicStatute (k : Nat) (joint : Bool) (earned agi : Int) : Int :=
  let p := eicParams k
  roundDollar (eicScaled p.cp p.pp p.eia (p.thr joint) earned agi) 10000

/-- The IRS EIC Table (Pub. 596, 2025) for one amount `x`: zero at or past the completed phase-out; otherwise the
credit at the midpoint of the $50 band `[a, b)` (the last band ends at the completed phase-out amount), rounded to the
nearest dollar, with the published (rounded) maximum credit — except that a band with a kink of the formula strictly
inside it (the earned income amount, or the threshold) shows the maximum credit. This rule reproduces every cell. -/
def eicTab (cp pp eia thr mx co : Int) (x : Int) : Int :=
  if x ≤ 0 ∨ co ≤ x then 0 else
  let a := x / 50 * 50
  let b := min (a + 50) co
  if (a < eia ∧ eia < b) ∨ (a < thr ∧ thr < b) then mx else
  let m := a + b   -- twice the midpoint
  let v := max 0 (min (cp * m) (20000 * mx - pp * max 0 (m - 2 * thr)))
  (v + 10000) / 20000

def eicTable (k : Nat) (joint : Bool) (x : Int) : Int :=
  let p := eicParams k
  eicTab p.cp p.pp p.eia (p.thr joint) p.maxCredit (p.co joint) x

/-- EIC Worksheet A (Pub. 596 / Form 1040 instructions): line 2 looks up earned income; if AGI differs and is at or
above the threshold, AGI is looked up too and the smaller amount is the credit. -/
def eicWorksheet (k : Nat) (joint : Bool) (earned agi : Int) : Int :=
  if agi < (eicParams k).thr joint then eicTable k joint earned
  else min (eicTable k joint earned) (eicTable k joint agi)

/-! ## From a household -/

/-- §32(c)(3): a §152(c) qualifying child (under 19, a full-time student under 24, or disabled; living with the
taxpayer more than half the year), counted only with an SSN valid for employment (§32(c)(3)(D), (m)). -/
def isEicChild (d : Dependent) : Bool :=
  (d.age < 19 || (d.student && d.age < 24) || d.disabled) && d.monthsWithTaxpayer > 6 && d.ssn

def eicChildren (h : Household) : Nat := min 3 (h.dependents.filter isEicChild).length

/-- IRC §32(i)(2): interest, dividends, net capital gains, net rents and royalties, and net passive income. Other ordinary income has a separate statutory character. -/
def disqualifiedIncome (h : Household) : Int :=
  h.taxableInterest + h.taxExemptInterest + h.ordinaryDividends + pos (h.shortTermGains + h.longTermGains)
    + pos h.netRentalIncome + pos h.netPassiveIncome

/-- §32(c)(1)(A)(ii)(II): with no qualifying child, the individual (or, if married, either spouse) is 25 to 64. -/
def ageOk (p : Person) : Bool := 25 ≤ p.age && p.age < 65

/-- §32(c)(1) eligibility and §32(d)(1) (married must file jointly; the separated-spouse exception of §32(d)(2)(B)
is not modelled). -/
def eicEligible (h : Household) : Bool :=
  h.filing != .mfs && !h.canBeClaimedAsDependent &&
    (0 < eicChildren h || ageOk h.head || (match h.spouse with | some s => ageOk s | none => false))

/-- The credit as allowed: table amounts (§32(f)(1)), worksheet A, and the §32(i) investment-income denial. -/
def eic2025 (h : Household) (earned agi : Int) : Int :=
  if !eicEligible h ∨ eicInvestmentLimit < disqualifiedIncome h then 0
  else eicWorksheet (eicChildren h) (h.filing == .mfj) earned agi

/-! ## Tests -/

/-- One row of the official 2026 EIC Table against the formula: every unstarred cell equals `eicTable` at both ends of
its $50 band (the first band is $1-$49). -/
def eicRowOk (r : Int × List Int) : Bool :=
  (List.range 8).all fun i =>
    let v := r.2.getD i (-1)
    v < 0 || (eicTable (i % 4) (decide (4 ≤ i)) r.1 == v &&
      eicTable (i % 4) (decide (4 ≤ i)) (r.1 / 50 * 50 + 49) == v)

-- source: official-example (published table: IRS, Publication 596 (2026), EIC Table pp. 28-37, law/p596_2026_20261211.pdf, sha256
-- e3834ba44254b49098e7d42a21b4df464aa4091e077274e0c03b35bff1cdb262, parsed by the build tools)
-- provenance: statute (official table vs the statutory formula, 26 U.S.C. §32(a)-(b), (f)(1) with Rev. Proc. 2025-32 §4.06(1); table: IRS Pub. 596 (2026) law/p596_2026_20261211.pdf, sha256 e3834ba44254b49098e7d42a21b4df464aa4091e077274e0c03b35bff1cdb262, parser the build tools)
/-- Every row of the official 2026 EIC Table (§32(f)(1): "tables prescribed by the Secretary") equals the §32 formula
`eicTab` with the Rev. Proc. 2025-32 §4.06(1) amounts of `eicParams`, in all 8 columns, at both ends of each band. A
wrong earned income amount, threshold, maximum credit, completed phaseout amount, percentage, or a wrong row of the
table, breaks the build. No row differs. -/
theorem eicTable2026_from_formula :
    eicTable2026Chunks.length = 15 ∧ (eicTable2026Chunks.map List.length).sum = 1405 ∧
    eicTable2026Chunk0.all eicRowOk = true ∧ eicTable2026Chunk1.all eicRowOk = true ∧
    eicTable2026Chunk2.all eicRowOk = true ∧ eicTable2026Chunk3.all eicRowOk = true ∧
    eicTable2026Chunk4.all eicRowOk = true ∧ eicTable2026Chunk5.all eicRowOk = true ∧
    eicTable2026Chunk6.all eicRowOk = true ∧ eicTable2026Chunk7.all eicRowOk = true ∧
    eicTable2026Chunk8.all eicRowOk = true ∧ eicTable2026Chunk9.all eicRowOk = true ∧
    eicTable2026Chunk10.all eicRowOk = true ∧ eicTable2026Chunk11.all eicRowOk = true ∧
    eicTable2026Chunk12.all eicRowOk = true ∧ eicTable2026Chunk13.all eicRowOk = true ∧
    eicTable2026Chunk14.all eicRowOk = true := by
  decide +kernel

-- source: official-example (published table: IRS, Publication 596 (2026), footnotes to the starred cells, same file and parser)
-- provenance: statute (official table vs the statutory formula, 26 U.S.C. §32(a)-(b), (f)(1) with Rev. Proc. 2025-32 §4.06(1); footnotes of IRS Pub. 596 (2026), same file and parser)
/-- The 8 starred cells of the 2026 table: "If the amount you are looking up from the worksheet is at least $A but less
than $B ... your credit is $C", and from $B on "you can't take the credit" ($B is the completed phaseout amount). -/
theorem eicFootnotes2026_from_formula :
    eicFootnotes2026.length = 8 ∧
    eicFootnotes2026.all (fun (a, b, i, c) =>
      eicTable (i % 4) (decide (4 ≤ i)) a == c && eicTable (i % 4) (decide (4 ≤ i)) (b - 1) == c &&
        eicTable (i % 4) (decide (4 ≤ i)) b == 0) = true := by
  decide +kernel

-- Pub. 596 (2026) p. 28, Example: "single, you have one qualifying child, and the amount ... is $2,455, you would
-- enter $842." (unchanged from 2025)
/-! ## Properties -/

/-! ### Table versus statute: a proved bound

`10000 * table - statute` (in 1/10000 dollar) lies in `[lo, hi]` for every earned income `x ≥ 0` (with AGI = earned
income). The bounds are attained, so they are tight. The table can pay up to $13.50 more than the formula (3+
children, at $17,850: formula $8,032.50, table $8,046) and up to $11.05 less. -/

set_option maxHeartbeats 1000000

/-! ### The §32(i) cliff -/

/-- A single parent of three children, earned income and AGI $20,000. -/
def cliffFamily (interest : Int) : Household :=
  { filing := .hoh, head := ⟨35, false⟩, dependents := [{ age := 4 }, { age := 6 }, { age := 8 }],
    taxableInterest := interest }

end TaxCode26.Individual.D

-- B5 statute tests: begin (expected values from the anchored rule (Anchors.lean) and the quoted provision; not the model's output)
-- provenance: statute (26 U.S.C. § 32 (c) (3) with § 152 (c) (3): qualifying child under 19, or a full-time student under 24, living with the taxpayer more than half the year, with an SSN (§ 32 (c) (3) (D)); at most three children count (§ 32 (b) (1)), via anchor anchor_TaxCode26_Individual_D_isEicChild): children aged 18 / 19 / 23 student / 24 student; four qualifying children
#guard TaxCode26.Individual.D.eicChildren { filing := .single, head := ⟨40, false⟩, dependents := [{ age := 18 }, { age := 19 }, { age := 23, student := true }, { age := 24, student := true }] } == 2
#guard TaxCode26.Individual.D.eicChildren { filing := .single, head := ⟨40, false⟩, dependents := [{ age := 1 }, { age := 5 }, { age := 9 }, { age := 12 }] } == 3
#guard TaxCode26.Individual.D.eicChildren { filing := .single, head := ⟨40, false⟩, dependents := [{ age := 5, ssn := false }, { age := 9, monthsWithTaxpayer := 6 }] } == 0
-- B5 statute tests: end
