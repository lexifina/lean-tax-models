import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts

/-!
# New York State personal income tax, tax years 2025 and 2026

Called from `UsGlobal.States.statePit` for household `usState` "NY". Base: the household's income as in
`UsGlobal.States.gross` (federal adjusted gross income; the § 612 modifications are not modelled). Statute text: Tax Law
art. 22 as consolidated by the New York State Senate (record of 2026-10-30, in force 2026-01-01).

Optional household keys (absent: resident, no credit):
| key | provision |
|---|---|
| `filingStatus` "MFS", `claimedAsDependent` | §§ 601 (d), 614 (d), (e) |
| `nyResident` false (or `resident` false) with `nySourceIncome` (or `nySourceWages`) | § 601 (e) (tax as a resident times NY-source income over federal AGI) |
| `otherStateTaxPaid`, `otherStateIncome` | § 620 (a), (b) (resident credit, at most NY tax × other-state income / NY AGI) |
-/

namespace UsGlobal.NyPit
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw

/-- A statutory table: rows (over, tax at that point, rate in basis points on the excess). -/
def tbl (rows : List (Int × Int × Int)) (ti : Int) : Int :=
  let r := (rows.filter (fun (lo, _, _) => lo ≤ ti)).getLastD (0, 0, 0)
  r.2.1 + divR .down ((ti - r.1) * r.2.2) BP

/-- § 601 (a) (joint), (b) (head of household), (c) (single and separate) as the statute states each step ("$600 plus
5.50% of excess over $13,900"): 2025 = (vi) ("beginning in two thousand twenty-three and before two thousand
twenty-six"); 2026 = (vii) ("after two thousand twenty-five and before two thousand twenty-seven"). Separate returns use
(c) (§ 601 (d)). -/
def nyTax (y : Nat) (status : String) (ti : Int) : Int :=
  let rows : List (Int × Int × Int) :=
    if status == "MFJ" then
      if y ≥ 2026 then [(0, 0, 390), (17150, 669, 440), (23600, 953, 515), (27900, 1174, 540), (161550, 8391, 590),
        (323200, 17928, 685), (2155350, 143430, 965), (5000000, 417939, 1030), (25000000, 2477939, 1090)]
      else [(0, 0, 400), (17150, 686, 450), (23600, 976, 525), (27900, 1202, 550), (161550, 8553, 600),
        (323200, 18252, 685), (2155350, 143754, 965), (5000000, 418263, 1030), (25000000, 2478263, 1090)]
    else if status == "HOH" then
      if y ≥ 2026 then [(0, 0, 390), (12800, 499, 440), (17650, 712, 515), (20900, 879, 540), (107650, 5564, 590),
        (269300, 15101, 685), (1616450, 107381, 965), (5000000, 433894, 1030), (25000000, 2493894, 1090)]
      else [(0, 0, 400), (12800, 512, 450), (17650, 730, 525), (20900, 901, 550), (107650, 5672, 600),
        (269300, 15371, 685), (1616450, 107651, 965), (5000000, 434163, 1030), (25000000, 2494163, 1090)]
    else
      if y ≥ 2026 then [(0, 0, 390), (8500, 332, 440), (11700, 473, 515), (13900, 586, 540), (80650, 4191, 590),
        (215400, 12141, 685), (1077550, 71198, 965), (5000000, 449714, 1030), (25000000, 2509714, 1090)]
      else [(0, 0, 400), (8500, 340, 450), (11700, 484, 525), (13900, 600, 550), (80650, 4271, 600),
        (215400, 12356, 685), (1077550, 71413, 965), (5000000, 449929, 1030), (25000000, 2509929, 1090)]
  tbl rows (pos ti)

def charges (g : CanonGlobal) (agi : Int) : List Charge :=
  let h := hr g
  let hh := g.household
  let y := g.year
  let mfs : Bool := strField h "filingStatus" == "MFS" || (hh.married && hh.adults.length < 2)
  let status : String := if mfs then "MFS" else if hh.married then "MFJ" else if !hh.children.isEmpty then "HOH" else "S"
  -- § 614 (a)-(e) amounts adjusted under (f) (§ 601-a cost of living 2013-2017): 8,000 / 16,050 / 11,200 / 8,000; dependent 3,100
  let std : Int :=
    if boolField h "claimedAsDependent" then 3100
    else if status == "MFJ" then 16050 else if status == "HOH" then 11200 else 8000
  -- § 616 (a): $1,000 for each dependent (IRC § 151 (c))
  let exemp : Int := 1000 * hh.children.length
  let ti := pos (agi - std - exemp)
  let regular := nyTax y status ti
  let tax := regular
  -- § 601 (e): nonresident
  let resident : Bool := boolField h "nyResident" (boolField h "resident" true)
  let src : Int := intField h "nySourceIncome" (intField h "nySourceWages" agi)
  let due : Int := if resident || agi ≤ 0 then tax else divR .down (tax * max 0 (min src agi)) agi
  -- § 620: resident credit for income tax of another state
  let ostInc : Int := min (pos (intField h "otherStateIncome" agi)) (pos agi)
  let ost : Int := if !resident || agi ≤ 0 then 0 else min (pos (intField h "otherStateTaxPaid")) (divR .down (due * ostInc) agi)
  [charge .pit "New York State personal income tax" agi (fun _ => ti) (fun _ => due) (credit := min due ost) (level := .state)
    (statute := s!"N.Y. Tax Law § 601 (a)-(c) ({if y ≥ 2026 then "(vii), 2026" else "(vi), 2023-2025"} rates; {status}), § 601 (d-1) supplemental tax (recapture tables) not modelled, § 601 (e) (nonresidents), § 614 (standard deduction, (f) adjusted amounts), § 616 ($1,000 per dependent), § 620 (resident credit); § 612 modifications and § 606 credits not modelled")]

end UsGlobal.NyPit
