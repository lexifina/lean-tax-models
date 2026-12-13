import UsGlobal.Pit
import UsGlobal.StateParams26
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Minnesota standard deduction, tax year 2026 

The 2026 parameter engine record `StateParams26.pMN` has no standard deduction (`stdRule = "none"`: stateparams/MN.json
left it out because the indexed 2026 amounts could not be read then). This module gives it, as one line added to the
engine's charge, only while that record still has none (so a later MN.json with the amounts does not count it twice).

Official text read:
- Minn. Stat. § 290.0123 (https://www.revisor.mn.gov/statutes/cite/290.0123, sha256 e1cb1002fb2e7434): subd. 1 standard
  deduction ($27,650 joint or surviving spouse, $20,800 head of household, half the joint amount for other filers) "plus
  (4) the additional amount for the taxpayer under subdivision 2"; subd. 2 (a) $1,450 for a taxpayer aged 65 or $1,850 "for
  such a taxpayer who is not married or a surviving spouse", the same for the spouse, and the same again for blindness;
  subd. 5 (a) "The standard deduction of a taxpayer with adjusted gross income over $220,650 is reduced by the lesser of:
  (1) three percent of the excess of the taxpayer's adjusted gross income over $220,650 but not over $304,970; plus ten
  percent of the taxpayer's adjusted gross income over $304,970; or (2) 80 percent of the standard deduction otherwise
  allowable", (b) over $1,000,000: reduced by 80 percent; subd. 6: amounts adjusted for inflation from 2023 (§ 270C.22),
  rounded down to $50.
- Minnesota Department of Revenue, Tax Year 2026 Inflation-Adjusted Amounts (revenue.state.mn.us
  /sites/default/files/2025-12/inflation-adjusted-amounts-2026.pdf, linked from "Income Tax Rates and Brackets", last
  updated January 9, 2026; read in the laptop browser): § 290.0123 subd. 1 standard deduction "Married Joint or Surviving
  Spouse ... $30,600 Head of Household ... $23,000 Single, Married Separate ... $15,300"; subd. 2 "Married or Surviving
  Spouse ... $1,600 Single, Head of Household ... $2,000"; subd. 5 "1st Phase-Out Threshold ... $244,400 Married Separate
  ... $122,200 2nd Phase-Out Threshold ... $337,800 Married Separate ... $168,900 80% Limitation ... $1,107,750".

The deduction is compared with the itemized amount the engine uses (household `itemizedDeductions`), the larger kept.
The reduction is taken on federal adjusted gross income, rounded to the dollar.
-/
namespace UsGlobal.MinnesotaStdDeduction
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB3 (adultBool)

def baseStd (filing : StateEngine26.StFiling) : Int :=
  if filing == UsGlobal.StateEngine26.StFiling.mfj then 30600 else if filing == UsGlobal.StateEngine26.StFiling.hoh then 23000 else 15300

/-- § 290.0123 subd. 5 (2026 amounts): the reduction of a standard deduction `std` at federal AGI `agi`. -/
def reduction (filing : StateEngine26.StFiling) (agi std : Int) : Int :=
  let (t1, t2) : Int × Int := if filing == UsGlobal.StateEngine26.StFiling.mfs then (122200, 168900) else (244400, 337800)
  let cap := divR .down (std * 80) 100
  if agi > 1107750 then cap
  else if agi ≤ t1 then 0
  else min cap (divR .halfUp ((min agi t2 - t1) * 3 + pos (agi - t2) * 10) 100)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard reduction UsGlobal.StateEngine26.StFiling.single 250000 15300 == 168
#guard reduction UsGlobal.StateEngine26.StFiling.single 240000 15300 == 0
#guard reduction UsGlobal.StateEngine26.StFiling.mfj 400000 30600 == 9022
#guard reduction UsGlobal.StateEngine26.StFiling.single 2000000 15300 == 12240

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "MN" then [] else
  if StateParams26.pMN.stdRule != .noStd then [] else
  if !TaxKernel.K.«resident».bool h true || TaxKernel.K.«nonresident».bool h false || TaxKernel.K.«partYear».bool h false then [] else
  match StateEngine26.engineCompute StateParams26.pMN g with
  | none => []
  | some r =>
    let married := g.household.married
    let filers := if married then g.household.adults.take 2 else g.household.adults.take 1
    let n65 : Int := (filers.filter (fun a => a.age ≥ 65)).length
    let nBlind : Int := ((List.range filers.length).filter (fun i => adultBool h i "blind")).length
    let extra := (n65 + nBlind) * (if married then 1600 else 2000)
    let std0 := baseStd r.filing + extra
    let red := reduction r.filing r.fedAgi std0
    let std := std0 - red
    let ded := max std r.deductions
    let taxable := pos (r.stAgi - ded - (if StateParams26.pMN.exCredit then 0 else r.exemptions))
    let before := divR .halfUp (StateEngine26.taxBp StateParams26.pMN r.filing r.taxable) 10000
    let after := divR .halfUp (StateEngine26.taxBp StateParams26.pMN r.filing taxable) 10000
    let delta := after - before
    if delta == 0 then [] else
    [flatCharge .pit "Minnesota income tax: standard deduction" delta (level := .state) (base := ded - r.deductions)
      (statute := s!"Minn. Stat. § 290.0123 subds. 1, 2, 5, 6 (tax year 2026, DOR inflation-adjusted amounts): {r.filing} standard deduction {baseStd r.filing} + aged/blind {extra} = {std0}, less {red} at federal AGI {r.fedAgi} = {std}; deduction used {ded} (itemized {r.deductions}); taxable income {r.taxable} -> {taxable}; tax {before} -> {after}")]

def family : Family :=
  { name := "1323 Minnesota standard deduction",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.MinnesotaStdDeduction
