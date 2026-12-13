import UsGlobal.MinnesotaStdDeduction
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Minnesota dependent exemption, tax year 2026 (Minn. Stat. § 290.0121) 

The 2026 parameter engine (`StateParams26.pMN`) gives Minnesota no exemptions; `MinnesotaStdDeduction` adds the standard
deduction. This module subtracts the dependent exemption as a further delta on the same taxable income.

Official text read: Minn. Stat. § 290.0121 (revisor.mn.gov/statutes/cite/290.0121, sha256 e402fdcc9e053a8d, read 4 Dec
2026): subd. 1 "(a) A taxpayer's dependent exemption equals: (1) the exemption amount multiplied by the number of
individuals who are dependents ... minus (2) the disallowed exemption amount under subdivision 2"; subd. 2 "(b) ...
applicable percentage means two percentage points for each $2,500, or fraction of that amount, by which the taxpayer's
federal adjusted gross income for the taxable year exceeds the threshold amount" ($1,250 for married filing separately;
at most 100 percent). MN DOR "Inflation Adjusted Amounts, Tax Year 2026" (revenue.state.mn.us/sites/default/files/
2025-12/inflation-adjusted-amounts-2026.pdf, sha256 db216e8d9c0db86b): "290.0121, Subd. 1 Dependent Exemption ...
$5,300"; subd. 2 thresholds $366,700 married joint, $305,600 head of household, $244,500 single, $183,350 married
separate. Dependents: the household's children (or `dependents` when given). Inert when the engine already gives
exemptions or when `pMN` gains a standard deduction (then the engine is the place for both).
-/
namespace UsGlobal.MinnesotaDependentExemption
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB3 (adultBool)

def threshold (filing : StateEngine26.StFiling) : Int :=
  if filing == UsGlobal.StateEngine26.StFiling.mfj then 366700 else if filing == UsGlobal.StateEngine26.StFiling.hoh then 305600 else if filing == UsGlobal.StateEngine26.StFiling.mfs then 183350 else 244500

/-- Allowed exemption after the § 290.0121 subd. 2 disallowance. -/
def allowed (filing : StateEngine26.StFiling) (agi n : Int) : Int :=
  let full := 5300 * pos n
  let step : Int := if filing == UsGlobal.StateEngine26.StFiling.mfs then 1250 else 2500
  let over := pos (agi - threshold filing)
  let pct := min 100 (2 * ((over + step - 1) / step))
  pos (full - divR .down (full * pct) 100)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard allowed UsGlobal.StateEngine26.StFiling.mfj 120000 2 == 10600
#guard allowed UsGlobal.StateEngine26.StFiling.single 244501 1 == 5194
#guard allowed UsGlobal.StateEngine26.StFiling.single 400000 1 == 0

def charges (g : CanonGlobal) : List Charge :=
  let h := g.household.raw
  if g.entity == .company || g.year != 2026 || TaxKernel.K.«usState».str h != "MN" then [] else
  if StateParams26.pMN.stdRule != .noStd then [] else
  if !TaxKernel.K.«resident».bool h true || TaxKernel.K.«nonresident».bool h false || TaxKernel.K.«partYear».bool h false then [] else
  let nDep : Int := if (h.getObjVal? TaxKernel.K.«dependents».name).toOption.isSome then pos (TaxKernel.K.«dependents».int h) else g.household.children.length
  if nDep == 0 then [] else
  match StateEngine26.engineCompute StateParams26.pMN g with
  | none => []
  | some r =>
    if r.exemptions > 0 then [] else
    let married := g.household.married
    let filers := if married then g.household.adults.take 2 else g.household.adults.take 1
    let n65 : Int := (filers.filter (fun a => a.age ≥ 65)).length
    let nBlind : Int := ((List.range filers.length).filter (fun i => adultBool h i "blind")).length
    let extra := (n65 + nBlind) * (if married then 1600 else 2000)
    let std0 := MinnesotaStdDeduction.baseStd r.filing + extra
    let std := std0 - MinnesotaStdDeduction.reduction r.filing r.fedAgi std0
    let ded := max std r.deductions
    let taxable1 := pos (r.stAgi - ded)
    let ex := allowed r.filing r.fedAgi nDep
    let taxable2 := pos (taxable1 - ex)
    let before := divR .halfUp (StateEngine26.taxBp StateParams26.pMN r.filing taxable1) 10000
    let after := divR .halfUp (StateEngine26.taxBp StateParams26.pMN r.filing taxable2) 10000
    let delta := after - before
    if delta == 0 then [] else
    [flatCharge .pit "Minnesota income tax: dependent exemption" delta (level := .state) (base := ex)
      (statute := s!"Minn. Stat. § 290.0121 (tax year 2026, DOR inflation-adjusted $5,300): {nDep} dependent(s), allowed {ex} after the subd. 2 disallowance; taxable {taxable1} -> {taxable2}")]

def family : Family :=
  { name := "1347 Minnesota dependent exemption",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.MinnesotaDependentExemption
