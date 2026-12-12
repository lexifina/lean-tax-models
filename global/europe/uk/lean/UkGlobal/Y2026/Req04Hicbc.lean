import UkGlobal.Y2026.PitLine
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# UK 2026-27: the High Income Child Benefit Charge under 1100 when the line states the child benefit (30 Nov 2026)

ITEPA 2003 s. 681B (1): a person is "liable to a charge to income tax" for a tax year if their adjusted net income
exceeds £60,000 and child benefit is paid (to them or their partner); s. 681C (2)-(3): the charge is the appropriate
percentage (1 % for every £200 above £60,000, at most 100 %) of the child benefit, each rounded down to a whole number;
s. 681B (2)-(4): with a partner, the one with the higher adjusted net income is liable.

The 2026 PIT copy computes this charge and books it net of the child benefit in `benefits` (unchanged for lines that do
not state the benefit). A line that states the child benefit received (household `childBenefit`, pounds, or
`childBenefitClaimed: false` for none) gets that amount: the charge on it is booked here as income tax under 1100 and
the child benefit gross in `benefits` (`UkTax26.Household.cbStated`). New input keys: `childBenefit`,
`childBenefitClaimed`. Tax year 2026-27 only.
-/

namespace UkGlobal.Y2026.Hicbc
open TaxKernel TaxKernel.Global Lean

def charges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  let d := (UkGlobal.Y2026.pitLine26 args g.household.raw).getObjValD TaxKernel.K.«detail».name
  let into := (d.getObjValAs? String "hicbcIn").toOption.getD ""
  let h := TaxKernel.K.«hicbc».int d
  if !(into.startsWith "1100") || h == 0 then [] else
  let payer := TaxKernel.K.«hicbcPayer».int d
  [flatCharge .pit "High Income Child Benefit Charge" h (event := if payer > 0 then s!"adult {payer}" else "year")
    (base := TaxKernel.K.«childBenefit».int d)
    (statute := "ITEPA 2003 ss. 681B-681D: 1 % of the child benefit (whole pounds) for each whole £200 of adjusted net income above £60,000, all of it from £80,000 (s. 681C (2)-(3)); income tax on the partner with the higher adjusted net income (s. 681B); child benefit as stated on the line (childBenefit)")]

def family : Family :=
  { name := "1100 High Income Child Benefit Charge (stated child benefit, opusB)", covers := [],
    run := fun args g _ => charges args g }

private def hh (cb : String) (w : Nat) : CanonGlobal :=
  let s := "{\"id\":\"u\",\"year\":2026,\"adults\":[{\"age\":35,\"wages\":" ++ toString w ++ "}],\"children\":[{\"age\":5}]" ++ cb ++ "}"
  match Json.parse s with
  | .ok j => match parseCanon j with
    | .ok c => { id := "u", year := 2026, household := c, raw := Json.mkObj [("household", j)] }
    | .error _ => default
  | .error _ => default

-- HMRC 2026-27: £60,200 adjusted net income, child benefit £1,433.65: 1 % of £1,433 = £14.33, rounded down £14
-- provenance: official-example (cited, unverified)
#guard (charges [] (hh ",\"childBenefit\":1433.65" 60200)).map (·.due) == [14]
-- £80,000 or more: all of it (£1,433); £60,000: nil; not stated: booked in benefits as before (no charge here)
#guard (charges [] (hh ",\"childBenefit\":1433.65" 80000)).map (·.due) == [1433]
#guard (charges [] (hh ",\"childBenefit\":1433.65" 60000)).isEmpty
#guard (charges [] (hh "" 70000)).isEmpty
#guard (charges [] (hh ",\"childBenefitClaimed\":false" 70000)).isEmpty

end UkGlobal.Y2026.Hicbc
