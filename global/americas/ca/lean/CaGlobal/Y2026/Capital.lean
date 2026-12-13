import CaGlobal.Capital
import CaGlobal.Y2026.PitLine
import CaGlobal.FamilyIds

/-!
# Canada 2026: capital income and gains (1100) stacked on the 2026 PIT, builder B14 (research ca 0, B)

The 2025 family stacks every disposal's gain (main home aside), interest, dividends and rent on the 2025 1.x income tax
(`pitOf`). Research ca 0: ITA s. 38 (a) inclusion 1/2 in the Justice Laws consolidation current to 2026-10-29 (the
2024 increase to 2/3 was not enacted); s. 40 (2) (b) as in 2025. The rates follow the PIT: for 2026 the same additions
are stacked on the 2026 PIT line (`pitLine26`: federal 14 % lowest rate, indexed brackets, Ontario 2026 amounts).
-/

namespace CaGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global AmerCommon CaGlobal CaGlobal.Capital

/-- The 2026 income tax (federal + Ontario) of a household, for stacking. -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (CaGlobal.Y2026.pitLine26 args c.raw)

def capF26 : Family :=
  { name := "1100 capital income and gains (all disposals) stacked on the 1.x model", id := some CaGlobal.FamilyIds.fam1100CapitalIncomeAndGainsAllDisposals, covers := [],
    run := fun args g _ =>
      if g.entity == .company then [] else
      let a := addAll g
      let tot := a.capitalGains + a.interest + a.dividends + a.rentalIncome
      if tot == 0 then [] else
      [charge .pit "Income tax on additional capital income and gains (1.x model, stacked)" tot id
        (fun _ => stackedTax (pitOf26 args) g.household a) (event := "capital income")
        (statute := "ITA s. 38 (a) (1/2 inclusion of the gain on any property; the 2024 increase not enacted: Justice Laws consolidation current to 2026-10-29, research ca 0, B), s. 40 (2) (b) (principal residence); stacked on the 2026 PIT (pitLine26, stackedTax; builder B14)")] }

def families : List Family := [capF26]

def capG (w gain : Int) : CanonGlobal :=
  match Lean.Json.parse s!"\{\"id\":\"c\",\"schema\":\"global/2.0\",\"household\":\{\"id\":\"c\",\"adults\":[\{\"age\":40,\"wages\":{w}}]},\"disposals\":[\{\"kind\":\"listedShares\",\"proceeds\":{gain + 10000},\"cost\":10000,\"heldMonths\":24}]}" with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def capTax (fs : List Family) (g : CanonGlobal) : Int := ((fs.flatMap fun f => f.run [] g []).map (·.due)).foldl (· + ·) 0

-- $40,000 gain on $20,000 wages: half taxed in the lowest bands, 14 % federal in 2026 (15 % in 2025)
-- CRA indexation 2026-03-12, ITA118(10): CEA $1,501. ITA38(a) includes one half of the $40,000 gain.
-- At $20,000 wages, the rounded base PIT is -$1,562; with the gain it is $4,143: difference $5,705.
-- Independent statutory calculation, official URLs/version/hashes: owners/CA/guards2026.json and SOURCE_INDEX.md.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard capTax families (capG 20000 40000) == 5705
#guard capTax CaGlobal.Capital.families (capG 20000 40000) == 5785
-- $50,000 gain on $60,000 wages: the same marginal rates in both years
#guard capTax families (capG 60000 50000) == 7563
#guard capTax CaGlobal.Capital.families (capG 60000 50000) == 7563
-- $100,000 gain on $200,000 wages: indexed brackets
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard capTax families (capG 200000 100000) == 24732
#guard capTax CaGlobal.Capital.families (capG 200000 100000) == 24738
-- a company line: nothing
#guard (capF26.run [] { id := "k", household := { id := "k" }, entity := .company } []).length == 0

end CaGlobal.Y2026.Capital
