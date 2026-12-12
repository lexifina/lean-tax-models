import KzGlobal.Capital
import TaxKernel.WellFormed

/-! # Kazakhstan 2026: individual income tax on dividends (1100)

Tax Code 2025 (No. 214-VIII of 18.7.2025, in force 1.1.2026) art. 363 подп. 3) (research kz.json entry 0, A): dividends
"до 230 000-кратного месячного расчетного показателя (включительно) | 5 процентов", 15 % above. МРП 2026 = 4 325 tenge
(budget law No. 239-VIII art. 7; RESEARCH_ERRATA kz, A): the 5 % band ends at 230 000 x 4 325 = 994 750 000 tenge. The
scale is applied to the year's domestic dividends together (one charge). Exemptions (holding period) are not modelled,
as in 2025. Builder 3 (fifth session). -/

namespace KzGlobal.Y2026
open TaxKernel TaxKernel.Global

def mrp26 : Int := 4325
def divSched26 : Schedule := Schedule.ofList [(0, 500), (230000 * mrp26, 1500)]

-- provenance: property (well-formedness of the parameter record)
theorem divSched26_valid : TaxKernel.Schedule.wf divSched26 = true := by decide

def capital26 : Family :=
  { name := "1100 capital income (final/schedular)", covers := [.pit],
    run := fun _ g _ => if g.entity == .company then [] else
      let ds := g.incomes.filter fun i => i.kind == .dividend && !i.foreign
      if ds.isEmpty then [] else
      [charge .pit "ИПН с дивидендов (5 % до 230 000 МРП, 15 % свыше)" (ds.foldl (fun s i => s + i.amount) 0) pos
        (fun b => divSched26.tax Rule.unitDown b) (event := "dividends") (level := .central)
        (statute := "Налоговый кодекс 2025 ст. 363 подп. 3) (5 % до 230 000 МРП включительно, 15 % свыше; МРП 2026 = 4 325)")] }

def capitalFamilies26 : List Family := [capital26]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard 230000 * mrp26 == 994750000
private def dv (a : Int) : CanonGlobal := { id := "t", household := { id := "t" }, incomes := [{ kind := .dividend, amount := a }] }
/- 100 000: 5 % in both years -/
#guard (capital26.run [] (dv 100000) []).map (·.due) == [5000]
#guard (KzGlobal.Capital.fam0.run [] (dv 100000) []).map (·.due) == [5000]
/- 1 000 000 000: 5 % of 994 750 000 + 15 % of 5 250 000 = 49 737 500 + 787 500 = 50 525 000 (2025: 50 000 000) -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capital26.run [] (dv 1000000000) []).map (·.due) == [50525000]
#guard (KzGlobal.Capital.fam0.run [] (dv 1000000000) []).map (·.due) == [50000000]
/- at the band edge: 5 % only -/
#guard (capital26.run [] (dv 994750000) []).map (·.due) == [49737500]

end KzGlobal.Y2026
