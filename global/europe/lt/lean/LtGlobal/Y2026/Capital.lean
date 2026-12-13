import LtGlobal.Capital
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# LT 2026: GPM nuo turto pardavimo pajamų (1100) (builder 5, y2026 S3)

Gyventojų pajamų mokesčio įstatymas (GPMĮ) 6 str. as amended by XV-343 (2025-06-26; XV-680 of 2025-12-16), from
1. 1. 2026 (VMI "Mokesčių įstatymo pakeitimai nuo 2026-01-01", Internet Archive copy; research lt 0, errata reviewer L3, A):
income from the sale of property joins the year's non-employment income, taxed 15 % to 12 VDU (EUR 27 745,80), 20 % to
36 VDU (EUR 83 237,40), 25 % to 60 VDU (EUR 138 729), 32 % above (1 VDU = EUR 2 312,15); shares held over 5 years
outside an investment account: 15 % flat, not summed with other income (6 str. 6 d.). The acquisition price is still
deducted (GPMĮ 19 str.). 2025 (LtGlobal/Capital.lean): 15 % to EUR 253 065, 20 % above, per class.

Model: the bands run on the disposal gains of the line only, securities first and real estate stacked on them; the
line's other non-employment income (interest, rent, ...) is not added, so the tax is a lower bound. Losses net within
each pool (securities, long-held shares, real estate). The 17 str. exemptions as in the 2025 model (main home exempt,
the EUR 500 exemption not applied), not re-read for 2026. The thresholds have cents: the bands run on cents and the tax
is rounded down to the euro.
-/

namespace LtGlobal.Y2026.Capital
open TaxKernel TaxKernel.Global

/-- GPMĮ 6 str. 2026 (XV-343): 15 / 20 / 25 / 32 % at 12, 36 and 60 VDU, thresholds in cents. -/
def sched26 : Schedule := Schedule.ofList [(0, 1500), (2774580, 2000), (8323740, 2500), (13872900, 3200)]

-- provenance: property (well-formedness of the parameter record)
theorem sched26_valid : TaxKernel.Schedule.wf sched26 = true := by decide
/-- the tax in cents on a base in euros -/
def cents26 (b : Int) : Int := sched26.tax {} (100 * b)
/-- GPMĮ 6 str. 6 d. (XV-343): shares held over 5 years (taken as not held through an investment account) -/
def longSel (d : Disposal) : Bool := d.kind.isShares && d.heldMonths > 60
def secSel (d : Disposal) : Bool := LtGlobal.Capital.p6cgSecSel d && !longSel d
def reSel (d : Disposal) : Bool := LtGlobal.Capital.p6cgReSel d
def poolGain (sel : Disposal → Bool) (ds : List Disposal) : Int := isum ((ds.filter sel).map (·.gain))
def poolBase (sel : Disposal → Bool) (ds : List Disposal) : Int := pos (poolGain sel ds)
def secTax (ds : List Disposal) : Int := divR .down (cents26 (poolBase secSel ds)) 100
/-- real estate stacked on the securities gains of the year -/
def reTax (ds : List Disposal) : Int :=
  divR .down (cents26 (poolBase secSel ds + poolBase reSel ds) - cents26 (poolBase secSel ds)) 100
def longTax (ds : List Disposal) : Int := (Schedule.flat 1500).tax {} (poolBase longSel ds)

def statute26 : String := "Gyventojų pajamų mokesčio įstatymas 6 str. as amended by XV-343 (2025-06-26), from 2026: 15 % to 12 VDU (EUR 27 745,80), 20 % to 36 VDU (EUR 83 237,40), 25 % to 60 VDU (EUR 138 729), 32 % above, on the year's non-employment income (VMI 2026 changes, A); 17 str. exemptions as in 2025"

def charges (g : CanonGlobal) : List Charge :=
  if g.disposals.isEmpty then [] else
  [charge .pit "GPM nuo turto pardavimo pajamų (securities)" (poolGain secSel g.disposals) (fun _ => poolBase secSel g.disposals) (fun _ => secTax g.disposals) (event := "disposals 2026") (onDisposal := true) (statute := statute26),
   charge .pit "GPM nuo turto pardavimo pajamų (real estate)" (poolGain reSel g.disposals) (fun _ => poolBase reSel g.disposals) (fun _ => reTax g.disposals) (event := "disposals 2026") (onDisposal := true) (statute := statute26 ++ "; stacked on the securities gains of the year")]
  ++ (if g.disposals.any longSel then
    [charge .pit "GPM nuo turto pardavimo pajamų (shares held over 5 years)" (poolGain longSel g.disposals) (fun _ => poolBase longSel g.disposals) (fun _ => longTax g.disposals) (event := "disposals 2026") (onDisposal := true) (statute := "Gyventojų pajamų mokesčio įstatymas 6 str. 6 d. as amended by XV-343 (2025-06-26), from 2026: 15 % on shares held over 5 years outside an investment account, not summed with other income (VMI 2026 changes, A)")]
    else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1100 GPM nuo turto pardavimo pajamų", covers := [],
     run := fun args g prev => charges g }]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.disposals.isEmpty then ["1100 2026: the 15/20/25/32 % bands are applied to the disposal gains alone; the year's other non-employment income is not added (lower bound); shares are taken as not held through an investment account; the EUR 500 exemption is not applied; the declared-residence conditions are taken as met for a main home"] else [])
  ++ (if g.disposals.any (fun d => !(d.kind.isShares || d.kind == .bonds || d.kind.isRealEstate)) then ["1100 gains on other assets (business, vehicles, other) not modelled"] else [])

-- every 2026 band edge, both sides (cents)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched26.rate 2774579 == 1500 && sched26.rate 2774580 == 2000
#guard sched26.rate 8323739 == 2000 && sched26.rate 8323740 == 2500
#guard sched26.rate 13872899 == 2500 && sched26.rate 13872900 == 3200
-- 100 000 EUR securities gain: 4 161,87 + 11 098,32 + 4 190,65 = 19 450,84 -> 19 450; 2025: 15 % = 15 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard secTax [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }] == 19450
#guard LtGlobal.Capital.p6cgSecTax (LtGlobal.Capital.p6cgSecBase [{ kind := .listedShares, proceeds := 150000, cost := 50000, heldMonths := 12 }]) == 15000
-- 200 000 EUR real-estate gain reaches the 32 % band: 48 739,81 -> 48 739; 2025: 30 000
#guard reTax [{ kind := .realEstate, proceeds := 250000, cost := 50000, heldMonths := 12 }] == 48739
#guard LtGlobal.Capital.p6cgReTax (LtGlobal.Capital.p6cgReBase [{ kind := .realEstate, proceeds := 250000, cost := 50000, heldMonths := 12 }]) == 30000
-- stacking: 20 000 securities + 20 000 real estate: 3 000 + 3 612,71 (2025: 3 000 + 3 000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard secTax [{ kind := .listedShares, proceeds := 30000, cost := 10000 }, { kind := .realEstate, proceeds := 30000, cost := 10000 }] == 3000
#guard reTax [{ kind := .listedShares, proceeds := 30000, cost := 10000 }, { kind := .realEstate, proceeds := 30000, cost := 10000 }] == 3612
-- 5-year boundary: 61 months flat 15 % (45 000 on 300 000), 60 months in the bands (80 739); 2025: 47 346
#guard longTax [{ kind := .listedShares, proceeds := 350000, cost := 50000, heldMonths := 61 }] == 45000
#guard secTax [{ kind := .listedShares, proceeds := 350000, cost := 50000, heldMonths := 61 }] == 0
#guard secTax [{ kind := .listedShares, proceeds := 350000, cost := 50000, heldMonths := 60 }] == 80739
#guard longTax [{ kind := .listedShares, proceeds := 350000, cost := 50000, heldMonths := 60 }] == 0
#guard LtGlobal.Capital.p6cgSecTax (LtGlobal.Capital.p6cgSecBase [{ kind := .listedShares, proceeds := 350000, cost := 50000, heldMonths := 61 }]) == 47346
-- bonds stay in the bands whatever the holding period; main home exempt; losses net to 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard longTax [{ kind := .bonds, proceeds := 350000, cost := 50000, heldMonths := 61 }] == 0
#guard reTax [{ kind := .home, proceeds := 150000, cost := 50000, mainHome := true }] == 0
#guard secTax [{ kind := .listedShares, proceeds := 50000, cost := 150000 }] == 0

end LtGlobal.Y2026.Capital
