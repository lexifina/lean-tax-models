import BtGlobal.Consumption

/-!
# Bhutan 2026: excise tax (5121; bt 2)

Excise Tax Act of Bhutan 2025 (drc.gov.bt, archived), s. 2: in force 1 January
2026; s. 5 repeals the sales and green tax on these lines (Tax Act 2022 Schedule 1 and earlier annexes); s. 53: the rates of
column (5) of Schedule 1, a sum per unit of column (4) or a percentage of the value; s. 58: the value of imported goods with
ad valorem rates is the FOB value. Schedule 1: beer, wine, cider and spirits (2203-2208) Nu.1200 per litre of pure alcohol
content; cigarettes containing tobacco (2402.20.00) Nu.10 per stick. Computed: those. Listed, not computed: cigars (Nu.40
per stick), other tobacco (Nu.10,000/kg; chewing tobacco Nu.1,500/kg), aerated waters with added sugar (27 %), energy and
other drinks (50 %) and motor spirit (5 %), all ad valorem on the FOB or manufacturer value (not in the input).
-/

namespace BtGlobal.Y2026
open TaxKernel TaxKernel.Global

def exciseRules26 : List ExciseRule :=
  [{ good := .beer, name := "Excise tax (beer)", perUnitNum := 1200, onPureAlcohol := true, validFrom := "2026-01-01",
     statute := "Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1, 2203.00.00: Nu.1200 per litre of pure alcohol content" },
   { good := .wine, name := "Excise tax (wine)", perUnitNum := 1200, onPureAlcohol := true, validFrom := "2026-01-01",
     statute := "Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1, 2204-2206: Nu.1200 per litre of pure alcohol content" },
   { good := .spirits, name := "Excise tax (spirits)", perUnitNum := 1200, onPureAlcohol := true, validFrom := "2026-01-01",
     statute := "Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1, 2207-2208: Nu.1200 per litre of pure alcohol content" },
   { good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 10, validFrom := "2026-01-01",
     statute := "Excise Tax Act of Bhutan 2025 s. 53 (2), Schedule 1, 2402.20.00 cigarettes containing tobacco: Nu.10 per stick" }]

def exciseFamilies26 : List Family :=
  [{ exciseRuleFamily "Excise and green tax" exciseRules26 with run := fun _ g _ => (exciseRuleCharges exciseRules26 g).filter (0 < ·.base) }]

def exciseNotes26 (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["5121 Excise tax: cigars (Nu.40 per stick) and other tobacco (Nu.10,000/kg; chewing tobacco Nu.1,500/kg) not computed (incomplete)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic || s.good == .petrol) then ["5121 Excise tax: aerated waters with sugar (27 %), energy drinks (50 %) and motor spirit (5 %) are ad valorem on the FOB or manufacturer value (not in the input): not computed (incomplete)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .diesel) then ["5121 Excise tax: gas oil row of Schedule 1 not read (incomplete)"] else [])

def dx26 (y : Nat) (s : Spend) (x : SpendX) : List Int := (exciseRules26.filter (·.appliesTo y s x)).map (·.duty y s x)
-- every changed value: 10 l of 5 % beer = 0,5 l pure alcohol x 1200 = 600; 1 l of 40 % spirits = 480; 0,75 l of 12 % wine = 108
#guard dx26 2026 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := "2026-03-01" } == [600]
#guard dx26 2026 { good := .spirits, amount := 0, quantity := 1000, abvBp := 4000 } { date := "2026-03-01" } == [480]
#guard dx26 2026 { good := .wine, amount := 0, quantity := 750, abvBp := 1200 } { date := "2026-03-01" } == [108]
-- 20 cigarettes: Nu.10 per stick = 200 in 2026; the 2025 rules give the 100 % sales tax on the price before it (100)
#guard dx26 2026 { good := .cigarettes, amount := 200, quantity := 20000 } { date := "2026-01-01" } == [200]
#guard BtGlobal.Consumption.dx 2025 { good := .cigarettes, amount := 200, quantity := 20000 } { date := "2025-12-31" } == [100]
-- year boundary: nothing on 31.12.2025 under the 2026 rules; beer not computed under the 2025 rules
#guard dx26 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := "2025-12-31" } == []
#guard BtGlobal.Consumption.dx 2025 { good := .beer, amount := 0, quantity := 10000, abvBp := 500 } { date := "2025-12-31" } == []

end BtGlobal.Y2026
