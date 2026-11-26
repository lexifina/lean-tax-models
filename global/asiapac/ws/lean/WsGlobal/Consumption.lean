import WsGlobal.Pit
import TaxKernel.Global2

/-!
# Samoa 2025: value added goods and services tax (5111); excise not modelled

Source: Value Added Goods and Services Tax Act 2015, "official version of this Act as at 31 December 2018" (revision
notes 2016-2018; Ministry for Revenue copy, copy of 2025-11-30 of
`revenue.gov.ws/wp-content/uploads/2022/08/Value-Added-Goods-and-Services-Tax-Act-2015.pdf`;
).
* **s. 8 (3)**: "The rate of GST is: (a) for a taxable supply that is a zero-rated supply, zero percent; or (b) in any
  other case, 15%."
* **s. 9 (1) (b), (2)**: registration where taxable supplies in a 12 month period exceed the registration threshold;
  "The registration threshold is at least $130,000." (130 000 tala used).
* **Schedule 2 cl. 1** exempt: (a) financial services; (c) "the supply to passengers of transport services by buses and
  taxis"; (f) carriage of passengers by ships within Samoa.
* **Schedule 3 Part 1 cl. 1** zero-rated: (j) "a supply of educational services"; (k) "a supply of medical goods or
  services provided in hospitals"; (l) "a supply of water"; (o) electricity supplied under the Electric Power
  Corporation Act 1980.
The 2018 revised text is the latest official version reached; the 15 % rate is taken as in force in 2025.
-/

namespace WsGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Value added goods and services tax", standard := 1500, threshold := 130000,
    classOf := fun gd => match gd with
      | .financial | .transport => .exempt
      | .education | .health | .water | .electricity => .zero
      | _ => .standard }

def vatStatute : String := "VAGST Act 2015 s. 8 (3) (15 %), s. 9 (2) ($130,000), Schedule 2 cl. 1, Schedule 3 Part 1 cl. 1"

/-! ## Excise tax on cigarettes (5121; 2025 fix, ws 3)
Excise Tax Rate Amendment Act 2023 (No. 5) s. 1 (2) and Schedule, columns 5 (from 1 July 2024) and 6 (from 1 July 2025):
2402.2000 cigarettes containing tobacco $282.82 per 1000 sticks, substituted by $296.96 from 1 July 2025 (scan, OCR via the
archive). Cigars, other tobacco (per kg), alcohol and fuel: listed, not computed. -/
def exciseRules : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 28282, perUnitDen := 100000, validTo := "2025-07-01",
     statute := "Excise Tax Rates Act 1984 Schedule, 2402.2000, as amended by the Excise Tax Rate Amendment Act 2023 (No. 5), column 5 (1 July 2024): $282.82 per 1000" },
   { good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 29696, perUnitDen := 100000, validFrom := "2025-07-01",
     statute := "Excise Tax Rates Act 1984 Schedule, 2402.2000, as amended by the Excise Tax Rate Amendment Act 2023 (No. 5), column 6 (1 July 2025): $296.96 per 1000" },
   { good := .other, sub := "cigar", name := "Excise tax (cigars, cheroots and cigarillos)",
     perUnitNum := 29696, perUnitDen := 100000, validFrom := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2402.1000, column 6: $296.96 per 1000 sticks from 1 July 2025" },
   { good := .other, sub := "twistOrStickTobacco", name := "Excise tax (twist or stick tobacco)",
     perKgNum := 31618, perKgDen := 100, validFrom := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2403.1010, column 6: $316.18 per kg from 1 July 2025" },
   { good := .other, sub := "chewingTobacco", name := "Excise tax (chewing tobacco)",
     perKgNum := 31618, perKgDen := 100, validFrom := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2403.1910, column 6: $316.18 per kg from 1 July 2025" },
   { good := .other, sub := "twistTobacco", name := "Excise tax (twist tobacco)",
     perKgNum := 31618, perKgDen := 100, validFrom := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2403.1920, column 6: $316.18 per kg from 1 July 2025" },
   { good := .other, sub := "rollYourOwnTobacco", name := "Excise tax (coarse shredded tobacco)",
     perKgNum := 31618, perKgDen := 100, validFrom := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2403.1930, column 6: $316.18 per kg from 1 July 2025" },
   { good := .other, sub := "stickTobacco", name := "Excise tax (stick tobacco)",
     perKgNum := 31618, perKgDen := 100, validFrom := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2403.1940, column 6: $316.18 per kg from 1 July 2025" },
   { good := .other, sub := "otherSmokingTobacco", name := "Excise tax (other smoking tobacco)",
     perKgNum := 31618, perKgDen := 100, validFrom := "2025-07-01",
     statute := "Excise Tax Rate Amendment Act 2023 Schedule, 2403.1990, column 6: $316.18 per kg from 1 July 2025" }]

def families : List Family :=
  [{ name := "5111 Value Added Goods and Services Tax", covers := [.vat],
     run := fun _ g _ =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else []) },
   { exciseRuleFamily "Excise tax" exciseRules with run := fun _ g _ => (exciseRuleCharges exciseRules g).filter (0 < ·.due) }]

def absent : List Absent :=
  []

def notes : List String := ["WS 5111: VAGST Act 2015 (official version as at 31 December 2018)"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .spirits || s.good == .wine || s.good == .beer || s.good == .petrol || s.good == .diesel || s.good == .nonAlcoholic) then ["excise (Excise Tax Rates Act 1984 Schedule, as amended to 2019 and later) on alcohol, fuel and soft drinks not modelled"] else [])
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .transport) then ["zero-rating of medical supplies covers hospitals only (Schedule 3 cl. 1 (k)); transport exemption covers buses, taxis and domestic ships only; applied to the whole class"] else [])

#guard vat.embedded { good := .clothing, amount := 1150 } == 150
def dx (y : Nat) (s : Spend) (x : SpendX) : List Int := (exciseRules.filter (·.appliesTo y s x)).map (·.duty y s x)
-- 1000 cigarettes: $282.82 to 30.6.2025, $296.96 from 1.7.2025 (the kernel rounds down to whole tala)
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 1000000 } { date := "2025-06-30" } == [282]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 1000000 } { date := "2025-07-01" } == [296]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 100000000 } { date := "2025-06-30" } == [28282]
#guard dx 2025 { good := .cigarettes, amount := 0, quantity := 100000000 } { date := "2025-07-01" } == [29696]
#guard dx 2026 { good := .other, amount := 0 } { massG := 1000, sub := "stickTobacco", date := "2026-01-01" } == [316]
#guard dx 2026 { good := .other, amount := 0 } { massG := 1000, sub := "chewingTobacco", date := "2026-01-01" } == [316]
#guard vat.embedded { good := .water, amount := 1150 } == 0
#guard vat.net { turnover := 130000, sales := [{ good := .other, net := 130000 }] } == 0

end WsGlobal.Consumption
