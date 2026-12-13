import MnGlobal.Consumption
/-! Exact-value pins for the 2026 excise and fuel-tax literals (ltm-o7c). Expected values are worked by hand from
Law on Excise Tax 2006 (lawId=434) art. 6.1 / 6.1.1 (2025-01-01 to 2027-01-01 column) and Law on Petrol and Diesel
Fuel Tax 1995 (lawId=28) art. 6; quantity 123457 thousandths of a litre = 123.457 l; results rounded down. -/
open TaxKernel TaxKernel.Global Lean

namespace MnGlobal.Pins
open MnGlobal.Consumption

def exciseG (lines : List Spend) (subs : List String) : CanonGlobal :=
  { id := "t", year := 2026, household := { id := "t" }, consumption := lines,
    raw := Json.mkObj [("consumption", Json.arr (subs.map fun s => Json.mkObj [("sub", Json.str s)]).toArray)] }

def sl (g : Good) (a : Int) : Spend := { good := g, amount := 10000000, quantity := 123457, abvBp := a }

def abvs : List Int := [2499, 2500, 3399, 3400, 3599, 3600, 3999, 4000, 100000]

/- provenance: statute (Excise Tax Law art. 6.1.1, vodka and other spirits, 2025-2027 column: "25 хүртэл" 3900, 25-34 % 7700,
   34-36 % 10440, 36-40 % 11500, "40 ба түүнээс дээш" 34450 tugrik/l. 123.457 l x 3900 = 481482.3; x7700 = 950618.9;
   x10440 = 1288891.08; x11500 = 1419755.5; x34450 = 4253093.65 -> floor; abv 100.01 % gives no charge) -/
#guard (mnClassifiedCharges2025 (exciseG ((abvs ++ [100001]).map (sl .spirits)) (List.replicate 10 ""))).map (·.due)
  == [481482, 950618, 950618, 1288891, 1288891, 1419755, 1419755, 4253093, 4253093]

/- provenance: statute (Excise Tax Law art. 6.1.1, cognac, whisky, rum, gin, 2025-2027 column: 9600, 19200 (25-34 %), 26100 (34-36 %),
   28700 (36-40 %), 44000 (40 % and above) tugrik/l. 123.457 x 9600 = 1185187.2; x19200 = 2370374.4; x26100 = 3222227.7;
   x28700 = 3543215.9; x44000 = 5432108 -> floor) -/
#guard (mnClassifiedCharges2025 (exciseG (abvs.map (sl .spirits)) (List.replicate 9 "whisky"))).map (·.due)
  == [1185187, 2370374, 2370374, 3222227, 3222227, 3543215, 3543215, 5432108, 5432108]

/- provenance: statute (Excise Tax Law art. 6.1 table: wine below 35 % 870, "35 ба түүнээс дээш" 7830 tugrik/l; beer 350 tugrik/l;
   cigarettes 4180 tugrik per 100 sticks. 123.457 x 870 = 107407.59; x7830 = 966668.31; x350 = 43209.95;
   123.457 sticks x 41.80 = 5160.50 -> floor) -/
#guard (mnClassifiedCharges2025 (exciseG [sl .wine 3499, sl .wine 3500, sl .beer 500, sl .cigarettes 0] ["", "", "", ""])).map (·.due)
  == [107407, 966668, 43209, 5160]

/- provenance: statute (Excise Tax Law art. 6.1 table item 3: industrial domestic milk spirit 350 tugrik/l; 123.457 x 350 = 43209.95 -> 43209) -/
#guard (mnClassifiedCharges2025 (exciseG [sl .spirits 4000] ["mnIndustrialMilkAlcohol"])).map (·.due) == [43209]

/- provenance: statute (Excise Tax Law art. 6.1 table item 7: loose tobacco 3130 tugrik/kg; 1234567 g = 1234.567 kg x 3130 = 3864194.71 -> 3864194) -/
#guard mnClassifiedDuty2025 { id := "t", year := 2026, household := { id := "t" } } { good := .tobaccoOther, amount := 10000, quantity := 0 }
  { sub := "mnLooseTobacco", imported := false, massG := 1234567 } == some 3864194

/- provenance: statute (Law on Petrol and Diesel Fuel Tax 1995 art. 6: diesel 2140, petrol <=90 RON 20350, >90 RON 25700 tugrik/t;
   1234567 g = 1.234567 t: x2140 = 2641.97; x20350 = 25123.44; x25700 = 31728.37 -> floor) -/
#guard [(mnFuelTaxDuty { good := .diesel, amount := 5000000, quantity := 1000 } { massG := 1234567 }).map (·.2),
  (mnFuelTaxDuty { good := .petrol, amount := 5000000, quantity := 1000 } { sub := "ron90OrLess", massG := 1234567 }).map (·.2),
  (mnFuelTaxDuty { good := .petrol, amount := 5000000, quantity := 1000 } { sub := "ronAbove90", massG := 1234567 }).map (·.2)]
  == [some 2641, some 25123, some 31728]

end MnGlobal.Pins
