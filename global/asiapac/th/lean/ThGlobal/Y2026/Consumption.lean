import ThGlobal.Consumption

/-! # Thailand 2026: ภาษีสรรพสามิต (5121)

Excise Department law database (list of tariff regulations in force, read 22.11.2026): after ฉบับที่ 42 the
regulations are ฉบับที่ 43 (06.01/06.02 PHEV cars, 1.1.2026), 44 (antique cars, 12.9.2025), 45 (17.01 entertainment
venues, 1.1.2026), 46 (06.01-06.03 cars and pickups, 07.01 motorcycles, 1.1.2026) and **ฉบับที่ 47** พ.ศ. 2569 (Royal Gazette
143/66 ก, 27.10.2026): 01.01 (4) gasohol E20 **0.358 baht per litre from 28.10.2026 to
27.1.2027** (6.000 before) and 01.05 (5/1) diesel B20 (not a separate line here). None touches 01.01 (1), (3), 01.05 (1)-(2),
13.01, 13.02 or 14.01: benzine 7.500, E10 6.750, diesel 7.440 (ฉบับที่ 42, from 7.5.2025), beer, wine, spirits (ฉบับที่ 39)
and cigarettes (ฉบับที่ 17) are the 2025 rules. The annual vehicle tax (ภาษีรถประจำปี) stays not modelled for 2026. -/

namespace ThGlobal.Y2026
open TaxKernel TaxKernel.Global ThGlobal.Consumption

/-- 2026 fuel windows (the E20 change of ฉบับที่ 47 splits the year), then the drinks and tobacco rules -/
def thPeriods26 : List (List ExciseRule) :=
  [thFuel "" "2026-10-28" 6750 7500 6000 7440 "ฉบับที่ 42 (from 7 May 2025; ฉบับที่ 43-46 leave 01.01 and 01.05)",
   thFuel "2026-10-28" "" 6750 7500 358 7440 "ฉบับที่ 47 (01.01 (4) E20 0.358 from 28 Oct 2026 to 27 Jan 2027); others ฉบับที่ 42",
   thDrinksTobacco.map fun r => { r with statute := r.statute ++ "; 2026: ฉบับที่ 43-47 leave 13.01, 13.02, 14.01 (Excise Department list, 22.11.2026)" }]

def excise26 (g : CanonGlobal) : List Charge :=
  thPeriods26.flatMap fun rs => exciseRuleCharges rs g (firstOnly := true)

-- 100 l of E20: 600 baht to 27.10.2026, 35 baht (35.8) from 28.10.2026; the same in 2025 from 7.5.2025: 600
#guard ((thPeriods26.getD 0 []).find? (fun e => e.sub == "e20")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 600
#guard ((thPeriods26.getD 1 []).find? (fun e => e.sub == "e20")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 35
#guard ((thPeriods.getD 1 []).find? (fun e => e.sub == "e20")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 600
-- E10 and diesel the same on both sides of 28.10.2026 and as in 2025 (from 7.5.2025): 100 l E10 675, diesel 744
#guard ((thPeriods26.getD 1 []).find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 675
#guard ((thPeriods26.getD 0 []).find? (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 3500, quantity := 100000 } {}) == some 744
#guard ((thPeriods.getD 1 []).find? (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 3500, quantity := 100000 } {}) == some 744
#guard (thPeriods26.getD 2 []).length == thDrinksTobacco.length

end ThGlobal.Y2026
