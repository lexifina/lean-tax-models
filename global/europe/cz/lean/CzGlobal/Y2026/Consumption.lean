import CzGlobal.Consumption

/-! # CZ 2026: daň z přidané hodnoty (5111) and spotřební daně (5121) (QA fix, y2026, 2026-11-22)

The 2025 family (CzGlobal/Consumption.lean) with the 2026 cigarette rate. 
zákon 353/2003 Sb. **§ 104 odst. 1** as in force in 2026 (e-Sbírka, read at HEAD): cigarety "30 %", "2,39 Kč/kus",
"celkem nejméně však 4,66 Kč/kus" (2025: 2,28 Kč/kus, nejméně 4,44 Kč/kus; the yearly steps of zákon 349/2023 Sb.).
DPH (zákon 235/2004 Sb.: last amendment 126/2025, 2025-07-01, 21 / 12 %) and the fuel, spirits, wine and heating-oil
rates of 353/2003 (no 2026 amendment; last 218/2025, 2025-07-01; czechia-law): the 2025 definitions, each charge
citing that evidence. The minimum binds below 7 566,67 Kč per 1 000 cigarettes in 2026 (30 % x P + 2 390 = 4 660).
-/

namespace CzGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def ev : String :=
  "zákon 235/2004 DPH: last amendment 126/2025 (2025-07-01), 21 / 12 % (czechia-law); zákon 353/2003 fuel, spirits, wine, heating oil: no 2026 amendment (last 218/2025, 2025-07-01; czechia-law)"

def cigStatute : String :=
  "zákon 353/2003 Sb. § 104 (1) as in force 2026 (e-Sbírka): 30 % + 2,39 Kč/kus, nejméně 4,66 Kč/kus"

def excise : Excise :=
  { CzGlobal.Consumption.excise with
    rates := CzGlobal.Consumption.excise.rates.map fun r =>
      if r.good == .cigarettes then { r with perUnitNum := 239, minNum := 466, statute := cigStatute } else r }

def isTobacco (ch : Charge) : Bool := ch.tax.startsWith "Spotřební daň z tabákových"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 DPH, 5121 spotřební daně", covers := [.vat, .excise],
     run := fun args g prev =>
       ((if g.consumption.isEmpty then [] else [CzGlobal.Consumption.vat.basketCharge g.consumption CzGlobal.Consumption.vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [CzGlobal.Consumption.vat.businessCharge g.company CzGlobal.Consumption.vatStatute] else [])
       ++ excise.charges g.consumption).map fun ch => if isTobacco ch then ch else { ch with statute := ch.statute ++ "; 2026: " ++ ev } }]

-- 2026: 1 000 cigarettes at 5 000 Kč: 1 500 + 2 390 < 4 660 (the minimum binds); at 9 000 Kč: 2 700 + 2 390 = 5 090
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 4660
#guard excise.duty { good := .cigarettes, amount := 9000, quantity := 1000000 } == 5090
-- the year boundary: the 2025 definition on the same cases (minimum 4 440; 2 700 + 2 280)
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 4440
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 9000, quantity := 1000000 } == 4980
-- around the 2026 minimum (7 566,67 Kč): 7 500 Kč binds (2 250 + 2 390 = 4 640 < 4 660), 8 000 Kč does not (4 790)
#guard excise.duty { good := .cigarettes, amount := 7500, quantity := 1000000 } == 4660
#guard excise.duty { good := .cigarettes, amount := 8000, quantity := 1000000 } == 4790
-- 2025 at 7 500 Kč: 2 250 + 2 280 = 4 530 > 4 440 (no minimum)
#guard CzGlobal.Consumption.excise.duty { good := .cigarettes, amount := 7500, quantity := 1000000 } == 4530
-- other excises unchanged
#guard excise.duty { good := .petrol, amount := 40000, quantity := 1000000 } == 12840
#guard excise.duty { good := .diesel, amount := 40000, quantity := 1000000 } == 9950

end CzGlobal.Y2026.Consumption
