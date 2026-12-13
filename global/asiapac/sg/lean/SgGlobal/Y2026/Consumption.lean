import SgGlobal.Consumption
import SgGlobal.ChargeIds

/-! # Singapore 2026: excise duties (5121; builder 6, research reviewer H6 sg 1, grade B)

Singapore Customs List of Dutiable Goods, current PDF (created 12.2.2026, page updated 9.3.2026, read 22.11.2026 by reviewer
H6) against the archived lists of 30.8.2025 and 11.2.2026: every tobacco line (2401-2404) is raised about 20 %:
**2402 20 90 cigarettes 49.1 -> 58.9 cents for every gram or part thereof of each stick**, **2402 10 00 cigars and tobacco
by weight $491 -> $589 per kg**. Every other line is equal: motor spirit $7.90 / $6.60 per dal, automotive diesel $2.00
per dal, beer $60, wine and spirits $88 per litre of alcohol. Customs (Duties) (Amendment No. 2) Order 2026, S 67/2026, para. 1 comes into operation
on **12.2.2026 at 5 p.m.**; para. 2(a)-(d) names the HS codes and old/new rates. Official Gazette
https://assets.egazette.gov.sg/2026/Legislative%20Supplements/Subsidiary%20Legislation%20Supplement/067.pdf
SHA-256 c4356551e13e7c3b1c8b7d33c98b99ec0a50729b2763cbb0317c1157e47e515c.
The kernel input date has only day precision. This model chooses the new branch for all dated
12 February lines, so a line before 5 p.m. that day is not represented correctly; an explicit
time-aware event input and unsupported classification are still needed. -/

namespace SgGlobal.Y2026
open TaxKernel TaxKernel.Global SgGlobal.Consumption

def sgList26 : String := "; 2026: unchanged in the List of Dutiable Goods of 12.2.2026 (reviewer H6, A)"

def sgSt26 (hs r : String) : String :=
  s!"Customs Act 1960; Customs (Duties) Order; Customs (Duties) (Amendment No. 2) Order 2026 S 67/2026 para. 1-2, effective 12.2.2026 at 5 p.m.; HS {hs}: {r}; date-only model uses new branch for all 12 February lines (time-of-day unresolved)"

/-- the 2025 rules other than tobacco, unchanged in 2026 -/
def sgOther26 : List ExciseRule :=
  (sgExcise.filter fun r => r.good != .cigarettes && r.good != .tobaccoOther).map fun r => { r with statute := r.statute ++ sgList26 }

/-- the 2025 tobacco rules to 11.2.2026 -/
def sgTobaccoOld26 : List ExciseRule :=
  ((sgTobaccoMore ++ sgExcise).filter fun r => r.good == .cigarettes || r.good == .tobaccoOther).map fun r =>
    { r with validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 12), statute := r.statute ++ "; 2026: to 11.2.2026" }

/-- Exact H.S. weight classes amended by S 67/2026 para. 2(a), (c). -/
def sgTobaccoMore26 : List ExciseRule :=
  [{ good := .cigarettes, sub := SgGlobal.SgSub.«24022010».text, name := "Excise duty (beedies HS 24022010)", chargeId := some SgGlobal.ChargeIds.ExciseDutyBeediesHs24022010,
     perKgNum := 454, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 12), statute := sgSt26 "2402 20 10" "$454.00 per kgm" }]
  ++ (sgTobacco446MoreCodes.map fun hs =>
    { good := .tobaccoOther, sub := hs.text, name := "Excise duty (tobacco H.S. weight class)", chargeId := some SgGlobal.ChargeIds.ExciseDutyTobaccoHSWeightClass,
      perKgNum := 535, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 12), statute := sgSt26 hs.text "$535.00 per kgm" })
  ++ (sgTobacco378MoreCodes.map fun hs =>
    { good := .tobaccoOther, sub := hs.text, name := "Excise duty (tobacco H.S. weight class)", chargeId := some SgGlobal.ChargeIds.ExciseDutyTobaccoHSWeightClass,
      perKgNum := 454, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 12), statute := sgSt26 hs.text "$454.00 per kgm" })

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sgTobaccoMore26.length == 17

/-- the tobacco rates from 12.2.2026 -/
def sgTobacco26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise duty (cigarettes)", chargeId := some SgGlobal.ChargeIds.ExciseDutyCigarettes, perUnitNum := 589, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 12),
     statute := sgSt26 "2402 20 90" "58.9 cents for every gram or part thereof of each stick (sticks of up to 1 g)" },
   { good := .tobaccoOther, sub := SgGlobal.SgSub.«24011050».text, name := "Excise duty (unmanufactured tobacco HS 24011050)", chargeId := some SgGlobal.ChargeIds.ExciseDutyUnmanufacturedTobaccoHs2401105,
     perKgNum := 535, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 12), statute := sgSt26 "2401 10 50" "$535.00 per kgm" },
   { good := .tobaccoOther, name := "Excise duty (cigars and tobacco by weight)", chargeId := some SgGlobal.ChargeIds.ExciseDutyCigarsAndTobaccoByWeight, perKgNum := 589, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 12),
     statute := sgSt26 "2402 10 00" "$589.00 per kg" }]

def excise26 (g : CanonGlobal) : List Charge :=
  [sgOther26, sgTobaccoOld26, sgTobaccoMore26 ++ sgTobacco26].flatMap fun rs => exciseRuleCharges rs g (firstOnly := true)

-- 20 sticks (up to 1 g each): $9.82 to 11.2.2026 (as in 2025), $11.78 from 12.2.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((sgTobaccoOld26.find? (fun r => r.good == .cigarettes && r.sub == "")).map fun r => r.dutyOn { good := .cigarettes, amount := 15, quantity := 20000 } {}) == some 9
#guard ((sgTobacco26.getD 0 default).dutyOn { good := .cigarettes, amount := 15, quantity := 20000 } {}) == 11
#guard ((sgExcise.find? (·.good == .cigarettes)).map fun r => r.dutyOn { good := .cigarettes, amount := 15, quantity := 20000 } {}) == some 9
#guard ((sgTobacco26.find? (fun r => r.good == .tobaccoOther && r.sub == "")).map (·.perKgNum)) == some 589
#guard ((sgTobaccoOld26.find? (fun r => r.good == .tobaccoOther && r.sub == "")).map (·.perKgNum)) == some 491
#guard ((sgTobacco26.find? (fun r => r.sub == "24011050")).map (·.perKgNum)) == some 535
#guard ((sgTobaccoOld26.find? (fun r => r.sub == "24011050")).map (·.perKgNum)) == some 446
#guard sgOther26.length + sgTobaccoOld26.length == sgExcise.length + sgTobaccoMore.length
#guard sgTobaccoOld26.all (·.validTo == some (TaxKernel.Global.CalDay.ymd 2026 2 12)) && sgTobacco26.all (·.validFrom == some (TaxKernel.Global.CalDay.ymd 2026 2 12))

-- provenance: statute (Customs (Duties) (Amendment No. 2) Order 2026 S 67/2026 para. 2, effective 12.2.2026; Singapore Customs dutiable goods page held exchange/law/SG/customs_dutiable_20261127.html sha256 83c45384fd6e109a…: "excise duty = S$0.589/g", "S$535/kg"; rates "$454.00 per kgm" / "$535.00 per kgm" per HS line as in sgSt26)
-- arithmetic: 2000 g of cigarettes (quantity 2000000 mg) * 0.589 = 1178
#guard ((sgTobacco26.getD 0 default).dutyOn { good := .cigarettes, amount := 15, quantity := 2000000 } {}) == 1178
-- arithmetic: S 67/2026 lines: beedies 2402 20 10 at 454; 13 HS lines at 535; 3 HS lines at 454 -> 4 lines at 454
#guard ((sgTobaccoMore26.getD 0 default).perKgNum) == 454
#guard (sgTobaccoMore26.filter (·.perKgNum == 535)).length == 13 && (sgTobaccoMore26.filter (·.perKgNum == 454)).length == 4
#guard sgTobaccoMore26.all (·.validFrom == some (TaxKernel.Global.CalDay.ymd 2026 2 12))

end SgGlobal.Y2026
