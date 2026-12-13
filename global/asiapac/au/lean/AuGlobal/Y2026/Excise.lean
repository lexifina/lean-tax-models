import AuGlobal.Consumption

/-! # Australia, key 2026 (events of calendar 2026): excise (5121; builder 6, research reviewer H6 au 1, B)

Since kernel 2.13.0 key 2026 answers the event taxes of calendar 2026 (event period 1.1-31.12.2026); the 2025 windows
below are clamped away there. ATO excise rate tables (Internet Archive captures; the 2025 rates as in `AuGlobal.Consumption`, the 2026
ones read by reviewer H6, 22.11.2026), Excise Tariff Act 1921 Schedule as indexed:
* **items 10.5 / 10.10 / 10.15 fuel**, $ per litre: 0.508 (to 3.8.2025), 0.516 (from 4.8.2025), **0.526 from 2.2.2026**,
  **0.206 from 1.4.2026** (cut of 60.9 % to 30.6.2026), **0.366 from 1.7.2026**,
  **0.537 from 3.8.2026** (ATO tables, research H6; B).
* **alcohol**, $ per litre of alcohol: the 3.2.2025 and 4.8.2025 rates, then **from 2.2.2026** beer 1.1 54.74, 1.5/1.10
  63.75; spirits 107.99; brandy 100.85.
* **tobacco** (Commonwealth Gazette notices C2026G00095 and C2026G00551): item 5.1 $1.49832 per stick / item 5.5
  $2,397.31 per kg through 2.3.2026; $1.52829 / $2,445.26 from 3.3.2026 through 31.8.2026; $1.55274 / $2,587.90 from
  1.9.2026.
* **beer and spirits from 3.8.2026** (seat Q2, 26.11.2026): Commonwealth Government Notices Gazette C2026G00508,
  Notice of Substituted Rates of Excise Duty No. 3 (2026) under s. 6A(9), "on and from 3 August 2026": item 1.1 $55.83,
  items 1.5 and 1.10 $65.03, items 2, 3.2 and 3.10 $110.15, item 3.1 (brandy) $102.87 per litre of alcohol (A). -/

namespace AuGlobal.Y2026
open TaxKernel TaxKernel.Global AuGlobal.Consumption

/-- fuel windows `(from, to, $/1000 per litre)` -/
def fuelW26 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 8 4)), 508), ((some (TaxKernel.Global.CalDay.ymd 2025 8 4)), (some (TaxKernel.Global.CalDay.ymd 2026 2 2)), 516), ((some (TaxKernel.Global.CalDay.ymd 2026 2 2)), (some (TaxKernel.Global.CalDay.ymd 2026 4 1)), 526), ((some (TaxKernel.Global.CalDay.ymd 2026 4 1)), (some (TaxKernel.Global.CalDay.ymd 2026 7 1)), 206),
   ((some (TaxKernel.Global.CalDay.ymd 2026 7 1)), (some (TaxKernel.Global.CalDay.ymd 2026 8 3)), 366), ((some (TaxKernel.Global.CalDay.ymd 2026 8 3)), none, 537)]

/-- alcohol windows `(from, to, beer ≤ 3 %, beer > 3 %, brandy, spirits)` in $/100 per litre of alcohol -/
def alcW26 : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int × Int × Int × Int) :=
  [(none, (some (TaxKernel.Global.CalDay.ymd 2025 8 4)), 5287, 6157, 9741, 10431), ((some (TaxKernel.Global.CalDay.ymd 2025 8 4)), (some (TaxKernel.Global.CalDay.ymd 2026 2 2)), 5372, 6256, 9897, 10598),
   ((some (TaxKernel.Global.CalDay.ymd 2026 2 2)), (some (TaxKernel.Global.CalDay.ymd 2026 8 3)), 5474, 6375, 10085, 10799)]

def isFuel (r : ExciseRule) : Bool := [TaxKernel.Global.Good.petrol, .diesel, .heatingOil].contains r.good
-- provenance: property (L057 reviewer D14: the fuel rules of a period are told by their good, not by their name: the two tests agree on every rule `auPeriod` makes, whatever its rates)
#guard (auPeriod none none 1 1 1 1 1).all fun r => (r.name == "Excise duty (fuel)") == ([TaxKernel.Global.Good.petrol, .diesel, .heatingOil].contains r.good)

def auPeriods26 : List (List ExciseRule) :=
  fuelW26.map (fun (f, t, x) => (auPeriod f t x 0 0 0 0).filter isFuel)
  ++ alcW26.map (fun (f, t, lo, hi, br, sp) => (auPeriod f t 0 lo hi br sp).filter (fun r => !isFuel r))
  ++ [auTobacco none (some (TaxKernel.Global.CalDay.ymd 2025 9 1)) 140312 215865,
      auTobacco (some (TaxKernel.Global.CalDay.ymd 2025 9 1)) (some (TaxKernel.Global.CalDay.ymd 2026 3 3)) 149832 239731,
      auTobacco (some (TaxKernel.Global.CalDay.ymd 2026 3 3)) (some (TaxKernel.Global.CalDay.ymd 2026 9 1)) 152829 244526,
      auTobacco (some (TaxKernel.Global.CalDay.ymd 2026 9 1)) none 155274 258790]
  ++ [(auPeriod (some (TaxKernel.Global.CalDay.ymd 2026 8 3)) none 0 5583 6503 10287 11015).filter (fun r => !isFuel r)]

def excise26 (g : CanonGlobal) : List Charge :=
  auPeriods26.flatMap fun rs => exciseRuleCharges rs (auBeerNet g) (firstOnly := true)

/-- a line in a period whose rate was not read (or undated: part of its year falls there) -/
def unreadFrom (year : Nat) (x : SpendX) (d : String) : Bool :=
  match dayOfYear? year x.date.text with
  | some n => decide (startDay year d ≤ n)
  | none => decide (startDay year d < daysInYear year)

def exciseNotes26 (_g : CanonGlobal) : List String := []

-- 100 l of petrol: $50 (to 3.8.2025), $51 (from 4.8.2025), $52 (2.2.2026: 52.6), $20 (1.4.2026: 20.6), $36 (1.7.2026: 36.6),
-- $53 (3.8.2026: 53.7); the 2025 model: 50, 51
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (auPeriods26.take 6).map (fun rs => (rs.find? (·.good == .petrol)).map fun e => e.dutyOn { good := .petrol, amount := 200, quantity := 100000 } {}) ==
  [some 50, some 51, some 52, some 20, some 36, some 53]
#guard [1, 2].map (fun i => ((auPeriods.getD i []).find? (fun e => e.good == .petrol)).map (fun e => e.dutyOn { good := .petrol, amount := 200, quantity := 100000 } {})) == [some 50, some 51]
-- 1 l of 40 % spirits: 41.72, 42.39, 43.19 (from 2.2.2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [6, 7, 8].map (fun i => ((auPeriods26.getD i []).find? (fun e => e.good == .spirits && e.sub == "")).map (fun e => e.dutyOn { good := .spirits, amount := 80, quantity := 1000, abvBp := 4000 } {})) == [some 41, some 42, some 43]
-- 100 l of beer at 4.85 % (taxed 3.7 %): 3.7 × 61.57, 62.56, 63.75 = 227.81, 231.47, 235.88
#guard [6, 7, 8].map (fun i => ((auPeriods26.getD i []).find? (fun e => e.good == .beer && e.maxAbvBp == 100000)).map (fun e => e.dutyOn { good := .beer, amount := 600, quantity := 100000, abvBp := 370 } {})) == [some 227, some 231, some 235]
-- 20 cigarettes: 28.06 to 31.8.2025, 29.97 from 1.9.2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [10, 11, 12].map (fun i => ((auPeriods26.getD i []).find? (·.good == .cigarettes)).map fun e => e.dutyOn { good := .cigarettes, amount := 50, quantity := 20000 } {}) == [some 29, some 30, some 31]
#guard ((auPeriods26.getD 10 []).find? (·.good == .cigarettes)).map (fun e => (e.validFrom, e.validTo, e.perUnitNum)) == some ((some (TaxKernel.Global.CalDay.ymd 2025 9 1)), (some (TaxKernel.Global.CalDay.ymd 2026 3 3)), 149832)
#guard ((auPeriods26.getD 11 []).find? (·.good == .cigarettes)).map (fun e => (e.validFrom, e.validTo, e.perUnitNum)) == some ((some (TaxKernel.Global.CalDay.ymd 2026 3 3)), (some (TaxKernel.Global.CalDay.ymd 2026 9 1)), 152829)
#guard ((auPeriods26.getD 12 []).find? (·.good == .cigarettes)).map (fun e => (e.validFrom, e.validTo, e.perUnitNum)) == some ((some (TaxKernel.Global.CalDay.ymd 2026 9 1)), none, 155274)
#guard ((auPeriods26.getD 11 []).find? (·.good == .tobaccoOther)).map (fun e => (e.validFrom, e.validTo, e.perKgNum)) == some ((some (TaxKernel.Global.CalDay.ymd 2026 3 3)), (some (TaxKernel.Global.CalDay.ymd 2026 9 1)), 244526)
#guard ((auPeriods26.getD 12 []).find? (·.good == .tobaccoOther)).map (fun e => (e.validFrom, e.validTo, e.perKgNum)) == some ((some (TaxKernel.Global.CalDay.ymd 2026 9 1)), none, 258790)
#guard ((auPeriods.getD 5 []).find? (·.good == .cigarettes)).map (fun e => (e.validFrom, e.validTo, e.perUnitNum)) == some ((some (TaxKernel.Global.CalDay.ymd 2025 9 1)), none, 149832)
#guard ((auPeriods.getD 5 []).find? (·.good == .tobaccoOther)).map (fun e => (e.validFrom, e.validTo, e.perKgNum)) == some ((some (TaxKernel.Global.CalDay.ymd 2025 9 1)), none, 239731)
#guard auPeriods26.length == 14 && (auPeriods26.take 6).all (·.length == 3) && ((auPeriods26.drop 6).take 3).all (·.length == 4)
#guard ((auPeriods26.drop 9).take 4).all (·.length == 2)
-- the fuel and alcohol windows meet: 30.6/1.7.2026 and 2.8/3.8.2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fuelW26.zip (fuelW26.drop 1)).all (fun ((_, t, _), (f, _, _)) => t == f) && (alcW26.getLast?.map (·.2.1)) == some (some (TaxKernel.Global.CalDay.ymd 2026 8 3))
#guard unreadFrom 2026 { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 8 3)) } "2026-08-03" && !unreadFrom 2026 { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 8 2)) } "2026-08-03"
#guard unreadFrom 2026 { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 3 1)) } "2026-03-01" && !unreadFrom 2026 { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 2 28)) } "2026-03-01"
#guard !unreadFrom 2025 { date := (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 10 1)) } "2026-03-01" && !unreadFrom 2025 {} "2026-03-01"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((auPeriods26.getD 12 []).find? (·.good == .cigarettes)).map (fun e => e.dutyOn { good := .cigarettes, amount := 50, quantity := 20000 } {}) == some 31
-- from 3.8.2026 (Gazette C2026G00508): 1 l of 40 % spirits 0.4 x 110.15 = 44.06; 100 l of beer at 4.85 % 3.7 x 65.03 = 240.61
#guard ((auPeriods26.getD 13 []).find? (fun e => e.good == .spirits && e.sub == "")).map (fun e => e.dutyOn { good := .spirits, amount := 80, quantity := 1000, abvBp := 4000 } {}) == some 44
#guard ((auPeriods26.getD 13 []).find? (fun e => e.good == .beer && e.maxAbvBp == 100000)).map (fun e => e.dutyOn { good := .beer, amount := 600, quantity := 100000, abvBp := 370 } {}) == some 240

end AuGlobal.Y2026

-- B9 statute tests: begin (cigarette excise 2026 at a large quantity, wrong-number detection)
/- B9: the existing guards use 20 cigarettes, so the last digits of the per-stick rate round away (20 x 1.52829 = 30.57 ->
30). Excise Tariff Act 1921 Schedule item 5.1 as substituted by the Notices of Substituted Rates of Excise Duty No. 2 (2026),
C2026G00095, "5.1 $1.52829 per stick" from 3.3.2026, and No. 4 (2026), C2026G00551, "5.1 $1.55274 per stick" from 1.9.2026
(law/fedleg/au_excise_notice_C2026G00095_20260303.pdf, au_excise_notice_C2026G00551_20260901.pdf): 1 234 567 cigarettes ->
1 886 776.39 -> 1 886 776 and 1 916 961.55 -> 1 916 961 (dollars, rounded down). -/
-- provenance: statute (Excise Tariff Act 1921 Schedule item 5.1, notices C2026G00095 / C2026G00551, law/fedleg/au_excise_notice_C2026G00551_20260901.pdf)
#guard [11, 12].map (fun i => ((AuGlobal.Y2026.auPeriods26.getD i []).find? (·.good == .cigarettes)).map fun e =>
    e.dutyOn { good := .cigarettes, amount := 1, quantity := 1234567000 } {}) == [some 1886776, some 1916961]
-- B9 statute tests: end
