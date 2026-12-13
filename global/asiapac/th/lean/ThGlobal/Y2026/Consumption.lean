import ThGlobal.Sub
import ThGlobal.Consumption

/-! # Thailand 2026: ภาษีสรรพสามิต (5121; builder 6, research reviewer H6 th 3, grade A)

Excise Department law database (list of tariff regulations in force, read 22.11.2026 by reviewer H6): after ฉบับที่ 42 the
regulations are ฉบับที่ 43 (06.01/06.02 PHEV cars, 1.1.2026), 44 (antique cars, 12.9.2025), 45 (17.01 entertainment
venues, 1.1.2026), 46 (06.01-06.03 cars and pickups, 07.01 motorcycles, 1.1.2026) and **ฉบับที่ 47** พ.ศ. 2569 (Royal Gazette
143/66 ก, 27.10.2026; `y2026/research/src/th/mr47_ocr.txt`): 01.01 (4) gasohol E20 **0.358 baht per litre from 28.10.2026 to
27.1.2027** (6.000 before) and 01.05 (5/1) diesel B20 (not a separate line here). None touches 01.01 (1), (3), 01.05 (1)-(2),
13.01, 13.02 or 14.01: benzine 7.500, E10 6.750, diesel 7.440 (ฉบับที่ 42, from 7.5.2025), beer, wine, spirits (ฉบับที่ 39)
and cigarettes (ฉบับที่ 17) are the 2025 rules. The annual vehicle tax (ภาษีรถประจำปี) stays not modelled for 2026 (C). -/

namespace ThGlobal.Y2026
open TaxKernel TaxKernel.Global ThGlobal.Consumption

/-- 2026 fuel windows (the E20 change of ฉบับที่ 47 splits the year), then the drinks and tobacco rules -/
def thPeriods26 : List (List ExciseRule) :=
  [thFuel none (some (TaxKernel.Global.CalDay.ymd 2026 10 28)) 6750 7500 6000 7440 "ฉบับที่ 42 (from 7 May 2025; ฉบับที่ 43-46 leave 01.01 and 01.05)",
   thFuel (some (TaxKernel.Global.CalDay.ymd 2026 10 28)) none 6750 7500 358 7440 "ฉบับที่ 47 (01.01 (4) E20 0.358 from 28 Oct 2026 to 27 Jan 2027); others ฉบับที่ 42",
   thDrinksTobacco.map fun r => { r with statute := r.statute ++ "; 2026: ฉบับที่ 43-47 leave 13.01, 13.02, 14.01 (Excise Department list, 22.11.2026)" }]

/- MR42/2568 clauses2-3, MR47/2569 clause2:
"ลิตร เศษของลิตร ให้นับเป็นหนึ่งลิตร". Dated2026 assessed fuel volumes count
each partial litre as one litre. Existing product classes, rates and monetary rounding
remain in the tariff rules. owners/TH/TH21_SOURCE_REVIEW.md records sources/conditions. -/
def excise26 (g : CanonGlobal) : List Charge :=
  thPeriods26.flatMap fun rs =>
    (consumptionX g).flatMap fun (s, x) =>
      ((rs.filter (fun r => r.appliesTo g.year s x)).take 1).map fun r =>
        let fuel := (s.good == .petrol && [ThGlobal.ThSub.unstated, ThGlobal.ThSub.«e10», ThGlobal.ThSub.«benzine», ThGlobal.ThSub.«e20»].contains (ThGlobal.ThSub.ofText x.sub))
          || (s.good == .diesel && ThGlobal.ThSub.ofText x.sub == ThGlobal.ThSub.unstated)
        -- MR39 clause2: ordinary beer / grape wine, exact pure-alcohol and value components.
        -- The existing2025 arithmetic helper is independent of the event year.
        -- Conditions and source versions: owners/TH/TH22_SOURCE_REVIEW.md.
        let drink := ThGlobal.ThSub.ofText x.sub == ThGlobal.ThSub.unstated && (s.good == .beer || s.good == .wine)
        -- MR2 clause2 item13.02(2)(a); Act152 excludes strength at or below0.5 degrees.
        -- Existing assessed commercial white-spirit class; other classes retain their paths.
        -- Source versions and remaining conditions: owners/TH/TH23_SOURCE_REVIEW.md.
        let white := s.good == .spirits && ThGlobal.ThSub.ofText x.sub == ThGlobal.ThSub.«white»
          && s.abvBp > 50 && s.abvBp <= 10000
        -- The subtype states assessed commercial tariff item13.02(2)(b)2:
        -- neither white/rectified spirits nor noncommercial item(2/1).
        -- MR2 clause2 and Act16/17/152; owners/TH/TH25_SOURCE_REVIEW.md.
        let otherDistilled := s.good == .spirits && ThGlobal.ThSub.ofText x.sub == ThGlobal.ThSub.«13.02(2)(b)2»
          && s.abvBp > 50 && s.abvBp <= 10000
        if g.year == 2026 && otherDistilled && s.amount >= 0 && s.quantity >= 0
          && (x.date == TaxKernel.Global.DateIn.absent || thDate x.date.text 2026) then
          charge .excise r.name s.amount (fun _ => r.value s x)
            (fun _ => thMeasuredDue2025 r s)
            (event := x.sub) (bearer := .consumer)
            (statute := r.statute ++ "; ExciseAct2560 ss16-17(1),152; MR2/2560 clause2 item13.02(2)(b)2: stated assessed commercial class, exact components until whole-THB output; https://lawelcs.excise.go.th/")
        else if g.year == 2026 && white && s.amount >= 0 && s.quantity >= 0
          && (x.date == TaxKernel.Global.DateIn.absent || thDate x.date.text 2026) then
          charge .excise r.name s.amount (fun _ => r.value s x)
            (fun _ => thMeasuredDue2025 r s)
            (event := "white") (bearer := .consumer)
            (statute := r.statute ++ "; ExciseAct2560 ss16-17(1),152; MR2/2560 clause2 item13.02(2)(a): white-spirit components retained until whole-THB output; https://lawelcs.excise.go.th/")
        else if g.year == 2026 && drink && s.amount >= 0 && s.quantity >= 0
          && (x.date == TaxKernel.Global.DateIn.absent || thDate x.date.text 2026) then
          charge .excise r.name s.amount (fun _ => r.value s x)
            (fun _ => thMeasuredDue2025 r s)
            (event := s.good.name) (bearer := .consumer)
            (statute := r.statute ++ "; ExciseAct2560 ss16-17(1); MR39/2567 clause2: value and pure-alcohol components retained until whole-THB output; https://lawelcs.excise.go.th/")
        else if g.year != 2026 || !fuel || !thDate x.date.text 2026 then r.toCharge g.year s x else
        let measured := { s with quantity := divR .up (pos s.quantity) 1000 * 1000 }
        let c := r.toCharge g.year measured x
        { c with statute := c.statute ++ "; MR42 clauses2-3 / MR47 clause2: ลิตร เศษของลิตร ให้นับเป็นหนึ่งลิตร; https://lawelcs.excise.go.th/" }

-- 100 l of E20: 600 baht to 27.10.2026, 35 baht (35.8) from 28.10.2026; the same in 2025 from 7.5.2025: 600
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((thPeriods26.getD 0 []).find? (fun e => e.sub == "e20")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 600
#guard ((thPeriods26.getD 1 []).find? (fun e => e.sub == "e20")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 35
#guard ((thPeriods.getD 1 []).find? (fun e => e.sub == "e20")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 600
-- E10 and diesel the same on both sides of 28.10.2026 and as in 2025 (from 7.5.2025): 100 l E10 675, diesel 744
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((thPeriods26.getD 1 []).find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.dutyOn { good := .petrol, amount := 3500, quantity := 100000 } {}) == some 675
#guard ((thPeriods26.getD 0 []).find? (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 3500, quantity := 100000 } {}) == some 744
#guard ((thPeriods.getD 1 []).find? (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 3500, quantity := 100000 } {}) == some 744
#guard (thPeriods26.getD 2 []).length == thDrinksTobacco.length

end ThGlobal.Y2026
