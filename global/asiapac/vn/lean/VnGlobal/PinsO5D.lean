import VnGlobal.Model
import VnGlobal.Y2026.Model
import VnGlobal.Anchors

/-!
# Exact-value pins (agent O5D, 13 Dec 2026) for the literal sites in `probe/vn.survivors.tsv`
Expected values are worked by hand from the held texts, never read from the model:
* SCT: 111/VBHN-VPQH 20 May 2026 (Law 66/2025/QH15, in force 1 Jan 2026), SHA256
  9000aa87086ff5d4b9d6da6f31947e776fd095be1fb7fc94e9dc5beac2e77bdb; 08/VBHN-VPQH 2022 (Law 27/2008, to 31 Dec 2025),
  SHA256 4aaca7a3929701712f2c504dde8b14e852dd02546c2a7fe2fc3572be7001ef7e.
* EPT: Nghị quyết 60/2024/UBTVQH15 Điều 1 khoản 1 (2025), Nghị quyết 109/2025/UBTVQH15 (2026 = 2025 amounts).
* CIT: Luật 67/2025/QH15 art. 10; Nghị quyết 43/2026/QH16 art. 2(2) (30 % reduction, revenue ≤ 10 tỷ).
* Social: caps 20 × base pay (46.8 m H1 / 50.6 m H2 2026), UI 20 × regional minimum region I (5.31 m → 106.2 m).
-/
namespace VnGlobal.PinsO5D
open TaxKernel TaxKernel.Global Lean

def car (cls : String) (seats cc : Int) (fuel : String) (hyb : Bool := false) : Json :=
  Json.mkObj [("vnSctClass", toJson cls), ("seats", toJson seats), ("engineCcm", toJson cc), ("fuelClass", toJson fuel),
    ("yearSpecificHybridEligibilityConfirmed", toJson hyb)]
def cls (c : String) : Json := Json.mkObj [("vnSctClass", toJson c)]
def ac (btu : Int) : Json := Json.mkObj [("vnSctClass", toJson "airConditioner"), ("capacityBtu", toJson btu)]
def moto (cc : Int) : Json := Json.mkObj [("vnSctClass", toJson "motorcycle"), ("engineCcm", toJson cc)]

/-! ## SCT table I.4(a) passenger cars ≤ 9 seats, both years: each band edge on both sides. -/
-- provenance: statute (111/VBHN-VPQH 2026 and 08/VBHN-VPQH 2022 table I.4(a): "từ 1.500 cm3 trở xuống 35"; "trên 1.500 ... 2.000 ... 40"; "trên 2.000 ... 2.500 ... 50"; "trên 2.500 ... 3.000 ... 60"; "trên 3.000 ... 4.000 ... 90"; "trên 4.000 ... 5.000 ... 110"; "trên 5.000 ... 6.000 ... 130"; "trên 6.000 cm3 150"; percent → bp)
#guard [1500, 1501, 2000, 2001, 2500, 2501, 3000, 3001, 4000, 4001, 5000, 5001, 6000, 6001].map VnGlobal.CoverageSct.passengerBp
  == [3500, 4000, 4000, 5000, 5000, 6000, 6000, 9000, 9000, 11000, 11000, 13000, 13000, 15000]
-- provenance: statute (table I.4(a)-(c): ≤ 9 seats by engine; "10 đến dưới 16 ... 15"; "16 đến dưới 24 ... 10"; art2 "dưới 24 chỗ": 24 seats out of scope → 0)
#guard [9, 10, 15, 16, 23, 24].map (fun s => VnGlobal.CoverageSct.rate 2026 (car "passengerCar" s 1000 "ordinary"))
  == [some 3500, some 1500, some 1500, some 1000, some 1000, some 0]
-- provenance: statute (table I.4(d) mixed passenger-cargo: "2.500 cm3 trở xuống 15", "trên 2.500 ... 3.000 ... 20", "trên 3.000 ... 25")
#guard [2500, 2501, 3000, 3001].map (fun c => VnGlobal.CoverageSct.rate 2026 (car "mixedPassengerCargo" 0 c "ordinary"))
  == [some 1500, some 2000, some 2000, some 2500]
-- provenance: statute (table I.4(g) battery electric: "9 chỗ trở xuống 3", "10 đến dưới 16 ... 2", "16 đến dưới 24 ... 1", mixed 2)
#guard [car "passengerCar" 9 0 "battery", car "passengerCar" 10 0 "battery", car "passengerCar" 15 0 "battery",
        car "passengerCar" 16 0 "battery", car "mixedPassengerCargo" 0 0 "battery"].map (VnGlobal.CoverageSct.rate 2026)
  == [some 300, some 200, some 200, some 100, some 200]
-- provenance: statute (table I.4(g) other electric: "9 chỗ ... 15", "10 ... 16 ... 10", "16 ... 24 ... 5", mixed 10)
#guard [car "passengerCar" 9 0 "otherElectric", car "passengerCar" 10 0 "otherElectric", car "passengerCar" 15 0 "otherElectric",
        car "passengerCar" 16 0 "otherElectric", car "mixedPassengerCargo" 0 0 "otherElectric"].map (VnGlobal.CoverageSct.rate 2026)
  == [some 1500, some 1000, some 1000, some 500, some 1000]
-- provenance: statute (I.4(e) "Bằng 50% mức thuế suất": 3,001 cm3 ≤ 9 seats 90 % / 2 = 45 %; I.4(dd) "Bằng 70%": 2,501 cm3 60 % × 7/10 = 42 %; unconfirmed hybrid unpriced)
#guard VnGlobal.CoverageSct.rate 2026 (car "passengerCar" 9 3001 "biofuel") == some 4500
#guard VnGlobal.CoverageSct.rate 2026 (car "passengerCar" 9 2501 "qualifiedHybrid" true) == some 4200
#guard VnGlobal.CoverageSct.rate 2026 (car "passengerCar" 9 2501 "qualifiedHybrid" false) == none
-- provenance: statute (2025 text same table I.4: 1,999 cm3 → 40 %, 12 seats → 15 %)
#guard VnGlobal.CoverageSct.rate 2025 (car "passengerCar" 7 1999 "ordinary") == some 4000
#guard VnGlobal.CoverageSct.rate 2025 (car "passengerCar" 12 2999 "ordinary") == some 1500

/-! ## Other goods and services, both years. -/
-- provenance: statute (I.1 "xì gà ... chế phẩm khác ... 75"; I.4(h) "nhà ở lưu động ... 75"; I.5 "trên 125 cm3 ... 20"; I.6/I.7 "Tàu bay"/"Du thuyền ... 30"; I.10 "Bài lá 40"; I.11 "Vàng mã 70")
#guard [cls "tobaccoOther", cls "cigar", cls "motorhome", moto 125, moto 126, cls "aircraft", cls "yacht", cls "playingCards", cls "votivePaper"].map
    (VnGlobal.CoverageSct.rate 2026)
  == [some 7500, some 7500, some 7500, some 0, some 2000, some 3000, some 3000, some 4000, some 7000]
-- provenance: statute (table II: "vũ trường 40"; "mát-xa, ka-ra-ô-kê 30"; "ca-si-nô 35"; "đặt cược 30"; "gôn 20"; "xổ số 15")
#guard ["dance", "massage", "karaoke", "casino", "betting", "golf", "lottery"].map (fun c => VnGlobal.CoverageSct.rate 2025 (cls c))
  == [some 4000, some 3000, some 3000, some 3500, some 3000, some 2000, some 1500]
-- provenance: statute (2026 art2(1)(h)/I.9 "trên 24.000 BTU đến 90.000 BTU ... 10"; 2025 "từ 90.000 BTU trở xuống ... 10")
#guard [24000, 24001, 90000, 90001].map (fun b => VnGlobal.CoverageSct.rate 2026 (ac b)) == [some 0, some 1000, some 1000, some 0]
#guard [24000, 90000, 90001].map (fun b => VnGlobal.CoverageSct.rate 2025 (ac b)) == [some 1000, some 1000, some 0]

/-! ## Consumption SCT and EPT (retail-price proxy, kernel `.beforeTax`). -/
-- provenance: statute (08/VBHN-VPQH I.1 cigarettes 75 %; VAT 10 %: 10,000,000/1.1 = 9,090,909; /1.75 = 5,194,805; × 75 % = 3,896,103)
#guard ((VnGlobal.Consumption.sctRules.filter (fun e => e.good == .cigarettes)).map
    (fun e => e.adValorem { good := .cigarettes, amount := 10000000 } {})) == [3896103]
-- provenance: statute (I.2 b) below 20° 35 %: 9,090,909/1.35 × 35 % = 2,356,902; I.2 a) from 20° 65 %: 9,090,909/1.65 × 65 % = 3,581,266)
#guard ((VnGlobal.Consumption.sctRules.filter (fun e => e.good == .spirits && e.appliesTo 2025 { good := .spirits, amount := 10000000, abvBp := 1999 } {})).take 1).map
    (fun e => e.adValorem { good := .spirits, amount := 10000000, abvBp := 1999 } {}) == [2356902]
#guard ((VnGlobal.Consumption.sctRules.filter (fun e => e.good == .spirits && e.appliesTo 2025 { good := .spirits, amount := 10000000, abvBp := 2000 } {})).take 1).map
    (fun e => e.adValorem { good := .spirits, amount := 10000000, abvBp := 2000 } {}) == [3581266]
-- provenance: statute (I.3 beer 65 %: 9,090,909/1.65 × 65 % = 3,581,266)
#guard ((VnGlobal.Consumption.sctRules.filter (fun e => e.good == .beer)).map
    (fun e => e.adValorem { good := .beer, amount := 10000000 } {})) == [3581266]
-- provenance: statute (I.8 b) E5 8 %, EPT 2,000 × 95 % = 1,900/l, VAT 8 %: 2,100,000/1.08 = 1,944,444; − 190,000 = 1,754,444; /1.08 × 8 % = 129,958. I.8 c) E10 7 %, EPT 1,800/l: 1,944,444 − 180,000 = 1,764,444; /1.07 × 7 % = 115,430)
#guard ((VnGlobal.Consumption.sctRules.filter (fun e => e.good == .petrol && e.sub == "e5")).map
    (fun e => e.adValorem { good := .petrol, amount := 2100000, quantity := 100000 } {})) == [129958]
#guard ((VnGlobal.Consumption.sctRules.filter (fun e => e.good == .petrol && e.sub == "e10")).map
    (fun e => e.adValorem { good := .petrol, amount := 2100000, quantity := 100000 } {})) == [115430]
-- provenance: statute (2026 window 1.7-31.10, no EPT and VAT 0 in the base: E5 2,100,000/1.08 × 8 % = 155,555; E10 2,100,000/1.07 × 7 % = 137,383; first rule is the to-15.4 rule = 2025 values)
#guard ((VnGlobal.Y2026.sctRules26.filter (fun e => e.good == .petrol && e.sub == "e5")).map
    (fun e => e.adValorem { good := .petrol, amount := 2100000, quantity := 100000 } {})) == [129958, 155555]
#guard ((VnGlobal.Y2026.sctRules26.filter (fun e => e.good == .petrol && e.sub == "e10")).map
    (fun e => e.adValorem { good := .petrol, amount := 2100000, quantity := 100000 } {})) == [115430, 137383]
-- provenance: statute (NQ 60/2024 Điều 1 khoản 1 and NQ 109/2025: petrol 2,000 đ/l (E5 95 % = 1,900, E10 90 % = 1,800), diesel 1,000, dầu hỏa 600; 100 l)
#guard (VnGlobal.Consumption.eptRules.map (fun e => e.perUnit { good := e.good, amount := 2100000, quantity := 100000 }))
  == [190000, 180000, 200000, 100000, 60000]
#guard (VnGlobal.Y2026.eptRules26.map (fun e => e.perUnit { good := e.good, amount := 2100000, quantity := 100000 }))
  == [190000, 180000, 200000, 100000, 60000]

/-! ## CIT 2026 rate (art. 10 and NQ 43/2026 art. 2(2)). -/
-- provenance: statute (Luật 67/2025 art. 10: ≤ 3 tỷ 15 %, ≤ 50 tỷ 17 %, else 20 %; NQ 43/2026 art. 2(2) "không quá 10 tỷ đồng": × 70 %: 1050, 1190)
#guard [3000000000, 3000000001, 10000000000, 10000000001, 50000000000, 50000000001].map
    (fun t => VnGlobal.Y2026.rateOf26 { profit := 1, turnover := t }) == [1050, 1190, 1190, 1700, 1700, 2000]
#guard [3000000000, 3000000001, 50000000000, 50000000001].map
    (fun t => VnGlobal.Corporate.rateOf { profit := 1, turnover := t }) == [1500, 1700, 1700, 2000]

/-! ## Social contribution bases 2026. -/
-- provenance: statute (cap 20 × base pay: 2,340,000 × 20 = 46,800,000 Jan-Jun, 2,530,000 × 20 = 50,600,000 Jul-Dec; 1,200,000,000/yr = 100 m/mo above both: 6 × 46.8 m + 6 × 50.6 m = 584,400,000)
#guard VnGlobal.Y2026.siBase26 1200000000 == 584400000
-- provenance: statute (UI cap 20 × region I minimum 5,310,000 = 106,200,000/mo; 1,500,000,000/yr = 125 m/mo: 12 × 106.2 m = 1,274,400,000; 1,200,000,000 = 100 m/mo below cap)
#guard VnGlobal.Y2026.uiBase26 1500000000 == 1274400000
#guard VnGlobal.Y2026.uiBase26 1200000000 == 1200000000

end VnGlobal.PinsO5D
