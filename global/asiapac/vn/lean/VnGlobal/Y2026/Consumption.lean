import VnGlobal.Model

/-! # Viet Nam 2026: VAT (5111), special consumption tax and environmental protection tax (5121). sixth session.
Research D2 (entries 3-4):
* VAT: rates and the 2-point cut to 8 % (Nghị quyết 204/2025/QH15, to 31.12.2026) as in the 2025 model's second period;
  petrol and diesel not subject to output VAT from 16.4.2026 (Nghị quyết 19/2026/QH16 art. 2, B; to 31.12.2026 by Nghị
  quyết 34/2026/NQ-CP and 43/2026/NQ-CP art. 2).
* SCT: Luật 66/2025/QH15 (from 1.1.2026, rates read from the OCR of the Công báo scan) keeps cigarettes 75 %, spirits
  65 % / 35 %, beer 65 %, petrol 10 %, E5 8 % (E10 7 % not legible). Petrol 0 % from 16.4 to 30.6.2026 (Nghị quyết
  19/2026/QH16 art. 3) and from 1.11.2026 (Nghị quyết 45/2026/NQ-CP art. 1); the Law 66 rates from 1.7 to 31.10.2026.
* EPT: petrol 2,000, diesel 1,000 VND a litre to 15.4.2026 (Nghị quyết 109/2025/UBTVQH15); 0 from 16.4 to 31.12.2026
  (Nghị quyết 19/2026/QH16 art. 1; 34, 43/2026/NQ-CP). With EPT 0 and no VAT, the petrol SCT base from 1.7.2026 deducts
  neither (Điều 6). -/

namespace VnGlobal.Y2026
open TaxKernel TaxKernel.Global

def vatFuel0 : Vat :=
  { VnGlobal.Consumption.vat with
    name := "Thuế giá trị gia tăng (xăng, dầu không chịu thuế GTGT đầu ra từ 16/4/2026)",
    classOf := fun gd => match gd with
      | .petrol | .diesel => .zero
      | gd2 => VnGlobal.Consumption.vat.classOf gd2 }

def vatStatute26 : String := "Luật Thuế GTGT 48/2024/QH15 Điều 9 khoản 2-3; Nghị quyết 204/2025/QH15 (8 % to 31.12.2026)"

def vnVat26 : DatedVat :=
  { periods := [{ vat := VnGlobal.Consumption.vat, statute := vatStatute26 },
                { start := "2026-04-16", vat := vatFuel0,
                  statute := vatStatute26 ++ "; Nghị quyết 19/2026/QH16 art. 2, Nghị quyết 43/2026/NQ-CP art. 2: petrol and diesel nooutputVAT 16.4-31.12.2026 withinputVATcredit retained; readofficialMOIT15April2026 quotingResolution19/2026/QH16art2, extendedby34/43" }] }

def sctSt26 : String := "Luật Thuế tiêu thụ đặc biệt 66/2025/QH15 (from 1.1.2026; OCR of the Công báo scan) "

/-- Petrol SCT rules, Law 66 rates, in force on `[vf, vt)`; `ept` and `v` as the base deducts them on those dates. -/
def petrol26 (vf vt note : String) (e5 e10 e0 : Int) (v : Vat) : List ExciseRule :=
  [({ VnGlobal.Consumption.sctRule .petrol "e5" "Thuế tiêu thụ đặc biệt (xăng E5)" "" 800 e5 with
      validFrom := vf, validTo := vt, statute := sctSt26 ++ "xăng E5 8 %" ++ note } : ExciseRule).withVat v,
   ({ VnGlobal.Consumption.sctRule .petrol "e10" "Thuế tiêu thụ đặc biệt (xăng E10)" "" 700 e10 with
      validFrom := vf, validTo := vt, statute := sctSt26 ++ "xăng E10 7 % (not legible in the OCR: the 2025 rate kept)" ++ note } : ExciseRule).withVat v,
   ({ VnGlobal.Consumption.sctRule .petrol "" "Thuế tiêu thụ đặc biệt (xăng)" "" 1000 e0 with
      validFrom := vf, validTo := vt, statute := sctSt26 ++ "xăng 10 %" ++ note } : ExciseRule).withVat v]

def sctRules26 : List ExciseRule :=
  petrol26 "" "2026-04-16" " (to 15.4.2026)" 1900 1800 2000 VnGlobal.Consumption.vat
  ++ petrol26 "2026-07-01" "2026-11-01" " (1.7-31.10.2026; 0 % 16.4-30.6.2026, Nghị quyết 19/2026/QH16 art. 3, and from 1.11.2026, Nghị quyết 45/2026/NQ-CP art. 1)" 0 0 0 vatFuel0
  ++ (VnGlobal.Consumption.sctRules.filter (·.good != .petrol)).map fun e =>
       { e with statute := e.statute ++ "; 2026: " ++ sctSt26 ++ "keeps the rate" }

def sctCharges26 (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    ((sctRules26.filter (·.appliesTo g.year s x)).take 1).map (VnGlobal.Consumption.sctCharge · g.year s x)

def eptSt26 : String := "Luật Thuế bảo vệ môi trường 57/2010/QH12; Nghị quyết 109/2025/UBTVQH15 Điều 1 (2026 amounts = 2025) to 15.4.2026; 0 from 16.4.2026 (Nghị quyết 19/2026/QH16 art. 1; 34, 43/2026/NQ-CP): "

def eptRules26 : List ExciseRule :=
  VnGlobal.Consumption.eptRules.map fun e =>
    { e with validTo := "2026-04-16", statute := e.statute.replace VnGlobal.Consumption.eptStatute eptSt26 }

def vatFamily26 : Family := vnVat26.family "Thuế giá trị gia tăng (two periods)"
def exciseFamily26 : Family :=
  { name := "5121 Thuế tiêu thụ đặc biệt; thuế bảo vệ môi trường", covers := [.excise],
    run := fun _ g _ => sctCharges26 g ++ exciseRuleCharges eptRules26 g (firstOnly := true) }

def p100 : Spend := { good := .petrol, amount := 2100000, quantity := 100000 }
-- petrol SCT on 2.1 m incl. taxes: to 15.4.2026 as 2025 (EPT 2,000 and VAT 8 % deducted from the base) = 158,585;
-- 1.7-31.10.2026 with neither deducted: 2,100,000 / 1.10 x 10 % = 190,909
#guard ((sctRules26.filter (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.adValorem p100 {})) == [158585, 190909]
#guard ((VnGlobal.Consumption.sctRules.find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.adValorem p100 {})) == some 158585
-- the windows: no petrol SCT 16.4-30.6 and from 1.11; Law 66 rates 1.7-31.10
#guard (sctRules26.filter (·.appliesTo 2026 p100 { date := "2026-05-01" })).length == 0
#guard (sctRules26.filter (·.appliesTo 2026 p100 { date := "2026-03-01" })).length == 1
#guard (sctRules26.filter (·.appliesTo 2026 p100 { date := "2026-08-01" })).length == 1
#guard (sctRules26.filter (·.appliesTo 2026 p100 { date := "2026-11-01" })).length == 0
-- VAT on petrol: 8 % to 15.4.2026 (as 2025's second period), none from 16.4.2026; food 8 % throughout
#guard (vnVat26.vatOn 2026 "2026-04-15").map (fun v => v.rateOf .petrol) == some 800
#guard (vnVat26.vatOn 2026 "2026-05-01").map (fun v => v.rateOf .petrol) == some 0
#guard (vnVat26.vatOn 2026 "2026-05-01").map (fun v => v.rateOf .food) == some 800
#guard (VnGlobal.Consumption.vnVat.vatOn 2025 "2025-12-01").map (fun v => v.rateOf .petrol) == some 800
-- EPT: 2025 amounts to 15.4.2026, none after
#guard eptRules26.all (·.validTo == "2026-04-16") && eptRules26.length == VnGlobal.Consumption.eptRules.length
#guard (eptRules26.filter (fun e => e.good == .diesel)).map (fun e => e.dutyOn { good := .diesel, amount := 1000000, quantity := 50000 } {}) == [50000]

end VnGlobal.Y2026
