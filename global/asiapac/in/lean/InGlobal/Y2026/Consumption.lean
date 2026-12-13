import InGlobal.Model
import TaxKernel.WellFormed

/-!
# India, event year 2026: GST (5111) and central excise on petrol and diesel (5121)

Research reviewer H2 (y2026/RESEARCH_ERRATA.md, 2026-11-22), builder 6.
* GST: Notification 19/2025-CT(Rate) moves tobacco (2402, 2403 other than biris) from Schedule VII (14 % CGST, 28 % in
  all) to Schedule III (20 % CGST, 40 % in all) from 1 February 2026 (A); 01/2026 and 02/2026-CT(Rate) leave the other
  model lines unchanged; services not re-read (entry B). Before 1 February 2026 the 2025 schedule of 22 September 2025.
  The model's `tobaccoOther` (2403) is taken at 40 % (biris not distinguished, as in 2025).
* Central excise: Notification 05/2026-Central Excise (G.S.R. 204(E), Gazette 27 March 2026) cuts SAED on petrol
  Rs 13 -> 3 and on HSD Rs 10 -> nil per litre (A); totals from the PPAC table posted 27 March 2026, still current on
  22 November 2026 (B): petrol 11.90 (branded 13.10), HSD 7.80 (branded 10.20) Rs per litre. 1 January to 26 March 2026:
  the totals in force from 8 April 2025.
-/

namespace InGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global
open InGlobal.Consumption

def gst3Class (gd : Good) : RateClass :=
  if gd == .cigarettes || gd == .tobaccoOther then .reduced2 else gst2.classOf gd

/-- gst2 (the schedule of 22 September 2025) with tobacco in the 40 % slot. -/
def gst3 : Vat :=
  { name := "GST (from 1 February 2026)", standard := 1800, reduced := 500, reduced2 := 4000, superReduced := 2800, threshold := 4000000,
    classOf := gst3Class }

-- provenance: property (well-formedness of the parameter record)
theorem gst3_valid : TaxKernel.Global.Vat.wf gst3 = true := by decide

def st3 : String := "CGST/SGST Acts 2017 s. 9; Notification 19/2025-CT(Rate): tobacco (2402, 2403 other than biris) from Schedule VII to Schedule III (20 % CGST + 20 % SGST) from 1 February 2026; other model lines as Notification 9/2025-CT(Rate) (unchanged by 01/2026 and 02/2026-CT(Rate))"

def inGst26 : DatedVat := { periods := [{ vat := gst2, statute := st2 }, { start := (some (TaxKernel.Global.CalDay.ymd 2026 2 1)), vat := gst3, statute := st3 }] }

def inExcisePeriods26 : List (List ExciseRule) :=
  [inFuel none (some (TaxKernel.Global.CalDay.ymd 2026 3 27)) 2310 2190 2020 1780 "1 January to 26 March 2026: as from 8 April 2025 (Notification 02/2025-Central Excise, G.S.R. 220(E)): petrol 21.90 (branded 23.10), HSD 17.80 (branded 20.20) Rs per litre",
   inFuel (some (TaxKernel.Global.CalDay.ymd 2026 3 27)) none 1310 1190 1020 780 "from 27 March 2026: SAED petrol Rs 3, HSD nil (Notification 05/2026-Central Excise, G.S.R. 204(E) of 27 March 2026); petrol 11.90 (branded 13.10), HSD 7.80 (branded 10.20) Rs per litre (PPAC table of 27.3.2026, current 22.11.2026)"]

def exciseCharges26 (g : CanonGlobal) : List Charge :=
  inExcisePeriods26.flatMap fun rs => exciseRuleCharges rs g (firstOnly := true)

def gstFamilies : List Family :=
  [gstSupplierFamily inGst26 "GST (two periods)"]

def exciseFamilies : List Family :=
  [{ name := "5121 central excise on petrol and diesel", covers := [.excise], run := fun _ g _ => exciseCharges26 g }]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food || s.good == .clothing || s.good == .nonAlcoholic) then ["GST rates by HSN within a good (packaged food, apparel, fruit drinks) taken at one rate per good"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .petrol || s.good == .diesel) then ["excise and compensation cess on tobacco, state excise on alcohol and state VAT on fuel (Maharashtra): not modelled in 2026 (grade C)"] else [])

-- GST: tobacco 28 % before 1 February 2026, 40 % from it (tax-inclusive amounts)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gst2.embedded { good := .cigarettes, amount := 12800 } == 2800
#guard gst3.embedded { good := .cigarettes, amount := 14000 } == 4000
#guard gst3.embedded { good := .tobaccoOther, amount := 14000 } == 4000
#guard gst3.embedded { good := .medicines, amount := 10500 } == 500
#guard gst3.embedded { good := .insurance, amount := 10000 } == 0
#guard gst3.embedded { good := .nonAlcoholic, amount := 14000 } == gst2.embedded { good := .nonAlcoholic, amount := 14000 }
#guard (inGst26.vatOn 2026 "2026-01-31").map (fun v => v.name) == some "GST (from 22 September 2025)"
#guard (inGst26.vatOn 2026 "2026-02-01").map (fun v => v.name) == some "GST (from 1 February 2026)"
-- Excise per 100 litres: before / from 27 March 2026, and the 2025 rule for the same quantity
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((inExcisePeriods26.getD 1 []).find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.dutyOn { good := .petrol, amount := 10000, quantity := 100000 } {}) == some 1190
#guard ((inExcisePeriods26.getD 1 []).find? (fun e => e.good == .petrol && e.sub == "branded")).map (fun e => e.dutyOn { good := .petrol, amount := 10000, quantity := 100000 } {}) == some 1310
#guard ((inExcisePeriods26.getD 1 []).find? (fun e => e.good == .diesel && e.sub == "")).map (fun e => e.dutyOn { good := .diesel, amount := 9000, quantity := 100000 } {}) == some 780
#guard ((inExcisePeriods26.getD 1 []).find? (fun e => e.good == .diesel && e.sub == "branded")).map (fun e => e.dutyOn { good := .diesel, amount := 9000, quantity := 100000 } {}) == some 1020
#guard ((inExcisePeriods26.getD 0 []).find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.dutyOn { good := .petrol, amount := 10000, quantity := 100000 } {}) == some 2190
#guard ((inExcisePeriods.getD 1 []).find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.dutyOn { good := .petrol, amount := 10000, quantity := 100000 } {}) == some 2190
#guard ((inExcisePeriods26.getD 1 []).find? (fun e => e.good == .petrol && e.sub == "")).map (fun e => e.validFrom) == some (some (TaxKernel.Global.CalDay.ymd 2026 3 27))

end InGlobal.Y2026.Consumption
