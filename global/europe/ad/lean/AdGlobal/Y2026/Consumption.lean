import AdGlobal.Model
import TaxKernel.Global2
import AdGlobal.FamilyIds

/-!
# AD 2026: impostos especials (5121) in the IGI family (builder B8; reviewer R7 row ad 2)

Country template input: owners/AD/ad_Y26_Consumption.lean; rendered by owners/AD/prepare_excise26.py.
Beer/wine source correction: owners/AD/EXCISE_REVIEW.md. Other2026 rules retained.

* andorra-law laws.csv (every Llei of 2025-26, to Llei 22/2026, BOPA 28.10.2026): no Llei amends Llei 27/2008, so the
  alcohol (art. 20) and hydrocarbon (art. 28, annex 1, as written by Llei 19/2021) rates of the 2025 model hold for 2026.
* Llei 15/2026 (14.7.2026), arts. 1-4 and final provision, for sales from 15.7.2026: importers and distributors get a
  partial refund of the hydrocarbons excise per litre sold if they cut the retail price by a larger amount (art. 5):
  unleaded petrol 0,10 EUR/l to 31.7, 0,08 in August, 0,03 in September; gas oil 0,08, 0,03 and, as amended by Llei
  20/2026 (17.9.2026) art. 1, 0,10 in September. Modelled as a lower excise per litre in those windows (the refund
  reaches the buyer through the price cut the law makes its condition); heating gas oil is not in the table.
* VAT (IGI) charges as the 2026 filter gave them, with the same 2026 evidence.
-/

namespace AdGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def igiEv26 : String :=
  "; 2026: IGI rates 4,5 % / 1 % (Llei 11/2012 art. 57, 58) unchanged for 2026: research ad.json, BOPA enactment list 2025-26 read, no act touches the rates (A)"

def ev27 : String := "; 2026: no 2025-26 Llei amends Llei 27/2008 (andorra-law laws.csv to Llei 22/2026; reviewer R7, A)"

def refund (v : String) : String :=
  " less the Llei 15/2026 (arts. 1-4) partial refund of " ++ v ++ " EUR per litre sold, passed on through the retail price cut of art. 5 (reviewer R7, A)"

/-- Hydrocarbon rules: the annex rate outside the refund windows, the annex rate less the refund inside them. -/
def fuelRules (gd : Good) (nm st : String) (base : Int) (wins : List (Option TaxKernel.Global.CalDay × Option TaxKernel.Global.CalDay × Int × String)) : List ExciseRule :=
  ({ good := gd, name := nm, perUnitNum := base, perUnitDen := 1000000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 15), statute := st ++ ev27 } ::
   wins.map fun (f, t, r, v) =>
     { good := gd, name := nm, perUnitNum := base - r, perUnitDen := 1000000, validFrom := f, validTo := t,
       statute := st ++ refund v ++ ev27 }) ++
  [{ good := gd, name := nm, perUnitNum := base, perUnitDen := 1000000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 1), statute := st ++ ev27 }]

def rules26 : List ExciseRule :=
  ((AdGlobal.Consumption.excise.rates.filter fun r => r.good == .spirits || r.good == .beer || r.good == .wine || r.good == .heatingOil).map
      fun r =>
        -- Llei11/2010 arts4-5: HS2203 "0,0136 € per litre", HS2204 "0,0312 € per litre".
        -- Product-volume base, unchanged in2025/2026; owner official-source audit: EXCISE_REVIEW.md.
        let r := if r.good == .beer || r.good == .wine then
          (AdGlobal.Consumption.excise25.rates.find? (fun q => q.good == r.good)).getD r else r
        { ExciseRule.ofRate r with statute := r.statute ++ ev27 })
  ++ fuelRules .petrol "Impost sobre els carburants (gasolina 95-98)"
       "Llei 27/2008 art. 28 (redacció Llei 19/2021 art. 6): 0,407584 + element CO2 0,0648 euros per litre" 472384
       [(some (TaxKernel.Global.CalDay.ymd 2026 7 15), (some (TaxKernel.Global.CalDay.ymd 2026 8 1)), 100000, "0,10"), (some (TaxKernel.Global.CalDay.ymd 2026 8 1), (some (TaxKernel.Global.CalDay.ymd 2026 9 1)), 80000, "0,08"), (some (TaxKernel.Global.CalDay.ymd 2026 9 1), (some (TaxKernel.Global.CalDay.ymd 2026 10 1)), 30000, "0,03")]
  ++ fuelRules .diesel "Impost sobre els carburants (gasoil)"
       "Llei 27/2008 art. 28 (redacció Llei 19/2021): 0,247035 + element CO2 0,0765 euros per litre" 323535
       [(some (TaxKernel.Global.CalDay.ymd 2026 7 15), (some (TaxKernel.Global.CalDay.ymd 2026 8 1)), 80000, "0,08"), (some (TaxKernel.Global.CalDay.ymd 2026 8 1), (some (TaxKernel.Global.CalDay.ymd 2026 9 1)), 30000, "0,03"), (some (TaxKernel.Global.CalDay.ymd 2026 9 1), (some (TaxKernel.Global.CalDay.ymd 2026 10 1)), 100000, "0,10 (Llei 20/2026 art. 1)")]

def families : List Family :=
  (AdGlobal.model.families.filter ((·.id == some AdGlobal.FamilyIds.fam5111ImpostGeneralIndirectePass9))).map fun f =>
    { f with run := fun a g p =>
        (((f.run a g p).filter fun ch => ch.oecd != .excise).map fun ch => { ch with statute := ch.statute ++ igiEv26 })
        ++ exciseRuleCharges rules26 g }

/-- L057 (reviewer D14 2026-12-12): consumption inputs for the typed-drop guard below: every good, a household and a company
selling it, 2025 and 2026 (60 lines, all parsed). -/
private def d14Probe : List TaxKernel.Global.CanonGlobal :=
  (["food", "nonAlcoholic", "beer", "wine", "spirits", "cigarettes", "tobaccoOther", "clothing", "electricity", "gas", "petrol", "diesel", "heatingOil", "restaurants", "other"].flatMap fun good =>
    [2025, 2026].flatMap fun y => ["household", "company"].map fun e =>
      s!"\{\"schema\":\"global/2.0\",\"entity\":\"{e}\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40,\"wages\":60000}],\"children\":[]},\"company\":\{\"turnover\":1300000,\"profit\":200000,\"sales\":[\{\"good\":\"{good}\",\"net\":100000}]},\"consumption\":[\{\"good\":\"{good}\",\"amount\":200000,\"quantity\":100000,\"abvBp\":{if good == "beer" then 500 else if good == "spirits" then 4000 else if good == "wine" then 1200 else 0}}]}").filterMap fun l =>
    match (Lean.Json.parse l).bind TaxKernel.Global.parseGlobal with
    | .ok g => some g
    | .error _ => none

-- provenance: property (L057 reviewer D14: on d14Probe the typed excise test (kernel ExciseRule.toCharge_oecd, filter_excise_eq_prefix) and the tax-prefix test it replaced agree on every charge of the family; the probe makes excise charges)
#guard d14Probe.length == 60 && (AdGlobal.model.families.filter ((·.id == some AdGlobal.FamilyIds.fam5111ImpostGeneralIndirectePass9))).all (fun f => d14Probe.all fun g => (f.run [] g []).all fun ch => (ch.oecd == .excise) == (["Impost sobre"].any fun t => ch.tax.startsWith t)) && (AdGlobal.model.families.filter ((·.id == some AdGlobal.FamilyIds.fam5111ImpostGeneralIndirectePass9))).any (fun f => d14Probe.any fun g => (f.run [] g []).any (·.oecd == .excise))

def unsupported (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther) then ["5121 AD tobacco not modelled (Llei 11/2024 consumption tax by regime of origin)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 AD hydrocarbons 15.7-30.9.2026: the Llei 15/2026 refund (Llei 20/2026 for gas oil in September) is paid to importers and distributors that cut the retail price by more (art. 5); modelled as a lower excise per litre in those windows"] else [])

def hd (sp : List Spend) (d : String) : CanonGlobal :=
  { id := "h", year := 2026, household := { id := "h" }, consumption := sp,
    raw := if d == "" then Lean.Json.null else (Lean.Json.mkObj [("date", Lean.Json.str d)]) }
def p1000 : Spend := { good := .petrol, amount := 1700, quantity := 1000000 }
def d1000 : Spend := { good := .diesel, amount := 1600, quantity := 1000000 }
-- 1 000 l of petrol: 472 outside the windows, 372 / 392 / 442 in July (from 15.7) / August / September 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ["2026-03-01", "2026-07-20", "2026-08-10", "2026-09-10", "2026-10-01"].map (fun d => (exciseRuleCharges rules26 (hd [p1000] d)).map (·.due)) == [[472], [372], [392], [442], [472]]
-- gas oil: 323, then 243 / 293 / 223
#guard ["2026-07-14", "2026-07-15", "2026-08-31", "2026-09-30", "2026-12-31"].map (fun d => (exciseRuleCharges rules26 (hd [d1000] d)).map (·.due)) == [[323], [243], [293], [223], [323]]
-- the 2025 family: 472 and 323 all year
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard AdGlobal.Consumption.excise.duty p1000 == 472
#guard AdGlobal.Consumption.excise.duty d1000 == 323
-- alcohol and heating gas oil as in 2025
#guard (exciseRuleCharges rules26 (hd [{ good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 }, { good := .heatingOil, amount := 1000, quantity := 1000000 }] "")).map (·.due) == [10, 103]
-- an undated year of petrol: 5 windows, 195 + 17 + 31 + 30 + 92 = 365 days' shares
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((exciseRuleCharges rules26 (hd [p1000] "")).map (·.due)).length == 5

end AdGlobal.Y2026.Consumption
