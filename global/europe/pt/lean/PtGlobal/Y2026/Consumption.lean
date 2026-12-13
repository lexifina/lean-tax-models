import PtGlobal.Model
import TaxKernel.Global2
import PtGlobal.FamilyIds

/-!
# PT 2026: excise duties (5121) in the VAT family (builder B8; reviewer R7 row pt 2, errata 'pt 2')

* CIEC (DL 73/2010) in portugal-law: art. 76.2 spirits 1602,51 EUR/hl of pure alcohol and art. 103.4 cigarettes
  151,88 EUR per 1 000 + 1 % are identical in the 2025 version (Lei 45-A/2024) and the text in force from 1.1.2026 (A).
* The cigarette minimum follows the 2026 weighted average price (art. 103.5-8): 154,52 EUR per 1 000 (2025: 154,46;
  TEDB PT 4143, 1.1.2026 and 1.7.2026, WAP 263,5).
* ISP + CO2 adicionamento are set by portaria (art. 92): TEDB PT 4142 gives unleaded petrol 656,63 EUR per 1 000 l on
  1.1.2026 and 625,42 on 1.7.2026; gas oil propellant 534,94 then 510,08. The portarias
  for valid dated inputs are now read in PtGlobal.FuelDates. Undated annual lines retain
  the inherited two snapshot windows,1.1-30.6 and1.7-31.12, as an explicit approximation;
  these windows do not describe actual statutory change dates.
* Heating gasoil: Portaria 84/2013 art. 1 "é igual a € 330 por 1000 l", continued in
  AT Taxas 2026 p.23; CIEC 92-A(1) uses one gasoil CO2 factor including heating gasoil.
  Annual 2026 CO2 amount: official EC TEDB 4142, 1.1.2026 and 1.7.2026, gasoil
  propellant and marked-gasoil entries "CO2=173.34". Total 503,34 EUR/1000l.
  The January TEDB non-business heating entry has inconsistent old components; its
  road-fuel base is not used for the special Portaria84/2013 heating class.
  Original URLs, hashes, conflicting source fields and conditions: owners/PT/HEATING_REVIEW.md.
* Still wine 0 (TEDB). VAT (CIVA art. 18.º) unchanged, with the 2026 evidence the filter carried before.
-/

namespace PtGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def vatEv26 : String :=
  "; 2026: CIVA art. 18.º n.º 1 at HEAD: 6 / 13 / 23 %, latest wording notes 2010-2025 (DL 33/2025 of 24.3.2025, before the 2025 reference date); lists I/II not re-read."

def isp (d : String) (v : String) : String :=
  "CIEC art. 92 (ISP unit rates by portaria) + adicionamento CO2: TEDB PT energy products (" ++ d ++ "): " ++ v ++
  " (portaria dates inside 2026 not read: window from the TEDB snapshot; reviewer R7, B)"

def rules26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 3797, perUnitDen := 25000, adValoremBp := 100,
     minNum := 15452, minDen := 100000,
     statute := "CIEC art. 103.4 (151,88 EUR per 1 000 cigarettes + 1 %, text in force from 1.1.2026 identical, A) and art. 103.5-8 minimum 154,52 EUR per 1 000 (TEDB PT 4143, 1.1.2026 and 1.7.2026, WAP 263,5; reviewer R7, B)" },
   { good := .wine, name := "Excise duty on still wine", statute := "TEDB PT still wine (1.1.2026, 1.7.2026): 0 EUR per hl of product (reviewer R7, B)" },
   { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 160251, perUnitDen := 10000, onPureAlcohol := true,
     statute := "CIEC art. 76.2: 1602,51 EUR per hl of pure alcohol (text in force from 1.1.2026 identical to Lei 45-A/2024; reviewer R7, A)" },
   { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 65663, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1),
     statute := isp "1.1.2026" "unleaded petrol 656,63 EUR per 1 000 l (ISP 497,52 + CO2 159,11)" },
   { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 62542, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1),
     statute := isp "1.7.2026" "unleaded petrol 625,42 EUR per 1 000 l (ISP 466,31 + CO2 159,11)" },
   { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 53494, perUnitDen := 100000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1),
     statute := isp "1.1.2026" "gas oil used as propellant 534,94 EUR per 1 000 l (ISP 361,60 + CO2 173,34)" },
   { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 51008, perUnitDen := 100000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1),
     statute := isp "1.7.2026" "gas oil used as propellant 510,08 EUR per 1 000 l (ISP 336,74 + CO2 173,34)" },
   { good := .heatingOil, name := "Excise duty on gas oil used as heating fuel (non-business use)", perUnitNum := 50334, perUnitDen := 100000,
     statute := "Mainland ordinary heating gasoil NC27101945: Portaria84/2013 art1 ISP330 EUR/1000l + CIEC92-A(1)-(3) annual common-gasoil CO2 173.34 (EC TEDB4142 gasoil components,1.1/1.7.2026), total503.34; CIEC91(1) litres at15C; national annual publication not located" }]

/-- The 2025 VAT family (VAT charges with the 2026 CIVA evidence) with the 2026 excise rules. -/
def families : List Family :=
  (PtGlobal.model0.families.filter ((·.id == some PtGlobal.FamilyIds.fam5111ImpostoSobreOValorAcrescentado))).map fun f =>
    { f with run := fun a g p =>
        (((f.run a g p).filter fun ch => ch.oecd != .excise).map fun ch => { ch with statute := ch.statute ++ vatEv26 })
        ++ (if PtGlobal.FuelDates.active g then
              exciseRuleCharges (rules26.filter fun r => r.good != .petrol && r.good != .diesel) g
              ++ PtGlobal.FuelDates.charges g
            else exciseRuleCharges rules26 g) }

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
#guard d14Probe.length == 60 && (PtGlobal.model0.families.filter ((·.id == some PtGlobal.FamilyIds.fam5111ImpostoSobreOValorAcrescentado))).all (fun f => d14Probe.all fun g => (f.run [] g []).all fun ch => (ch.oecd == .excise) == (["Excise"].any fun t => ch.tax.startsWith t)) && (PtGlobal.model0.families.filter ((·.id == some PtGlobal.FamilyIds.fam5111ImpostoSobreOValorAcrescentado))).any (fun f => d14Probe.any fun g => (f.run [] g []).any (·.oecd == .excise))

/-- The 2025 consumption notes without the pass note on excises, and the ISP window approximation. -/
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((PtGlobal.Consumption.unsupported args g).filter fun t => !t.startsWith "excise (")
  ++ (if !PtGlobal.FuelDates.active g && g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
       ["5121 PT ISP 2026: road basket has missing or out-of-event-year dates; inherited snapshot/day-share approximation applies, not the complete dated statutory schedules"] else [])

def h (y : Nat) (sp : List Spend) : CanonGlobal := { id := "h", year := y, household := { id := "h" }, consumption := sp }
-- 1 000 l of petrol dated in each window; an undated annual 1 000 l pays 181/365 and 184/365
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges rules26 { h 2026 [{ good := .petrol, amount := 1700, quantity := 1000000 }] with raw := (Lean.Json.parse "{\"date\": \"2026-03-15\"}").toOption.getD Lean.Json.null }).map (·.due) == [656]
#guard (exciseRuleCharges rules26 { h 2026 [{ good := .petrol, amount := 1700, quantity := 1000000 }] with raw := (Lean.Json.parse "{\"date\": \"2026-08-15\"}").toOption.getD Lean.Json.null }).map (·.due) == [625]
#guard (exciseRuleCharges rules26 (h 2026 [{ good := .petrol, amount := 1700, quantity := 1000000 }])).map (·.due) == [325, 315]
#guard (exciseRuleCharges rules26 (h 2026 [{ good := .diesel, amount := 1600, quantity := 1000000 }])).map (·.due) == [265, 257]
#guard (exciseRuleCharges rules26 (h 2026 [{ good := .heatingOil, amount := 1000, quantity := 1000000 }])).map (·.due) == [503]
-- the 2025 family: 634 and 504 a year
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard PtGlobal.Consumption.excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 634
#guard PtGlobal.Consumption.excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 504
-- cigarettes: 1 000 at 5 000: 151,88 + 50 = 201,88 above the minimum; 100 000 at 20 000: 15 188 + 200 < minimum 15 452 (2025: 15 446)
#guard (exciseRuleCharges rules26 (h 2026 [{ good := .cigarettes, amount := 5000, quantity := 1000000 }])).map (·.due) == [201]
#guard (exciseRuleCharges rules26 (h 2026 [{ good := .cigarettes, amount := 20000, quantity := 100000000 }])).map (·.due) == [15452]
#guard PtGlobal.Consumption.excise.duty { good := .cigarettes, amount := 20000, quantity := 100000000 } == 15446
-- spirits unchanged
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges rules26 (h 2026 [{ good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 }])).map (·.due) == [641]

end PtGlobal.Y2026.Consumption
