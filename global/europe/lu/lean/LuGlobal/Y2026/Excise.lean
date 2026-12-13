import LuGlobal.Model

/-!
# LU 2026: excise duties on cigarettes, unleaded petrol and gas oil (propellant) (5121), builder Y1

Research lu.json entry 3 (reviewer RW1, A): the douanes (DAE) rate tables of 1.1.2026 and 1.7.2026
(douanes.public.lu taux-accises-lu-01012026.pdf, taux-accises-lu-01072026.pdf). Cigarettes: specific duty 23.3914 EUR per
1 000 sticks (2025: 22.1414), minimum 152.80 EUR per 1 000 (2025: 144.50); the ad valorem part, 48.14 % of the retail price,
is kept as in 2025 (the research row names no change; not re-read for 2026). Unleaded petrol (<= 10 mg/kg S): 569.1146 EUR
per 1 000 l from 1.1.2026, 526.3796 from 1.7.2026 to 31.12.2026. Gas oil (propellant, <= 10 mg/kg S): 464.60 from 1.1.2026,
421.865 from 1.7.2026 to 31.12.2026. Fine-cut tobacco (26.40 EUR per kg) is not in the 2025 model and not built. Wine,
spirits, beer and heating oil: no 2026 value was read: dropped as grade C, as before.
-/

namespace LuGlobal.Y2026.Excise
open TaxKernel TaxKernel.Global

def names26 : List String := ["Excise duty on cigarettes", "Excise duty on unleaded petrol", "Excise duty on gas oil used as propellant"]

def stCig : String := "DAE rate table 1.1.2026 (RGD 23.12.2013): cigarettes 23.3914 EUR per 1 000 sticks + 48.14 % of the retail price (kept as 2025), at least 152.80 EUR per 1 000 (research lu 3, A)"
def stPet1 : String := "DAE rate table 1.1.2026: unleaded petrol (<= 10 mg/kg S) 569.1146 EUR per 1 000 l, to 30.6.2026 (research lu 3, A)"
def stPet2 : String := "DAE rate table 1.7.2026: unleaded petrol (<= 10 mg/kg S) 526.3796 EUR per 1 000 l, 1.7.-31.12.2026 (research lu 3, A)"
def stDie1 : String := "DAE rate table 1.1.2026: gas oil, propellant (<= 10 mg/kg S) 464.60 EUR per 1 000 l, to 30.6.2026 (research lu 3, A)"
def stDie2 : String := "DAE rate table 1.7.2026: gas oil, propellant (<= 10 mg/kg S) 421.865 EUR per 1 000 l, 1.7.-31.12.2026 (research lu 3, A)"

def rate (g : Good) : List ExciseRate := LuGlobal.Consumption.excise.rates.filter (·.good == g)

def rules26 : List ExciseRule :=
  (rate .cigarettes).map (fun r => { ExciseRule.ofRate r with perUnitNum := 116957, perUnitDen := 5000000, minNum := 191, minDen := 1250, statute := stCig })
  ++ (rate .petrol).flatMap (fun r => [{ ExciseRule.ofRate r with perUnitNum := 2845573, perUnitDen := 5000000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1), statute := stPet1 },
                                         { ExciseRule.ofRate r with perUnitNum := 1315949, perUnitDen := 2500000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1), statute := stPet2 }])
  ++ (rate .diesel).flatMap (fun r => [{ ExciseRule.ofRate r with perUnitNum := 2323, perUnitDen := 5000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1), statute := stDie1 },
                                         { ExciseRule.ofRate r with perUnitNum := 84373, perUnitDen := 200000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1), statute := stDie2 }])

def vatName : String := "5111 Taxe sur la valeur ajoutée"
def vatNote : String := "; 2026: TVA 17 / 14 / 8 / 3 % and categories unchanged (TEDB VAT LU 2026, B); excise 2026: cigarettes, unleaded petrol and gas oil (propellant) from the DAE rate tables of 1.1.2026 and 1.7.2026 (A); wine, spirits, beer and heating oil not modelled: C"

/-- the 2025 family without its excise charges, plus the 2026 excise charges on cigarettes, petrol and gas oil -/
def families : List Family :=
  (LuGlobal.model0.families.filter (·.name == vatName)).map fun f =>
    { f with run := fun a g p =>
        ((f.run a g p).filter fun ch => ch.oecd != .excise).map (fun ch => { ch with statute := ch.statute ++ vatNote })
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
#guard d14Probe.length == 60 && (LuGlobal.model0.families.filter (·.name == vatName)).all (fun f => d14Probe.all fun g => (f.run [] g []).all fun ch => (ch.oecd == .excise) == (["Excise duty on"].any fun t => ch.tax.startsWith t)) && (LuGlobal.model0.families.filter (·.name == vatName)).any (fun f => d14Probe.any fun g => (f.run [] g []).any (·.oecd == .excise))

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok x => x | .error _ => default
  | .error _ => default
def exDues (g : CanonGlobal) : List Int :=
  ((families.flatMap fun f => f.run [] g []).filter fun ch => ch.tax.startsWith "Excise duty on").map (·.due)

-- cigarettes
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-03-15\",\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":5000,\"quantity\":1000000}]}") == [2430]
-- petrol Feb
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-02-01\",\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1700,\"quantity\":1000000}]}") == [569]
-- petrol 30.6
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-06-30\",\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1700,\"quantity\":1000000}]}") == [569]
-- petrol 1.7
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1700,\"quantity\":1000000}]}") == [526]
-- petrol Aug
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-08-01\",\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1700,\"quantity\":1000000}]}") == [526]
-- diesel Feb
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-02-01\",\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1600,\"quantity\":1000000}]}") == [464]
-- diesel Aug
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-08-01\",\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1600,\"quantity\":1000000}]}") == [421]
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-03-15\",\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":800,\"quantity\":100000,\"abvBp\":1200}]}") == []
#guard exDues (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard families.length == 1

end LuGlobal.Y2026.Excise
