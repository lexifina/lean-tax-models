import TaxKernel.Global2

/-!
# HN 3: Impuesto selectivo al consumo / producción y consumo (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026.
2025: specific excise per litre of product: soda 1.03, wine 9.22, whisky/brandy/gin/vodka/tequila 49.80, rum 40/38/36 degrees 30.32/28.81/27.29, aguardiente 45/40/38/30 degrees 21.67/17.83/14.91/10.70 HNL; cigarettes HNL 624.31 a thousand (PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026); beer not settled (errata R21)
2026: indexed amounts for 2026: soda 1.0860, beer 7.7152, wine 9.6811, spirits 52.2817, rum 31.8301/30.2441/28.6535, aguardiente 22.7492/18.7181/15.6510/11.2329 HNL; cigarettes (incl. e-cigarettes) HNL 655.40 a thousand (PwC 10.8.2026)
Parameters:
* excise per litre: rum 40 degrees (HNL): 30.32 (2025) -> 31.8301 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: rum 38 degrees (HNL): 28.81 (2025) -> 30.2441 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: rum 36 degrees (HNL): 27.29 (2025) -> 28.6535 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: aguardiente 45 degrees (HNL): 21.67 (2025) -> 22.7492 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: aguardiente 40 degrees (HNL): 17.83 (2025) -> 18.7181 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: aguardiente 38 degrees (HNL): 14.91 (2025) -> 15.651 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: aguardiente 30 degrees (HNL): 10.7 (2025) -> 11.2329 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: spirits (whisky, brandy, gin, vodka, tequila, liquors, creams) (HNL): 49.8 (2025) -> 52.2817 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: wine (HNL): 9.22 (2025) -> 9.6811 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: beer (HNL): None (2025) -> 7.7152 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise per litre: soda (HNL): 1.03 (2025) -> 1.086 (2026, from 2026-01-01); Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year)
* excise on cigarettes per thousand units (HNL): 624.31 (2025) -> 655.4 (2026, from 2026-01-01); Ley del Impuesto Selectivo al Consumo

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace HnGlobal.F2Excise3
open TaxKernel TaxKernel.Global

def name : String := "5121 Impuesto selectivo al consumo / producción y consumo (F2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .spirits, name := "Selectivo: ron 40°", sub := "rum", perUnitNum := 758, perUnitDen := 25, minAbvBp := 3999, maxAbvBp := 4000, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 30.32 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: ron 38°", sub := "rum", perUnitNum := 2881, perUnitDen := 100, minAbvBp := 3799, maxAbvBp := 3800, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 28.81 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: ron 36°", sub := "rum", perUnitNum := 2729, perUnitDen := 100, minAbvBp := 3599, maxAbvBp := 3600, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 27.29 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: aguardiente 45°", sub := "aguardiente", perUnitNum := 2167, perUnitDen := 100, minAbvBp := 4499, maxAbvBp := 4500, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 21.67 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: aguardiente 40°", sub := "aguardiente", perUnitNum := 1783, perUnitDen := 100, minAbvBp := 3999, maxAbvBp := 4000, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 17.83 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: aguardiente 38°", sub := "aguardiente", perUnitNum := 1491, perUnitDen := 100, minAbvBp := 3799, maxAbvBp := 3800, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 14.91 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: aguardiente 30°", sub := "aguardiente", perUnitNum := 107, perUnitDen := 10, minAbvBp := 2999, maxAbvBp := 3000, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 10.7 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: whisky, brandy, ginebra, vodka, tequila, licores", perUnitNum := 249, perUnitDen := 5, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 49.8 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .wine, name := "Selectivo: vino", perUnitNum := 461, perUnitDen := 50, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 9.22 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .nonAlcoholic, name := "Selectivo: bebidas gaseosas", sub := "sweetenedDrinks", perUnitNum := 103, perUnitDen := 100, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 1.03 a litre in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .cigarettes, name := "Selectivo: cigarrillos", perUnitNum := 62431, perUnitDen := 100000, statute := "Ley del Impuesto Selectivo al Consumo (HNL 624.31 a thousand in 2025; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" }]

def rules26 : List ExciseRule :=
  [{ good := .spirits, name := "Selectivo: ron 40°", sub := "rum", perUnitNum := 318301, perUnitDen := 10000, minAbvBp := 3999, maxAbvBp := 4000, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 31.8301 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: ron 38°", sub := "rum", perUnitNum := 302441, perUnitDen := 10000, minAbvBp := 3799, maxAbvBp := 3800, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 30.2441 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: ron 36°", sub := "rum", perUnitNum := 57307, perUnitDen := 2000, minAbvBp := 3599, maxAbvBp := 3600, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 28.6535 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: aguardiente 45°", sub := "aguardiente", perUnitNum := 56873, perUnitDen := 2500, minAbvBp := 4499, maxAbvBp := 4500, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 22.7492 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: aguardiente 40°", sub := "aguardiente", perUnitNum := 187181, perUnitDen := 10000, minAbvBp := 3999, maxAbvBp := 4000, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 18.7181 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: aguardiente 38°", sub := "aguardiente", perUnitNum := 15651, perUnitDen := 1000, minAbvBp := 3799, maxAbvBp := 3800, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 15.651 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: aguardiente 30°", sub := "aguardiente", perUnitNum := 112329, perUnitDen := 10000, minAbvBp := 2999, maxAbvBp := 3000, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 11.2329 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .spirits, name := "Selectivo: whisky, brandy, ginebra, vodka, tequila, licores", perUnitNum := 522817, perUnitDen := 10000, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 52.2817 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .wine, name := "Selectivo: vino", perUnitNum := 96811, perUnitDen := 10000, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 9.6811 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .beer, name := "Selectivo: cerveza", perUnitNum := 4822, perUnitDen := 625, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 7.7152 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026; the 2025 rate is not settled: RESEARCH_ERRATA R21 hn 3)" },
   { good := .nonAlcoholic, name := "Selectivo: bebidas gaseosas", sub := "sweetenedDrinks", perUnitNum := 543, perUnitDen := 500, statute := "Ley de Impuesto sobre Producción y Consumo (specific rates, indexed each year) (HNL 1.086 a litre in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" },
   { good := .cigarettes, name := "Selectivo: cigarrillos", perUnitNum := 3277, perUnitDen := 5000, statute := "Ley del Impuesto Selectivo al Consumo (HNL 655.4 a thousand in 2026; PwC WWTS Honduras corporate other taxes, reviewed 17.9.2025 (copy of 12.11.2025) and 10.8.2026)" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

/-- Sub-categories with rules of their own: a rule without a sub does not take their lines. -/
def excl : List (Good × String) := [(.spirits, "rum"), (.spirits, "aguardiente")]

def sel (rules : List ExciseRule) (g : CanonGlobal) (s : Spend) (x : SpendX) : List ExciseRule :=
  (rules.filter fun e => e.appliesTo g.year s x && !empty s && (e.sub != "" || !(excl.contains (s.good, x.sub)))).take 1

/-- A line of such a sub-category that no rule takes (its strength is not in the table): listed, never charged. -/
def unmatched (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    if excl.contains (s.good, x.sub) && !empty s && (sel rules g s x).isEmpty then
      some ("5121 Impuesto selectivo al consumo / producción y consumo: not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
    else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    ((sel rules g s x).filter fun e => (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (sel rules g s x).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf25 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Impuesto selectivo al consumo / producción y consumo: beer: the 2025 amount is not settled (PwC 2025 HNL 7.07 may be the 2024 amount; RESEARCH_ERRATA R21 hn 3): not computed"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["5121 Impuesto selectivo al consumo / producción y consumo: soft drinks (bebidas gaseosas) are charged on lines with \"sub\": \"sweetenedDrinks\"; other non-alcoholic lines are not charged"] else [])

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["5121 Impuesto selectivo al consumo / producción y consumo: soft drinks (bebidas gaseosas) are charged on lines with \"sub\": \"sweetenedDrinks\"; other non-alcoholic lines are not charged"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g

#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"rum\",\"abvBp\":4000}]}") == [30320]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"rum\",\"abvBp\":3800}]}") == [28810]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"rum\",\"abvBp\":3600}]}") == [27290]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"aguardiente\",\"abvBp\":4500}]}") == [21670]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"aguardiente\",\"abvBp\":4000}]}") == [17830]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"aguardiente\",\"abvBp\":3800}]}") == [14910]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"aguardiente\",\"abvBp\":3000}]}") == [10700]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000}]}") == [49800]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000}]}") == [9220]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"sweetenedDrinks\"}]}") == [1030]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [624]
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"sub\":\"rum\",\"abvBp\":4000}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"sub\":\"rum\",\"abvBp\":4000}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"rum\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":100}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"rum\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":100}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"aguardiente\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":100}]}") == []
#guard (notes25 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"aguardiente\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":100}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"rum\",\"abvBp\":4000}]}") == [31830]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"rum\",\"abvBp\":3800}]}") == [30244]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"rum\",\"abvBp\":3600}]}") == [28653]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"aguardiente\",\"abvBp\":4500}]}") == [22749]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"aguardiente\",\"abvBp\":4000}]}") == [18718]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"aguardiente\",\"abvBp\":3800}]}") == [15651]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"aguardiente\",\"abvBp\":3000}]}") == [11232]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000}]}") == [52281]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000}]}") == [9681]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000}]}") == [7715]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"sweetenedDrinks\"}]}") == [1086]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [655]
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"sub\":\"rum\",\"abvBp\":4000}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":0,\"sub\":\"rum\",\"abvBp\":4000}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"rum\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":100}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"rum\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":100}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"aguardiente\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":100}]}") == []
#guard (notes26 (gl "{\"id\":\"f2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"sub\":\"aguardiente\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":100}]}")).length ≥ 1

end HnGlobal.F2Excise3
