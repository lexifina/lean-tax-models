import TaxKernel.Global2

/-!
# MY 5: Excise duty (Excise Act 1976) (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. (2026-11-23): Excise Duties Order 2025 (P.U.(A) 389/2025) against Excise Duties Order 2022 (P.U.(A) 163/2022), lom.agc.gov.my.
2025: Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (beer RM175, wine and spirits RM150 per litre of 100 % vol., cigarettes RM0.40 a stick, cigars RM400 a kg, other inhalable tobacco RM778 a kg), Excise Duties Order 2025 (P.U.(A) 389/2025) from 1.11.2025 (RM192.50, RM165, RM0.42, RM440, RM798; sugar levy RM0.90 a litre; RM0.47 per 100 g on sweetened cocoa, malt and coffee mixes); the 2022 order is the 2025 base only as far as no 2023-25 amending order changed it (B)
2026: Excise Duties Order 2025 (P.U.(A) 389/2025, in force 1.11.2025) for all of 2026: beer RM192.50, wine and spirits RM165.00 per litre of 100 % vol., cigarettes RM0.42 a stick, cigars RM440 a kg, inhalable tobacco RM798 a kg, sugar levy RM0.90 a litre, sweetened cocoa, malt and coffee mixes RM0.47 per 100 g; Langkawi and Labuan orders from 1.1.2026 (P.U.(A) 480, 482/2025) not read
Parameters:
* beer, stout and porter (22.03) (per litre of 100% vol): 175.00 (2025) -> 192.50 (2026, from 2025-11-01); Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2203.00 vs Excise Duties Order 2022 (P.U.(A) 163/2022)
* wine and grape must products (22.04, 22.05) (per litre): 150.00 (2025) -> 165.00 (2026, from 2025-11-01); Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2204, 2205 vs Excise Duties Order 2022 (P.U.(A) 163/2022)
* brandy, whisky, rum, gin, vodka (22.08.20-60) (per litre of 100% vol): 150.00 (2025) -> 165.00 (2026, from 2025-11-01); Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2208.20-2208.60 vs Excise Duties Order 2022 (P.U.(A) 163/2022)
* cigarettes containing tobacco, other and clove (24.02.20) (per stick): 0.40 (2025) -> 0.42 (2026, from 2025-11-01); Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2402.20 vs Excise Duties Order 2022 (P.U.(A) 163/2022)
* cigars, cheroots, cigarillos (24.02.10, 24.02.90.10) (per kg): 400.00 (2025) -> 440.00 (2026, from 2025-11-01); Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2402.10 vs Excise Duties Order 2022 (P.U.(A) 163/2022)
* tobacco products 24.04.11 per kg (per kg): 778.00 (2025) -> 798.00 (2026, from 2025-11-01); Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2404.11 vs Excise Duties Order 2022 (P.U.(A) 163/2022)
* sweetened juices and drinks (20.09, 22.02) sugar levy (per litre or kg): 0.40 (2025) -> 0.90 (2026, from 2025-11-01); Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2009, 2202 vs Excise Duties Order 2022 (P.U.(A) 163/2022)
* cocoa and chocolate powders, malt and coffee mixes with added sugar (18.06, 19.01, 21.01, 21.06) new (per 100 grams): None (2025) -> 4.70 (2026, from 2025-11-01); Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 1806, 1901, 2101, 2106 vs Excise Duties Order 2022 (P.U.(A) 163/2022)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MyGlobal.X2Excise5
open TaxKernel TaxKernel.Global

def name : String := "5121 Excise duty (Excise Act 1976) (X2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .beer, name := "Excise duty (beer)", perUnitNum := 175, perUnitDen := 1, onPureAlcohol := true, validTo := "2025-11-01", statute := "Excise duty (beer): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2203.00 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (to 2025-11-01)" },
   { good := .beer, name := "Excise duty (beer)", perUnitNum := 385, perUnitDen := 2, onPureAlcohol := true, validFrom := "2025-11-01", statute := "Excise duty (beer): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2203.00 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (from 2025-11-01)" },
   { good := .wine, name := "Excise duty (wine)", perUnitNum := 150, perUnitDen := 1, onPureAlcohol := true, validTo := "2025-11-01", statute := "Excise duty (wine): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2204, 2205 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (to 2025-11-01)" },
   { good := .wine, name := "Excise duty (wine)", perUnitNum := 165, perUnitDen := 1, onPureAlcohol := true, validFrom := "2025-11-01", statute := "Excise duty (wine): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2204, 2205 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (from 2025-11-01)" },
   { good := .spirits, name := "Excise duty (spirits)", perUnitNum := 150, perUnitDen := 1, onPureAlcohol := true, validTo := "2025-11-01", statute := "Excise duty (spirits): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2208.20-2208.60 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (to 2025-11-01)" },
   { good := .spirits, name := "Excise duty (spirits)", perUnitNum := 165, perUnitDen := 1, onPureAlcohol := true, validFrom := "2025-11-01", statute := "Excise duty (spirits): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2208.20-2208.60 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (from 2025-11-01)" },
   { good := .cigarettes, name := "Excise duty (cigarettes)", perUnitNum := 2, perUnitDen := 5, validTo := "2025-11-01", statute := "Excise duty (cigarettes): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2402.20 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (to 2025-11-01)" },
   { good := .cigarettes, name := "Excise duty (cigarettes)", perUnitNum := 21, perUnitDen := 50, validFrom := "2025-11-01", statute := "Excise duty (cigarettes): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2402.20 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (from 2025-11-01)" },
   { good := .tobaccoOther, name := "Excise duty (cigars)", sub := "cigars", perKgNum := 400, perKgDen := 1, validTo := "2025-11-01", statute := "Excise duty (cigars): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2402.10 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (to 2025-11-01)" },
   { good := .tobaccoOther, name := "Excise duty (cigars)", sub := "cigars", perKgNum := 440, perKgDen := 1, validFrom := "2025-11-01", statute := "Excise duty (cigars): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2402.10 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (from 2025-11-01)" },
   { good := .tobaccoOther, name := "Excise duty (tobacco products for inhalation without combustion)", sub := "heatedTobacco", perKgNum := 778, perKgDen := 1, validTo := "2025-11-01", statute := "Excise duty (tobacco products for inhalation without combustion): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2404.11 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (to 2025-11-01)" },
   { good := .tobaccoOther, name := "Excise duty (tobacco products for inhalation without combustion)", sub := "heatedTobacco", perKgNum := 798, perKgDen := 1, validFrom := "2025-11-01", statute := "Excise duty (tobacco products for inhalation without combustion): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2404.11 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (from 2025-11-01)" },
   { good := .nonAlcoholic, name := "Sugar levy (sweetened juices and drinks)", sub := "sweetenedDrinks", perUnitNum := 9, perUnitDen := 10, validFrom := "2025-11-01", statute := "Sugar levy (sweetened juices and drinks): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2009, 2202 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025 (RM0.90 a litre); before it not computed: the 2022 order read RM0.40 but a 2023-25 amending order may have changed it (research note) (from 2025-11-01)" },
   { good := .food, name := "Excise duty (cocoa, malt and coffee mixes with added sugar)", sub := "sweetenedMixes", perKgNum := 47, perKgDen := 10, validFrom := "2025-11-01", statute := "Excise duty (cocoa, malt and coffee mixes with added sugar): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 1806, 1901, 2101, 2106 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2022 (P.U.(A) 163/2022) until 31.10.2025 (taken as the 2025 base: no 2023-25 amending order read), Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025) from 1.11.2025; (2026-11-23) (from 2025-11-01)" }]

def rules26 : List ExciseRule :=
  [{ good := .beer, name := "Excise duty (beer)", perUnitNum := 385, perUnitDen := 2, onPureAlcohol := true, statute := "Excise duty (beer): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2203.00 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025); (2026-11-23)" },
   { good := .wine, name := "Excise duty (wine)", perUnitNum := 165, perUnitDen := 1, onPureAlcohol := true, statute := "Excise duty (wine): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2204, 2205 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025); (2026-11-23)" },
   { good := .spirits, name := "Excise duty (spirits)", perUnitNum := 165, perUnitDen := 1, onPureAlcohol := true, statute := "Excise duty (spirits): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2208.20-2208.60 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025); (2026-11-23)" },
   { good := .cigarettes, name := "Excise duty (cigarettes)", perUnitNum := 21, perUnitDen := 50, statute := "Excise duty (cigarettes): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2402.20 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025); (2026-11-23)" },
   { good := .tobaccoOther, name := "Excise duty (cigars)", sub := "cigars", perKgNum := 440, perKgDen := 1, statute := "Excise duty (cigars): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2402.10 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025); (2026-11-23)" },
   { good := .tobaccoOther, name := "Excise duty (tobacco products for inhalation without combustion)", sub := "heatedTobacco", perKgNum := 798, perKgDen := 1, statute := "Excise duty (tobacco products for inhalation without combustion): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2404.11 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025); (2026-11-23)" },
   { good := .nonAlcoholic, name := "Sugar levy (sweetened juices and drinks)", sub := "sweetenedDrinks", perUnitNum := 9, perUnitDen := 10, statute := "Sugar levy (sweetened juices and drinks): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 2009, 2202 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025); (2026-11-23)" },
   { good := .food, name := "Excise duty (cocoa, malt and coffee mixes with added sugar)", sub := "sweetenedMixes", perKgNum := 47, perKgDen := 10, statute := "Excise duty (cocoa, malt and coffee mixes with added sugar): Excise Duties Order 2025 (P.U.(A) 389/2025), Schedule heading 1806, 1901, 2101, 2106 vs Excise Duties Order 2022 (P.U.(A) 163/2022); Excise Duties Order 2025 (P.U.(A) 389/2025, gazetted 31.10.2025, in force 1.11.2025); (2026-11-23)" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

/-- Sub-categories with rules of their own: a rule without a sub does not take their lines. -/
def excl : List (Good × String) := []

def sel (rules : List ExciseRule) (g : CanonGlobal) (s : Spend) (x : SpendX) : List ExciseRule :=
  (rules.filter fun e => e.appliesTo g.year s x && !empty s && (e.sub != "" || !(excl.contains (s.good, x.sub))))

/-- A line of such a sub-category that no rule takes (its strength is not in the table): listed, never charged. -/
def unmatched (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    if excl.contains (s.good, x.sub) && !empty s && (sel rules g s x).isEmpty then
      some ("5121 Excise duty (Excise Act 1976): not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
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
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 Excise duty (Excise Act 1976): 5121 excise on petrol and diesel: not modelled (subsidised-fuel orders not read)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["5121 Excise duty (Excise Act 1976): 5121 excise on tobacco other than cigarettes: modelled only on lines with \"sub\": \"cigars\" or \"heatedTobacco\" and \"massG\"; other lines not computed"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["5121 Excise duty (Excise Act 1976): 5121 sugar levy: charged on lines with \"sub\": \"sweetenedDrinks\" (taken as above the sugar threshold; the threshold is not in the research); other lines not charged"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["5121 Excise duty (Excise Act 1976): 5121 excise on rice wine, cider, perry and other spirits classes, and on ethyl alcohol: not modelled"] else [])

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 Excise duty (Excise Act 1976): 5121 excise on petrol and diesel: not modelled (subsidised-fuel orders not read)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["5121 Excise duty (Excise Act 1976): 5121 excise on tobacco other than cigarettes: modelled only on lines with \"sub\": \"cigars\" or \"heatedTobacco\" and \"massG\"; other lines not computed"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["5121 Excise duty (Excise Act 1976): 5121 sugar levy: charged on lines with \"sub\": \"sweetenedDrinks\" (taken as above the sugar threshold; the threshold is not in the research); other lines not charged"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["5121 Excise duty (Excise Act 1976): 5121 excise on rice wine, cider, perry and other spirits classes, and on ethyl alcohol: not modelled"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g

#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":500}]}") == [8750]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":1200}]}") == [18000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [60000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [400]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cigars\",\"massG\":10000}]}") == [4000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"heatedTobacco\",\"massG\":10000}]}") == [7780]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"sweetenedDrinks\"}]}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-01-15\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"sweetenedMixes\",\"massG\":10000}]}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":500}]}") == [9625]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":1200}]}") == [19800]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [66000]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [420]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cigars\",\"massG\":10000}]}") == [4400]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"heatedTobacco\",\"massG\":10000}]}") == [7980]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"sweetenedDrinks\"}]}") == [900]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"sweetenedMixes\",\"massG\":10000}]}") == [47]
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":0,\"abvBp\":500}]}") == []
#guard (notes25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":0,\"abvBp\":500}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-11-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":500}]}") == [9625]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":1200}]}") == [19800]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000,\"abvBp\":4000}]}") == [66000]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [420]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"cigars\",\"massG\":10000}]}") == [4400]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"heatedTobacco\",\"massG\":10000}]}") == [7980]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"sweetenedDrinks\"}]}") == [900]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"food\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"sweetenedMixes\",\"massG\":10000}]}") == [47]
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":0,\"abvBp\":500}]}") == []
#guard (notes26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":0,\"abvBp\":500}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f3\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-01\",\"household\":{\"id\":\"f3\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end MyGlobal.X2Excise5
