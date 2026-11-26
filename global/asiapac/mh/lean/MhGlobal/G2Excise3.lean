import TaxKernel.Global2

/-!
# MH 3: Excise tax (Excise Tax Act 2025) (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. Excise Tax Act 2025 First Schedule.
2025: Excise Tax Act 2025 (P.L. 2025-46) s. 2043 (2): applies to imports or removals on or after 1.10.2026: no excise tax in 2025 (cited absence, unchanged); the 2025 duties on tobacco, alcohol and fuel are import duties (5120)
2026: Complete list screen: Nitijela Public Laws by year, P.L. 2024-1..18, 2025-19..55, 2026-56..81 (contiguous; last P.L. 2026-81 Appropriations FY2027). Tax Acts in it: P.L. 2024-14 and 2025-34 (wage tax), 2025-31 (Import Duties s. 227), 2025-38 Net Profit Tax, 2025-39 (sports import-duty exemption), 2025-46 Excise Tax, 2025-47 Consumption Tax, 2025-48 Tax Administration, 2026-68 Income Tax (Amendment), 2026-69 Betelnut (import duty); no Act on social security, property, wealth, inheritance or transfer taxes. Excise Tax Act 2025 (P.L. 2025-46, asiapac/mh/law) s. 2043 (2): applies to imports or removals of excisable goods on or after 1.10.2026; First Schedule rates below; s. 2009 indexes specific rates from 1 October each year (first indexation day after the rates apply: presumably 1.10.2027; no notice read). No amending Act in the list.
Parameters:
* excise: cigarettes: None (2025) -> 1/10 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule
* excise: cigars; other tobacco: None (2025) -> 250000/1701 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule
* excise: beer and mixed drinks; wine; spirits: None (2025) -> 25000/16131 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule
* excise: beer and mixed drinks; wine; spirits: None (2025) -> 3250000/946353 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule
* excise: beer and mixed drinks; wine; spirits: None (2025) -> 10000000/946353 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule
* excise: gasoline; diesel; jet A-1; LPG: None (2025) -> 125000/946353 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule
* excise: gasoline; diesel; jet A-1; LPG: None (2025) -> 25000/315451 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule
* excise: soft drinks: None (2025) -> 140000/177441 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule
* excise: soft drinks: None (2025) -> 20000/59147 (2026, from 2026-10-01); Excise Tax Act 2025 First Schedule

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MhGlobal.G2Excise3
open TaxKernel TaxKernel.Global

def name : String := "5121 Excise tax (Excise Tax Act 2025) (G2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  []

def rules26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise tax (cigarettes)", perUnitNum := 1, perUnitDen := 10, validFrom := "2026-10-01", statute := "Excise tax (cigarettes): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .tobaccoOther, name := "Excise tax (other tobacco)", perKgNum := 250000, perKgDen := 1701, validFrom := "2026-10-01", statute := "Excise tax (other tobacco): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .beer, name := "Excise tax (beer)", perUnitNum := 25000, perUnitDen := 16131, validFrom := "2026-10-01", statute := "Excise tax (beer): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .wine, name := "Excise tax (wine)", perUnitNum := 3250000, perUnitDen := 946353, validFrom := "2026-10-01", statute := "Excise tax (wine): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .spirits, name := "Excise tax (spirits)", perUnitNum := 10000000, perUnitDen := 946353, validFrom := "2026-10-01", statute := "Excise tax (spirits): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .petrol, name := "Excise tax (gasoline)", perUnitNum := 125000, perUnitDen := 946353, validFrom := "2026-10-01", statute := "Excise tax (gasoline): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .diesel, name := "Excise tax (diesel)", perUnitNum := 25000, perUnitDen := 315451, validFrom := "2026-10-01", statute := "Excise tax (diesel): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .nonAlcoholic, name := "Excise tax (carbonated soft drinks)", sub := "carbonated", perUnitNum := 140000, perUnitDen := 177441, validFrom := "2026-10-01", statute := "Excise tax (carbonated soft drinks): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .nonAlcoholic, name := "Excise tax (non-carbonated and artificially flavoured soft drinks)", sub := "nonCarbonated", perUnitNum := 20000, perUnitDen := 59147, validFrom := "2026-10-01", statute := "Excise tax (non-carbonated and artificially flavoured soft drinks): Excise Tax Act 2025 (P.L. 2025-46, 11 MIRC Ch. 20) First Schedule, applies to imports and removals on or after 1.10.2026 (s. 2043 (2)) (from 2026-10-01)" },
   { good := .other, sub := "newMotorVehicle", name := "Excise tax (new imported motor vehicle)",
     perUnitNum := 2500, imported := some true, validFrom := "2026-10-01",
     statute := "Read PL2025-46 ss104/143(2), FirstSchedule: newmotorvehicle2500USD/unit fromOct1; declarednew asserts registration/sale/mileage definition and100000milemaximum" },
   { good := .other, sub := "usedMotorVehicle", name := "Excise tax (used imported motor vehicle)",
     perUnitNum := 2000, imported := some true, validFrom := "2026-10-01",
     statute := "Read PL2025-46 ss104/143(2), FirstSchedule: usedmotorvehicle2000USD/unit fromOct1; declaredused asserts statutoryclassification and100000milemaximum" },
   { good := .other, sub := "publicTransportVehicle", name := "Excise tax (public transport vehicle)",
     adValoremBp := 500, valueBase := .beforeTax, validFrom := "2026-10-01",
     statute := "Excise Tax Act 2025 First Schedule: public transport vehicles, 5% of excisable value" },
   { good := .other, sub := "cigar", name := "Excise tax (cigars)",
     adValoremBp := 15100, valueBase := .beforeTax, validFrom := "2026-10-01",
     statute := "Excise Tax Act 2025 First Schedule: cigars, 151% of excisable value" },
   { good := .other, sub := "mixedDrink", name := "Excise tax (mixed drinks)",
     perUnitNum := 25000, perUnitDen := 16131, validFrom := "2026-10-01",
     statute := "Excise Tax Act 2025 First Schedule: beer and mixed drinks, $0.55 per 12 ounce unit" }]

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
      some ("5121 Excise tax (Excise Tax Act 2025): not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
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

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["5121 Excise tax (Excise Tax Act 2025): the other-tobacco rate needs the line mass (massG)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic) then ["5121 Excise tax (Excise Tax Act 2025): soft drinks are charged on lines with \"sub\": \"carbonated\" or \"nonCarbonated\"; other lines are not charged"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["5121 Excise tax (Excise Tax Act 2025): excise on jet A-1 and LPG (per pound) is not modelled"] else [])

def family25 : Family := { name := name, covers := [], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .other && ["newMotorVehicle", "usedMotorVehicle"].contains x.sub) then ["Imported motor vehicles: quantity 1000 is one vehicle; the statutory class asserts the First Schedule sale, registration and mileage conditions."] else [])

#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"carbonated\"}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"nonCarbonated\"}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"carbonated\"}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"nonCarbonated\"}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [100]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000,\"massG\":10000}]}") == [1469]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1000000,\"quantity\":1000000}]}") == [1549]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":1000000,\"quantity\":1000000}]}") == [3434]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":1000000,\"quantity\":1000000}]}") == [10566]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"petrol\",\"amount\":1000000,\"quantity\":1000000}]}") == [132]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"diesel\",\"amount\":1000000,\"quantity\":1000000}]}") == [79]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"carbonated\"}]}") == [788]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"nonAlcoholic\",\"amount\":1000000,\"quantity\":1000000,\"sub\":\"nonCarbonated\"}]}") == [338]
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":0}]}") == []
#guard (notes26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":0}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"g2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-10-01\",\"household\":{\"id\":\"g2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end MhGlobal.G2Excise3
