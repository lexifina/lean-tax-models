import TaxKernel.Global2

/-!
# JM 2: Special consumption tax (alcohol and cigarettes) (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. (EY summary of the 2026/27 revenue measures; final orders not read).
2025: GCT Act Third Schedule SCT as in force 2025: J$1,230 per litre of pure alcohol on alcoholic beverages, J$17 per cigarette (EY, the rates the 2026/27 measures replace; B)
2026: SCT raised from 1.5.2026: J$1,400 per litre of pure alcohol, J$20 per cigarette (EY summary of the tabled 2026/27 measures; the final orders were not read; B); 1.1-30.4.2026 at the 2025 rates
Parameters:
* SCT on alcoholic beverages: 1230 (2025) -> 1400 (2026, from 2026-05-01); General Consumption Tax Act, Third Schedule (special consumption tax)
* SCT on alcoholic beverages: 1230 (2025) -> 1400 (2026, from 2026-05-01); General Consumption Tax Act, Third Schedule (special consumption tax)
* SCT on alcoholic beverages: 1230 (2025) -> 1400 (2026, from 2026-05-01); General Consumption Tax Act, Third Schedule (special consumption tax)
* SCT on cigarettes: 17 (2025) -> 20 (2026, from 2026-05-01); General Consumption Tax Act, Third Schedule (special consumption tax)

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace JmGlobal.F1Excise2
open TaxKernel TaxKernel.Global

def name : String := "5121 Special consumption tax (alcohol and cigarettes) (F1)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .beer, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1230, perUnitDen := 1, onPureAlcohol := true, statute := "General Consumption Tax Act, Third Schedule (special consumption tax): J$1,230 per litre of pure alcohol (EY)" },
   { good := .wine, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1230, perUnitDen := 1, onPureAlcohol := true, statute := "General Consumption Tax Act, Third Schedule (special consumption tax): J$1,230 per litre of pure alcohol (EY)" },
   { good := .spirits, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1230, perUnitDen := 1, onPureAlcohol := true, statute := "General Consumption Tax Act, Third Schedule (special consumption tax): J$1,230 per litre of pure alcohol (EY)" },
   { good := .cigarettes, name := "Special consumption tax (cigarettes)", perUnitNum := 17, perUnitDen := 1, statute := "General Consumption Tax Act, Third Schedule (special consumption tax): J$17 per cigarette (EY)" }]

def rules26 : List ExciseRule :=
  [{ good := .beer, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1230, perUnitDen := 1, onPureAlcohol := true, validTo := "2026-05-01", statute := "General Consumption Tax Act, Third Schedule (special consumption tax): J$1,230 per litre of pure alcohol (EY) (to 2026-05-01)" },
   { good := .beer, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1400, perUnitDen := 1, onPureAlcohol := true, validFrom := "2026-05-01", statute := "General Consumption Tax Act, Third Schedule (special consumption tax) as amended from 1.5.2026: J$1,400 per litre of pure alcohol (EY) (from 2026-05-01)" },
   { good := .wine, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1230, perUnitDen := 1, onPureAlcohol := true, validTo := "2026-05-01", statute := "General Consumption Tax Act, Third Schedule (special consumption tax): J$1,230 per litre of pure alcohol (EY) (to 2026-05-01)" },
   { good := .wine, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1400, perUnitDen := 1, onPureAlcohol := true, validFrom := "2026-05-01", statute := "General Consumption Tax Act, Third Schedule (special consumption tax) as amended from 1.5.2026: J$1,400 per litre of pure alcohol (EY) (from 2026-05-01)" },
   { good := .spirits, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1230, perUnitDen := 1, onPureAlcohol := true, validTo := "2026-05-01", statute := "General Consumption Tax Act, Third Schedule (special consumption tax): J$1,230 per litre of pure alcohol (EY) (to 2026-05-01)" },
   { good := .spirits, name := "Special consumption tax (alcoholic beverages)", perUnitNum := 1400, perUnitDen := 1, onPureAlcohol := true, validFrom := "2026-05-01", statute := "General Consumption Tax Act, Third Schedule (special consumption tax) as amended from 1.5.2026: J$1,400 per litre of pure alcohol (EY) (from 2026-05-01)" },
   { good := .cigarettes, name := "Special consumption tax (cigarettes)", perUnitNum := 17, perUnitDen := 1, validTo := "2026-05-01", statute := "General Consumption Tax Act, Third Schedule (special consumption tax): J$17 per cigarette (EY) (to 2026-05-01)" },
   { good := .cigarettes, name := "Special consumption tax (cigarettes)", perUnitNum := 20, perUnitDen := 1, validFrom := "2026-05-01", statute := "General Consumption Tax Act, Third Schedule (special consumption tax) as amended from 1.5.2026: J$20 per cigarette (EY) (from 2026-05-01)" }]

/-- A line with neither an amount nor a quantity buys nothing. -/
def empty (s : Spend) : Bool := decide (s.amount ≤ 0) && decide (s.quantity ≤ 0)

/-- The input a rule reads that the line does not give (`none`: computed). -/
def lacks (e : ExciseRule) (s : Spend) (x : SpendX) : Option String :=
  if (e.perUnitNum != 0 || e.minNum != 0 || (e.perKgNum != 0 && e.mgPerUnit != 0)) && decide (s.quantity ≤ 0) then some "quantity"
  else if e.onPureAlcohol && decide (s.abvBp ≤ 0) then some "abvBp"
  else if e.perKgNum != 0 && e.mgPerUnit == 0 && decide (x.massG < 0) then some "massG"
  else none

def charges (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s && (lacks e s x).isNone).map (·.toCharge g.year s x)

def lacking (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  ((consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    (rules.filter fun e => e.appliesTo g.year s x && !empty s).filterMap fun e =>
      (lacks e s x).map fun k => "5121 " ++ e.name ++ ": not computed: input absent (\"consumption\"[" ++ toString i ++ "].\"" ++ k ++ "\")").eraseDups

def notesOf (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then ["5121 Special consumption tax (alcohol and cigarettes): the special consumption tax on petroleum is not modelled (rates not read)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther) then ["5121 Special consumption tax (alcohol and cigarettes): the special consumption tax on tobacco other than cigarettes is not modelled (rates not read)"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf rules26 g

#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":100000,\"quantity\":10000,\"abvBp\":500}]}") == [615]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":100000,\"quantity\":10000,\"abvBp\":1200}]}") == [1476]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":100000,\"quantity\":10000,\"abvBp\":4000}]}") == [4920]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":100000,\"quantity\":10000}]}") == [170]
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":100000,\"quantity\":0,\"abvBp\":500}]}") == []
#guard (notes25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":100000,\"quantity\":0,\"abvBp\":500}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":100000,\"quantity\":10000,\"abvBp\":500}]}") == [615]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":100000,\"quantity\":10000,\"abvBp\":1200}]}") == [1476]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":100000,\"quantity\":10000,\"abvBp\":4000}]}") == [4920]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":100000,\"quantity\":10000}]}") == [170]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-05-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":100000,\"quantity\":10000,\"abvBp\":500}]}") == [700]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-05-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"wine\",\"amount\":100000,\"quantity\":10000,\"abvBp\":1200}]}") == [1680]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-05-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"spirits\",\"amount\":100000,\"quantity\":10000,\"abvBp\":4000}]}") == [5600]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-05-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":100000,\"quantity\":10000}]}") == [200]
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-05-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":100000,\"quantity\":0,\"abvBp\":500}]}") == []
#guard (notes26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-05-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":100000,\"quantity\":0,\"abvBp\":500}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-05-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"beer\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"f1\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-05-01\",\"household\":{\"id\":\"f1\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end JmGlobal.F1Excise2
