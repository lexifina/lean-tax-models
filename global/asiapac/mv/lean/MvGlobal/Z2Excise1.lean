import TaxKernel.Global2

/-!
# MV 1: Import duty on tobacco (5121), generated (2026-11-23)

Kind `per_unit`, input `basket`. MV Republic report of the amendment of the import duties on tobacco (1.11.2024) and Law 5/2026 (in force 2.7.2026).
2025: Export-Import Act chapter 24 duty as in force 2025 (from 1.11.2024): cigarettes and beedies 50 % plus MVR 8 per item; other tobacco products (prepared tobacco and alternatives) 200 % (MV Republic report)
2026: Law 5/2026 (20th amendment, in force 2.7.2026): cigarettes MVR 4 per stick plus 30 % (from MVR 8 plus 50 %); other chapter 24 goods stay 200 %; 1.1-1.7.2026 at the 2025 values
Parameters:
* import duty on cigarettes (HS 24, per stick): {'per': '8', 'adv': '50'} (2025) -> {'per': '4', 'adv': '30'} (2026, from 2026-07-02); Export-Import Act (Law 31/79), chapter 24 duty
* import duty on other HS chapter 24 tobacco goods: {'adv': '200'} (2025) -> {'adv': '200'} (2026); Export-Import Act (Law 31/79), chapter 24 duty

An input a rule needs that the line does not give is never charged 0: the family lists it as not computed.
The guards below were computed by famgen.py's own Python evaluation of the same rules (an independent check).
-/

namespace MvGlobal.Z2Excise1
open TaxKernel TaxKernel.Global

def name : String := "5121 Import duty on tobacco (Z2)"

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (f : Family) (g : CanonGlobal) : List Int := (f.run [] g []).map (·.due)

def rules25 : List ExciseRule :=
  [{ good := .cigarettes, name := "Import duty (cigarettes)", perUnitNum := 8, perUnitDen := 1, adValoremBp := 5000, valueBase := .retail, statute := "Export-Import Act (Law 31/79), chapter 24 duty: cigarettes MVR 8 per stick plus 50 %" },
   { good := .tobaccoOther, name := "Import duty (other tobacco goods)", adValoremBp := 20000, valueBase := .retail, statute := "Export-Import Act (Law 31/79), chapter 24 duty: other chapter 24 tobacco goods 200 %" }]

def rules26 : List ExciseRule :=
  [{ good := .cigarettes, name := "Import duty (cigarettes)", perUnitNum := 8, perUnitDen := 1, adValoremBp := 5000, valueBase := .retail, validTo := "2026-07-02", statute := "Export-Import Act (Law 31/79), chapter 24 duty: cigarettes MVR 8 per stick plus 50 % (to 2026-07-02)" },
   { good := .cigarettes, name := "Import duty (cigarettes)", perUnitNum := 4, perUnitDen := 1, adValoremBp := 3000, valueBase := .retail, validFrom := "2026-07-02", statute := "Export-Import Act (Law 31/79), chapter 24 duty as amended by Law 5/2026 (in force 2.7.2026): cigarettes MVR 4 per stick plus 30 % (from 2026-07-02)" },
   { good := .tobaccoOther, name := "Import duty (other tobacco goods)", adValoremBp := 20000, valueBase := .retail, statute := "Export-Import Act (Law 31/79), chapter 24 duty: other chapter 24 tobacco goods 200 %" }]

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
      some ("5121 Import duty on tobacco: not computed: " ++ "\"consumption\"[" ++ toString i ++ "] (" ++ x.sub ++ ", " ++ toString s.abvBp ++ " bp vol): strength not in the table")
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
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["5121 Import duty on tobacco: import duty on alcohol (customs tariff) not modelled: rates not read"] else [])

def notesOf26 (rules : List ExciseRule) (g : CanonGlobal) : List String :=
  lacking rules g ++ unmatched rules g
  ++ (if g.consumption.any (fun s => s.good == .beer || s.good == .wine || s.good == .spirits) then ["5121 Import duty on tobacco: import duty on alcohol (customs tariff) not modelled: rates not read"] else [])

def family25 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules25 g }
def family26 : Family := { name := name, covers := [.excise], run := fun _ g _ => charges rules26 g }
def notes25 (g : CanonGlobal) : List String := notesOf25 rules25 g
def notes26 (g : CanonGlobal) : List String := notesOf26 rules26 g

#guard dues family25 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [508000]
#guard dues family25 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000}]}") == [2000000]
#guard dues family25 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":0}]}") == []
#guard (notes25 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":0}]}")).length ≥ 1
#guard dues family25 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family25 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2025,\"date\":\"2025-07-01\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []
#guard dues family26 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [508000]
#guard dues family26 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-01-15\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000}]}") == [2000000]
#guard dues family26 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-02\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":1000000}]}") == [304000]
#guard dues family26 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-02\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"tobaccoOther\",\"amount\":1000000,\"quantity\":1000000}]}") == [2000000]
#guard dues family26 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-02\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":0}]}") == []
#guard (notes26 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-02\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":1000000,\"quantity\":0}]}")).length ≥ 1
#guard dues family26 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-02\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"consumption\":[{\"good\":\"cigarettes\",\"amount\":0,\"quantity\":0}]}") == []
#guard dues family26 (gl "{\"id\":\"z2\",\"schema\":\"global/2.0\",\"year\":2026,\"date\":\"2026-07-02\",\"household\":{\"id\":\"z2\",\"adults\":[{\"age\":40,\"wages\":1000000}]}}") == []

end MvGlobal.Z2Excise1
