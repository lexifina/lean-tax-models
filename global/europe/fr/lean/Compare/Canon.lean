import Lean.Data.Json
import TaxKernel.Keys

/-!
# The canonical household of the five-country comparison

`cmp/shared/CONTRACT.md` fixes one input line per household (JSON) and one output line per household and
country. This file reads the input into a Lean structure and writes the output object. Amounts are whole units of
the local currency (`Int`). A missing field reads as its default (0, no children, not married); a number with a
fraction is rounded half up to the unit.
-/

namespace Compare
open Lean

structure Adult where
  age : Nat := 40
  wages : Int := 0
  selfEmployment : Int := 0
  pension : Int := 0
  deriving Repr, Inhabited

structure Child where
  age : Nat := 0
  deriving Repr, Inhabited

structure Canon where
  id : String
  year : Nat := 2025
  adults : List Adult := [{}]
  married : Bool := false
  children : List Child := []
  interest : Int := 0
  dividends : Int := 0
  capitalGains : Int := 0
  /-- CGI art. 200 A, 2: express global election for the progressive scale. -/
  frCapitalScaleOption : Bool := false
  /-- CGI art. 83: internal capital-income attribution may treat wages as the net taxable salary in box 1AJ. -/
  frWagesTaxable : Bool := false
  /-- CGI art. 224 II, ninth paragraph: income of the year that by its nature is not received annually
  (`exceptionalIncome`) and the average of the net incomes taxed for the three previous years
  (`priorYearsNetIncome`, three values); -1 = not stated. -/
  frExceptionalIncome : Int := 0
  frPriorAvg : Int := -1
  rentalIncome : Int := 0
  charitable : Int := 0
  pensionContributions : Int := 0
  deriving Repr, Inhabited

/-- A JSON number as a whole number of units, half up (`mantissa / 10^exponent`). -/
def numToInt (n : JsonNumber) : Int :=
  let d : Int := (10 : Int) ^ n.exponent
  (2 * n.mantissa + d) / (2 * d)

def intField (j : Json) (k : String) (dflt : Int := 0) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => numToInt n
  | _ => dflt

def natField (j : Json) (k : String) (dflt : Nat := 0) : Nat :=
  (intField j k dflt).toNat

def boolField (j : Json) (k : String) (dflt : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => dflt

def arrField (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a
  | _ => #[]

def parseAdult (j : Json) : Adult :=
  { age := natField j TaxKernel.K.«age».name 40, wages := intField j TaxKernel.K.«wages».name, selfEmployment := intField j TaxKernel.K.«selfEmployment».name,
    pension := intField j TaxKernel.K.«pension».name }

def parseCanon (j : Json) : Except String Canon := do
  let id ← match j.getObjVal? TaxKernel.K.«id».name with
    | .ok (.str s) => pure s
    | .ok (.num n) => pure (toString (numToInt n))
    | _ => throw "missing id"
  let adults := (arrField j TaxKernel.K.«adults».name).toList.map parseAdult
  if adults.isEmpty || adults.length > 2 then throw s!"{id}: 1 or 2 adults required"
  -- CGI art. 6(5), in force in 2025 and 2026: « imposition commune ... pendant l'année du mariage ».
  -- A marriage-year flag with two recorded adults establishes the joint default; a separate-return
  -- election is applied by the French household concept rule.
  let married := boolField j TaxKernel.K.«married».name || (boolField j TaxKernel.K.«marriedThisYear».name && adults.length == 2)
  pure { id, year := natField j TaxKernel.K.«year».name 2025, adults, married,
         children := (arrField j TaxKernel.K.«children».name).toList.map fun c => { age := natField c TaxKernel.K.«age».name },
         interest := intField j TaxKernel.K.«interest».name, dividends := intField j TaxKernel.K.«dividends».name,
         capitalGains := intField j TaxKernel.K.«capitalGains».name, frCapitalScaleOption := boolField j TaxKernel.K.«frCapitalScaleOption».name,
         frExceptionalIncome := intField j TaxKernel.K.«exceptionalIncome».name,
         frPriorAvg := (match (arrField j TaxKernel.K.«priorYearsNetIncome».name).toList with
           | [a, b, c] => (max 0 (a.getInt?.toOption.getD 0) + max 0 (b.getInt?.toOption.getD 0) + max 0 (c.getInt?.toOption.getD 0)) / 3
           | _ => -1),
         rentalIncome := intField j TaxKernel.K.«rentalIncome».name,
         charitable := intField j TaxKernel.K.«charitable».name, pensionContributions := intField j TaxKernel.K.«pensionContributions».name }

/-- Gross income in the sense of the contract: earnings, pensions and investment and rental income. -/
def Canon.gross (c : Canon) : Int :=
  c.adults.foldl (fun a p => a + p.wages + p.selfEmployment + p.pension) 0
    + c.interest + c.dividends + c.capitalGains + c.rentalIncome

/-- Split a household total between two returns: the first gets the odd unit. -/
def half1 (x : Int) : Int := x - x / 2
def half2 (x : Int) : Int := x / 2

/-- One output line (contract): the figures every country reports. -/
structure Out where
  id : String
  country : String
  currency : String
  incomeTax : Int
  surtaxes : List (String × Int)
  localIncomeTax : Int
  employeeSocial : Int
  benefits : Int
  detail : List (String × Json)
  unsupported : List String

def Out.net (o : Out) (gross : Int) : Int :=
  gross - o.incomeTax - o.surtaxes.foldl (fun a p => a + p.2) 0 - o.localIncomeTax - o.employeeSocial + o.benefits

def Out.toJson (o : Out) : Json :=
  Json.mkObj [("id", Json.str o.id), ("country", Json.str o.country), ("currency", Json.str o.currency),
    ("incomeTax", Lean.toJson o.incomeTax),
    ("surtaxes", Json.mkObj (o.surtaxes.map fun (k, v) => (k, Lean.toJson v))),
    ("localIncomeTax", Lean.toJson o.localIncomeTax), ("employeeSocial", Lean.toJson o.employeeSocial),
    ("benefits", Lean.toJson o.benefits), ("detail", Json.mkObj o.detail),
    ("unsupported", Json.arr (o.unsupported.map Json.str).toArray)]

end Compare
