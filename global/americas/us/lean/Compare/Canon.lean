import Lean.Data.Json
import Compare.Extra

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
  /-- optional inputs (`Compare.Extra.AdultX`) -/
  x : Compare.Extra.AdultX := {}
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
  rentalIncome : Int := 0
  charitable : Int := 0
  pensionContributions : Int := 0
  /-- optional inputs (`Compare.Extra.HouseX`) -/
  hx : Compare.Extra.HouseX := {}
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
  { age := natField j "age" 40, wages := intField j "wages", selfEmployment := intField j "selfEmployment",
    pension := intField j "pension", x := Compare.Extra.parseAdultX j }

-- 26 U.S.C. § 61(a): sum amounts from entity-level j["incomes"] array by kind
def sumIncomes (j : Json) (kind : String) : Int :=
  (arrField j "incomes").foldl (fun acc e =>
    match e.getObjVal? "kind" with
    | .ok (.str k) => if k == kind then acc + intField e "amount" else acc
    | _ => acc) 0

-- 26 U.S.C. §§ 61(a)(3)-(5), (7), (10): read nested global-mode j["household"] fields when present so gross income items are not dropped
def parseCanon (j : Json) : Except String Canon := do
  let (hasH, h) := match j.getObjVal? "household" with
    | .ok o@(.obj _) => (true, o)
    | _ => (false, j)
  let id ← match j.getObjVal? "id" with
    | .ok (.str s) => pure s
    | .ok (.num n) => pure (toString (numToInt n))
    | _ => match h.getObjVal? "id" with
      | .ok (.str s) => pure s
      | .ok (.num n) => pure (toString (numToInt n))
      | _ => if hasH then pure "household" else throw "missing id"
  let adultsArr := let a := arrField h "adults"; if a.isEmpty then arrField j "adults" else a
  let adults := adultsArr.toList.map parseAdult
  if adults.isEmpty || adults.length > 2 then throw s!"{id}: 1 or 2 adults required"
  let childrenArr := let c := arrField h "children"; if c.isEmpty then arrField j "children" else c
  -- 26 U.S.C. § 61(a)(4),(5),(7): sum entity-level incomes array entries by kind
  let incomesInterest := sumIncomes j "interest"      -- § 61(a)(4)
  let incomesDividend := sumIncomes j "dividend"       -- § 61(a)(7)
  let incomesRent     := sumIncomes j "rent"           -- § 61(a)(5)
  let incomesCapGains := sumIncomes j "capitalGain"    -- § 61(a)(3)
  pure { id, year := natField j "year" (natField h "year" 2025), adults,
         married := boolField h "married" (boolField j "married"),
         children := childrenArr.toList.map fun c => { age := natField c "age" },
         interest := intField h "interest" (intField j "interest") + incomesInterest,  -- 26 U.S.C. § 61(a)(4)
         dividends := intField h "dividends" (intField h "qualifiedDividends" (intField j "dividends" (intField j "qualifiedDividends"))) + incomesDividend,  -- 26 U.S.C. § 61(a)(7): qualified dividends are gross income; accept either field name
         capitalGains := intField h "capitalGains" (intField j "capitalGains") + incomesCapGains,  -- 26 U.S.C. § 61(a)(3)
         rentalIncome := intField h "rentalIncome" (intField j "rentalIncome") + incomesRent,  -- 26 U.S.C. § 61(a)(5)
         charitable := intField h "charitable" (intField j "charitable"),
         pensionContributions := intField h "pensionContributions" (intField j "pensionContributions"),
         -- 26 U.S.C. §§ 1(h), 61(a)(3)-(5),(7),(10), 163(d), 1411(c)(1): merge top-level household fields with nested j["household"]
         hx := Compare.Extra.parseHouseX (match hasH, j, h with
           | true, .obj kvs, .obj _ => kvs.toList.foldl (fun acc (k, v) =>
               if k != "household" then match acc.getObjVal? k with | .ok _ => acc | .error _ => acc.setObjVal! k v else acc) h
           | _, _, _ => h) }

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
