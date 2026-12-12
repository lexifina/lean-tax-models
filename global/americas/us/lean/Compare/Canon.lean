import Lean.Data.Json
import Compare.Extra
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
  { age := natField j TaxKernel.K.«age».name 40, wages := intField j TaxKernel.K.«wages».name, selfEmployment := intField j TaxKernel.K.«selfEmployment».name,
    pension := intField j TaxKernel.K.«pension».name, x := Compare.Extra.parseAdultX j }

-- Level: Federal (central) | Years in force: 2025 and 2026
-- Held law: exchange/law/US/us_usc61_2024.html (USCODE-2024 Title 26, https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partI-sec61.htm, sha256=cacb490fcdcc1bc7a0679d236431a9af9ebc40da8c40f933e282c2153ee47686):
--   26 U.S.C. § 61(a): "gross income means all income from whatever source derived, including ... (3) Gains derived from dealings in property; (4) Interest; (5) Rents; ... (7) Dividends; (8) Annuities; ... (10) Pensions".
-- Held law: exchange/law/US/us_usc2024_72.html (USCODE-2024 Title 26, https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partII-sec72.htm, sha256=eec9d33e0296f7cce4ae0b344c7817593b118b29c63dc7561a5bfc76bdb5488b):
--   26 U.S.C. § 72(e)(2)(B)(i): "if received before the annuity starting date— (i) shall be included in gross income to the extent allocable to income on the contract".
-- Conditions: kind-tagged incomes array entries [modelled]; annuity exclusion ratio / basis recovery [not modelled: taxable income amount read]; investment interest cap § 163(d)(1) [modelled via hx.investmentInterestPaid].
def sumIncomes (j h : Json) (kind : String) : Int :=
  let a := arrField j TaxKernel.K.«incomes».name
  let arr := if a.isEmpty then arrField h TaxKernel.K.«incomes».name else a
  arr.foldl (fun acc e =>
    match e.getObjVal? TaxKernel.K.«kind».name with
    | .ok (.str k) => if k == kind then acc + intField e TaxKernel.K.«amount».name else acc
    | _ => acc) 0

-- 26 U.S.C. §§ 61(a)(3)-(5), (7), (10): read nested global-mode j["household"] fields when present so gross income items are not dropped
def parseCanon (j : Json) : Except String Canon := do
  let (hasH, h) := match j.getObjVal? TaxKernel.K.«household».name with
    | .ok o@(.obj _) => (true, o)
    | _ => (false, j)
  let id ← match j.getObjVal? TaxKernel.K.«id».name with
    | .ok (.str s) => pure s
    | .ok (.num n) => pure (toString (numToInt n))
    | _ => match h.getObjVal? TaxKernel.K.«id».name with
      | .ok (.str s) => pure s
      | .ok (.num n) => pure (toString (numToInt n))
      | _ => if hasH then pure "household" else throw "missing id"
  let adultsArr := let a := arrField h TaxKernel.K.«adults».name; if a.isEmpty then arrField j TaxKernel.K.«adults».name else a
  let adults := adultsArr.toList.map parseAdult
  if adults.isEmpty || adults.length > 2 then throw s!"{id}: 1 or 2 adults required"
  let childrenArr := let c := arrField h TaxKernel.K.«children».name; if c.isEmpty then arrField j TaxKernel.K.«children».name else c
  -- 26 U.S.C. § 61(a)(3)-(5),(7),(8): sum entity-level or household-level incomes array entries by kind
  let incomesInterest := sumIncomes j h "interest"     -- § 61(a)(4)
  let incomesDividend := sumIncomes j h "dividend"     -- § 61(a)(7)
  let incomesRent     := sumIncomes j h "rent"         -- § 61(a)(5)
  let incomesCapGains := sumIncomes j h "capitalGain"  -- § 61(a)(3)
  let incomesAnnuity  := sumIncomes j h "annuity"      -- §§ 61(a)(8), 72(e)(2)(B)(i)
  let hx0 := Compare.Extra.parseHouseX (match hasH, j, h with
    | true, .obj kvs, .obj _ => kvs.toList.foldl (fun acc (k, v) =>
        if k != "household" then match acc.getObjVal? k with | .ok _ => acc | .error _ => acc.setObjVal! k v else acc) h
    | _, _, _ => h)
  let hx := if hx0.annuityIncome == 0 && incomesAnnuity != 0 then { hx0 with annuityIncome := incomesAnnuity } else hx0
  pure { id, year := natField j TaxKernel.K.«year».name (natField h TaxKernel.K.«year».name 2025), adults,
         married := boolField h TaxKernel.K.«married».name (boolField j TaxKernel.K.«married».name),
         children := childrenArr.toList.map fun c => { age := natField c TaxKernel.K.«age».name },
         interest := intField h TaxKernel.K.«interest».name (intField j TaxKernel.K.«interest».name) + incomesInterest,  -- 26 U.S.C. § 61(a)(4)
         dividends := intField h TaxKernel.K.«dividends».name (intField h TaxKernel.K.«qualifiedDividends».name (intField j TaxKernel.K.«dividends».name (intField j TaxKernel.K.«qualifiedDividends».name))) + incomesDividend,  -- 26 U.S.C. § 61(a)(7): qualified dividends are gross income; accept either field name
         capitalGains := intField h TaxKernel.K.«capitalGains».name (intField j TaxKernel.K.«capitalGains».name) + incomesCapGains,  -- 26 U.S.C. § 61(a)(3)
         rentalIncome := intField h TaxKernel.K.«rentalIncome».name (intField j TaxKernel.K.«rentalIncome».name) + incomesRent,  -- 26 U.S.C. § 61(a)(5)
         charitable := intField h TaxKernel.K.«charitable».name (intField j TaxKernel.K.«charitable».name),
         pensionContributions := intField h TaxKernel.K.«pensionContributions».name (intField j TaxKernel.K.«pensionContributions».name),
         -- 26 U.S.C. §§ 1(h), 61(a)(3)-(5),(7),(8),(10), 163(d), 1411(c)(1): merge top-level household fields with nested j["household"]
         hx }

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
