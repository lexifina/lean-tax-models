import Lean.Data.Json

/-!
# TaxKernel.JsonField: the untyped JSON field readers

Moved unchanged (2026-12-11, reviewer D) from `TaxKernel.HouseholdLine` (`numToInt`, `intField`, `natField`, `boolField`,
`arrField`), `TaxKernel.Global.Types` (`strField`) and `TaxKernel.Global2.WhtState` (`optBoolField`), so that
`TaxKernel.KeyRead` can define the kind-checked reads on top of them and `HouseholdLine` can use those. Same names, same
namespaces, same bodies: every importer of the old modules still sees them. Models should read a declared key with
`TaxKernel.K.«key».int j` (`.nat`, `.bool`, `.optBool`, `.str`, `.arr`) instead of these.
-/

namespace TaxKernel
open Lean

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

end TaxKernel

namespace TaxKernel.Global
open Lean TaxKernel

def strField (j : Json) (k : String) (dflt : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => dflt

def optBoolField (j : Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

end TaxKernel.Global
