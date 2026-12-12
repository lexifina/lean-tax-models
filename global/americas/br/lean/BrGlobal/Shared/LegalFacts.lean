-- installed from cover/shared/lean/LegalFacts.lean by install_shared.py; edit the source, not this copy
import Lean
import TaxKernel.Keys

/-! Closed fact shapes. Schema validity and legal eligibility are separate.
No tax rate, tax base or entitlement is supplied by this module. -/
namespace SharedFacts
open Lean

inductive Eligibility where
  | accepted | rejected | unknown
  deriving BEq, Repr

def allEligible (xs : List Eligibility) : Eligibility :=
  if xs.contains .rejected then .rejected
  else if xs.contains .unknown then .unknown else .accepted

inductive Shape where
  | integer (lo hi : Option Int)
  | number (lo hi : Option Int)
  | string (values : List String)
  | boolean
  | date
  | object (fields : List (String × Shape)) (required : List String)
      (relations dateRelations : List (String × String)) (requiresWhen : List (String × String × List String)) (calendarMonth : Bool)
  | array (item : Shape) (lo hi : Nat) (uniqueBy : Option String)

structure Issue where
  path : String
  kind : String
  message : String
  deriving BEq, Repr

structure Validation where
  present : Bool
  issues : List Issue
  deriving BEq, Repr

def Validation.json (v : Validation) : Json :=
  Json.mkObj [("presence", toJson (if v.present then "present" else "absent")),
    ("issues", toJson (v.issues.map fun i => Json.mkObj
      [("path", toJson i.path), ("kind", toJson i.kind), ("message", toJson i.message)]))]

def issue (path message : String) (kind : String := "invalid") : List Issue :=
  [⟨path, kind, message⟩]

def getNumber (j : Json) : Option JsonNumber :=
  match j with | .num n => some n | _ => none

def getInteger (j : Json) : Option Int :=
  match j with
  | .num n =>
    let d : Int := 10 ^ n.exponent
    if n.mantissa % d == 0 then some (n.mantissa / d) else none
  | _ => none

def numberLE (a b : JsonNumber) : Bool :=
  decide (a.mantissa * (10 : Int) ^ b.exponent ≤ b.mantissa * (10 : Int) ^ a.exponent)

def daysInMonth (year month : Int) : Int :=
  if month == 2 then
    if year % 400 == 0 || (year % 4 == 0 && year % 100 != 0) then 29 else 28
  else if [4, 6, 9, 11].contains month then 30 else 31

def validDate (s : String) : Bool :=
  match s.splitOn "-" with
  | [ys, ms, ds] =>
    if ys.length != 4 || ms.length != 2 || ds.length != 2 ||
        !(ys ++ ms ++ ds).toList.all Char.isDigit then false else
    match ys.toInt?, ms.toInt?, ds.toInt? with
    | some y, some m, some d => decide (1 ≤ y ∧ y ≤ 9999 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInMonth y m)
    | _, _, _ => false
  | _ => false

def bounds (n : JsonNumber) (lo hi : Option Int) : Bool :=
  (lo.all fun x => numberLE (.fromInt x) n) && (hi.all fun x => numberLE n (.fromInt x))

def fieldPresent (j : Json) (key : String) : Bool :=
  (j.getObjVal? key).isOk

def calendarIssues (j : Json) (year : Int) (path : String) : List Issue :=
  match getInteger (j.getObjValD TaxKernel.K.«month».name), getNumber (j.getObjValD TaxKernel.K.«days».name) with
  | some month, some days =>
    if month < 1 || month > 12 then [] else
    let limit := daysInMonth year month
    if !numberLE days (.fromInt limit) ||
        (j.getObjValD TaxKernel.K.«wholeMonth».name == .bool true && getInteger (j.getObjValD TaxKernel.K.«days».name) != some limit)
    then issue (path ++ ".days") "inconsistent calendar month" else []
  | _, _ => []

partial def validateNode (shape : Shape) (j : Json) (year : Int) (path : String) : List Issue :=
  if j == .null then issue path "required fact missing" "unknown" else
  match shape with
  | .integer lo hi =>
    match getInteger j, getNumber j with
    | some _, some n => if bounds n lo hi then [] else issue path "outside bounds"
    | _, _ => issue path "expected integer"
  | .number lo hi =>
    match getNumber j with
    | some n => if bounds n lo hi then [] else issue path "outside bounds"
    | none => issue path "expected number"
  | .boolean => match j with | .bool _ => [] | _ => issue path "expected boolean"
  | .string values =>
    match j with
    | .str s => if s.isEmpty || (!values.isEmpty && !values.contains s)
        then issue path "expected declared string" else []
    | _ => issue path "expected declared string"
  | .date => match j with
    | .str s => if validDate s then [] else issue path "expected calendar date"
    | _ => issue path "expected calendar date"
  | .object fields required relations dateRelations conditions calendar =>
    match j with
    | .obj kvs =>
      let extra := kvs.toList.flatMap fun (k, _) =>
        if fields.any (·.1 == k) then [] else issue (path ++ "." ++ k) "undeclared field"
      let required := required ++ conditions.flatMap fun (k, v, ks) =>
        if j.getObjValD k == .str v then ks else []
      let children := fields.flatMap fun (k, s) =>
        if fieldPresent j k || required.contains k then validateNode s (j.getObjValD k) year (path ++ "." ++ k) else []
      let related := relations.flatMap fun (a, b) =>
        match getNumber (j.getObjValD a), getNumber (j.getObjValD b) with
        | some x, some y => if numberLE x y then [] else issue (path ++ "." ++ a) ("exceeds " ++ b)
        | _, _ => []
      let dated := dateRelations.flatMap fun (a, b) =>
        match j.getObjValD a, j.getObjValD b with
        | .str x, .str y => if validDate x && validDate y && decide (y < x)
            then issue (path ++ "." ++ a) ("after " ++ b) else []
        | _, _ => []
      extra ++ children ++ related ++ dated ++ (if calendar then calendarIssues j year path else [])
    | _ => issue path "expected object"
  | .array item lo hi unique =>
    match j with
    | .arr xs =>
      let count := if lo ≤ xs.size && xs.size ≤ hi then [] else issue path "outside array bounds"
      let (_, children) := xs.toList.zipIdx.foldl (fun (st : List Json × List Issue) (x, i) =>
        let is := validateNode item x year s!"{path}[{i}]"
        match unique with
        | none => (st.1, st.2 ++ is)
        | some k =>
          let v := x.getObjValD k
          let comparable := match v with | .str _ => true | .num _ => true | .bool _ => true | _ => false
          let equal := fun a => match getNumber a, getNumber v with
            | some n, some m => numberLE n m && numberLE m n
            | _, _ => a == v
          let duplicate := comparable && st.1.any equal
          (if comparable then st.1 ++ [v] else st.1,
            st.2 ++ is ++ (if duplicate then issue path ("duplicate " ++ k) else []))) ([], [])
      count ++ children
    | _ => issue path "expected array"

def validateRecord (shape : Shape) (j : Json) (year : Int) (path : String := "$") : Validation :=
  if year < 1 || year > 9999 then ⟨j != .null, issue path "a calendar year is required"⟩
  else if j == .null then ⟨false, []⟩ else ⟨true, validateNode shape j year path⟩

end SharedFacts



-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: decimal arithmetic, 3.00 (mantissa 300, exponent 2) is the integer 3; 2.50 is not an integer)
#guard SharedFacts.getInteger (.num ⟨300, 2⟩) == some 3
#guard SharedFacts.getInteger (.num ⟨250, 2⟩) == none
#guard SharedFacts.getInteger (.num ⟨-1200, 1⟩) == some (-120)
-- provenance: property (independent expected value: decimal arithmetic, 1.5 = 1.50 <= 1.50, 1.6 > 1.50, 12 <= 120.0)
#guard SharedFacts.numberLE ⟨15, 1⟩ ⟨150, 2⟩ && SharedFacts.numberLE ⟨150, 2⟩ ⟨15, 1⟩
#guard !SharedFacts.numberLE ⟨16, 1⟩ ⟨150, 2⟩
#guard SharedFacts.numberLE ⟨12, 0⟩ ⟨1200, 1⟩ && !SharedFacts.numberLE ⟨1201, 1⟩ ⟨12, 0⟩
-- provenance: property (independent expected value: Gregorian calendar, 2024 and 2000 are leap years; 2025, 1900 and 2100 are not)
example : SharedFacts.daysInMonth 2024 2 = 29 := by decide
example : SharedFacts.daysInMonth 2000 2 = 29 := by decide
example : SharedFacts.daysInMonth 2025 2 = 28 := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
example : SharedFacts.daysInMonth 1900 2 = 28 := by decide
example : SharedFacts.daysInMonth 2100 2 = 28 := by decide
-- provenance: property (independent expected value: calendar month lengths, April, June, September and November 30 days, the others 31)
example : [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12].map (SharedFacts.daysInMonth 2026) = [31, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31] := by decide
-- provenance: property (independent expected value: Gregorian calendar and the YYYY-MM-DD form of the input schema)
#guard SharedFacts.validDate "2024-02-29" && !SharedFacts.validDate "2025-02-29" && SharedFacts.validDate "2026-12-31" && !SharedFacts.validDate "2026-04-31"
#guard !SharedFacts.validDate "2026-13-01" && !SharedFacts.validDate "2026-01-00" && SharedFacts.validDate "9999-12-31" && !SharedFacts.validDate "2026-1-01"
-- provenance: property (independent expected value: calendar, 2000 is a leap year and 1900 is not)
#guard SharedFacts.validDate "2000-02-29" && !SharedFacts.validDate "1900-02-29"
-- B1 helper tests: end
