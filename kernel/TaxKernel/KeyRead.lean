import Lean.Data.Json
import TaxKernel.Keys
import TaxKernel.JsonField

/-!
# TaxKernel.KeyRead: kind-checked reads of declared input keys (L053, L017, L062)

`TaxKernel.K.«key».int j` reads the declared key `key` from the JSON object `j` exactly as
`intField j TaxKernel.K.«key».name` does (`int_eq`: the same function, so no output changes), but it compiles only
when the key's declared kind is one that read may take: the auto-param `h : k.kind ∈ intKinds := by decide` is
decided when the model is built. A flag, text or list key read as a number, a number read as a flag, or a key whose
kind was never decided (`any`) is a compile error. A JSON key that two models read as two kinds has two declarations
(`«key»` and `«key@kind»`, TaxKernel.Keys), so even an identifier collision is explicit and checked.

| read | declared kinds it accepts | absent key, `null`, or a value of another JSON type |
|---|---|---|
| `k.int j d`     | amount, count, rate, year, code | `d` (default `0`), `int_absent`, `int_null` |
| `k.nat j d`     | amount, count, rate, year, code | `d` (default `0`), `nat_absent`; a negative number reads as `0` (`nat_neg`) |
| `k.bool j d`    | flag                            | `d` (default `false`), `bool_absent` |
| `k.optBool j`   | flag                            | `none`, `optBool_absent` (absent is kept apart from `false`) |
| `k.str j d`     | text, date, code                | `d` (default `""`), `str_absent` |
| `k.arr j`       | list                            | `#[]`, `arr_absent` |

What the default means is the key's `absent` (TaxKernel.Keys): `zero` (none of the amount), `no` (the condition does
not hold), `empty` (no entries) or `unknown` (date, year, code, any: the law gives no default, so the default the call
passes is the model's own assumption and the call must state it). The plain reads conflate "absent" with "present
and equal to the default" (L062); `k.int? j`, `k.bool? j` and `k.str? j` keep them apart (`none` when absent, null or
of another type), and `int_eq_getD`, `bool_eq_getD`, `str_eq_getD` state that the plain read is exactly the `?` read
with the default filled in.

**What the kind check does and does not establish (L011, audit D 2026-12-11).** The check is independent of the code
only for keys whose kind comes from the input registry's own description of the input (`registered = true` and a
unit other than "inferred from accessor"). For a key whose kind was inferred from the accessor that reads it, or
fixed by reviewer D from the code's real use, the declaration was derived from the reads it checks: there the check
only stops a later edit from reading the key as another kind; it does not show that the first reading was right.
-/


namespace TaxKernel
open Lean

/- L057 (reviewer D14 2026-12-12): a declared key is compared as a key (`k == TaxKernel.K.«wages»`: the declaration,
with its kind), never by the text of its `name`. A rule that asks "is this the wages key" tests the key itself; two
declarations of one JSON name (`«key»`, `«key@kind»`) stay apart. -/
deriving instance DecidableEq for InputKey

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Equal keys have equal names (a key test never picks a key the name test would not). -/
theorem InputKey.name_of_eq {k k' : InputKey} (h : (k == k') = true) : k.name = k'.name := by
  simp at h; rw [h]

/-- Declared kinds a whole-number read may take. -/
def intKinds : List InputKind := [.amount, .count, .rate, .year, .code]
/-- Declared kinds a yes/no read may take. -/
def boolKinds : List InputKind := [.flag]
/-- Declared kinds a string read may take. -/
def strKinds : List InputKind := [.text, .date, .code]
/-- Declared kinds an array read may take. -/
def arrKinds : List InputKind := [.list]
/-- Declared kinds a nested-record read may take (reviewer D2: the US `input` helper reads a key's whole record). -/
def objKinds : List InputKind := [.object]

namespace InputKey

/-- The key as a whole number (half up), or `dflt` when absent, `null` or not a number. -/
@[reducible] def int (k : InputKey) (j : Json) (dflt : Int := 0) (_h : k.kind ∈ intKinds := by decide) : Int :=
  intField j k.name dflt

/-- The key as a whole number `≥ 0`: `int` cut at `0` (a negative number reads as `0`; `nat_neg`). -/
@[reducible] def nat (k : InputKey) (j : Json) (dflt : Nat := 0) (_h : k.kind ∈ intKinds := by decide) : Nat :=
  natField j k.name dflt

/-- The key as a yes/no, or `dflt` when absent, `null` or not a boolean. -/
@[reducible] def bool (k : InputKey) (j : Json) (dflt : Bool := false) (_h : k.kind ∈ boolKinds := by decide) : Bool :=
  boolField j k.name dflt

/-- The key as a yes/no, `none` when absent, `null` or not a boolean. -/
@[reducible] def optBool (k : InputKey) (j : Json) (_h : k.kind ∈ boolKinds := by decide) : Option Bool :=
  Global.optBoolField j k.name

/-- The key as a string, or `dflt` when absent, `null` or not a string. -/
@[reducible] def str (k : InputKey) (j : Json) (dflt : String := "") (_h : k.kind ∈ strKinds := by decide) : String :=
  Global.strField j k.name dflt

/-- The key as an array, `#[]` when absent, `null` or not an array. -/
@[reducible] def arr (k : InputKey) (j : Json) (_h : k.kind ∈ arrKinds := by decide) : Array Json :=
  arrField j k.name

/-- The key as a whole number, `none` when absent, `null` or not a number. -/
def int? (k : InputKey) (j : Json) (_h : k.kind ∈ intKinds := by decide) : Option Int :=
  match j.getObjVal? k.name with
  | .ok (.num n) => some (numToInt n)
  | _ => none

/-- The key as a yes/no, `none` when absent, `null` or not a boolean (the same as `optBool`). -/
def bool? (k : InputKey) (j : Json) (_h : k.kind ∈ boolKinds := by decide) : Option Bool :=
  Global.optBoolField j k.name

/-- The key as a string, `none` when absent, `null` or not a string. -/
def str? (k : InputKey) (j : Json) (_h : k.kind ∈ strKinds := by decide) : Option String :=
  match j.getObjVal? k.name with
  | .ok (.str s) => some s
  | _ => none

/-! ## The reads are the untyped accessors (so rewriting a call changes no output)

The reads are `@[reducible]`: `simp`, `rfl` and `decide` see a kind-checked read as the accessor it is, so proofs
written against `intField` &c. still go through. -/
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem int_eq (k : InputKey) (j : Json) (d : Int) (h : k.kind ∈ intKinds) : k.int j d h = intField j k.name d := rfl
theorem nat_eq (k : InputKey) (j : Json) (d : Nat) (h : k.kind ∈ intKinds) : k.nat j d h = natField j k.name d := rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem bool_eq (k : InputKey) (j : Json) (d : Bool) (h : k.kind ∈ boolKinds) : k.bool j d h = boolField j k.name d := rfl
theorem optBool_eq (k : InputKey) (j : Json) (h : k.kind ∈ boolKinds) :
    k.optBool j h = Global.optBoolField j k.name := rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem str_eq (k : InputKey) (j : Json) (d : String) (h : k.kind ∈ strKinds) :
    k.str j d h = Global.strField j k.name d := rfl
theorem arr_eq (k : InputKey) (j : Json) (h : k.kind ∈ arrKinds) : k.arr j h = arrField j k.name := rfl

/-! ## What an absent key reads as (one lemma per read) -/

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An absent key reads as the default given (`0` unless the call states another). -/
theorem int_absent (k : InputKey) (j : Json) (d : Int) (h : k.kind ∈ intKinds) (e : String)
    (habs : j.getObjVal? k.name = .error e) : k.int j d h = d := by
  simp [int, intField, habs]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An explicit `null` reads as the default too: absent and `null` are not told apart by `int` (L062). -/
theorem int_null (k : InputKey) (j : Json) (d : Int) (h : k.kind ∈ intKinds)
    (hn : j.getObjVal? k.name = .ok .null) : k.int j d h = d := by
  simp [int, intField, hn]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An absent key reads as the default given (`0` unless the call states another). -/
theorem nat_absent (k : InputKey) (j : Json) (d : Nat) (h : k.kind ∈ intKinds) (e : String)
    (habs : j.getObjVal? k.name = .error e) : k.nat j d h = d := by
  simp [nat, natField, intField, habs]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **L063**: a negative number reads as `0` through `nat` (a clamp, not an error); use `int` where a negative value
has a meaning in law (a loss, a refund). -/
theorem nat_neg (k : InputKey) (j : Json) (d : Nat) (h : k.kind ∈ intKinds) (n : JsonNumber)
    (hv : j.getObjVal? k.name = .ok (.num n)) (hneg : numToInt n < 0) : k.nat j d h = 0 := by
  simp only [nat, natField, intField, hv]
  exact Int.toNat_of_nonpos (Int.le_of_lt hneg)

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An absent key reads as `false` (or the default the call states): "the condition does not hold". -/
theorem bool_absent (k : InputKey) (j : Json) (d : Bool) (h : k.kind ∈ boolKinds) (e : String)
    (habs : j.getObjVal? k.name = .error e) : k.bool j d h = d := by
  simp [bool, boolField, habs]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An absent key reads as `none`: `optBool` keeps "not stated" apart from `false`. -/
theorem optBool_absent (k : InputKey) (j : Json) (h : k.kind ∈ boolKinds) (e : String)
    (habs : j.getObjVal? k.name = .error e) : k.optBool j h = none := by
  simp [optBool, Global.optBoolField, habs]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An absent key reads as `""` (or the default the call states), which matches no label. -/
theorem str_absent (k : InputKey) (j : Json) (d : String) (h : k.kind ∈ strKinds) (e : String)
    (habs : j.getObjVal? k.name = .error e) : k.str j d h = d := by
  simp [str, Global.strField, habs]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- An absent key reads as no entries. -/
theorem arr_absent (k : InputKey) (j : Json) (h : k.kind ∈ arrKinds) (e : String)
    (habs : j.getObjVal? k.name = .error e) : k.arr j h = #[] := by
  simp [arr, arrField, habs]

/-! ## The plain reads are the `?` reads with the default filled in (where absent = default, L062) -/
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem int_eq_getD (k : InputKey) (j : Json) (d : Int) (h : k.kind ∈ intKinds) :
    k.int j d h = (k.int? j h).getD d := by
  simp only [int, int?, intField]
  generalize j.getObjVal? k.name = r
  cases r with
  | error e => rfl
  | ok v => cases v <;> rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem bool_eq_getD (k : InputKey) (j : Json) (d : Bool) (h : k.kind ∈ boolKinds) :
    k.bool j d h = (k.bool? j h).getD d := by
  simp only [bool, bool?, boolField, Global.optBoolField]
  generalize j.getObjVal? k.name = r
  cases r with
  | error e => rfl
  | ok v => cases v <;> rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem str_eq_getD (k : InputKey) (j : Json) (d : String) (h : k.kind ∈ strKinds) :
    k.str j d h = (k.str? j h).getD d := by
  simp only [str, str?, Global.strField]
  generalize j.getObjVal? k.name = r
  cases r with
  | error e => rfl
  | ok v => cases v <;> rfl

/-! ## Presence tests and kind-checked writes (reviewer D2, L053)

Most models carried their own copies of four helpers that take the key as a bare string: `has j k` (present and not
`null`), `hasKey`/`hasK` (some copies count an explicit `null` as present), `setI j k v` and `addI j k d`. These
are the same functions on a declared key. A presence test may be asked of a key of any kind; the writes only of a key
declared as a number. -/

/-- The key is present with a value other than `null` (the models' `has`). Any kind. -/
@[reducible] def has (k : InputKey) (j : Json) : Bool :=
  match j.getObjVal? k.name with
  | .ok Json.null => false
  | .ok _ => true
  | .error _ => false

/-- The key is present, `null` included (the copies of `has`/`hasKey` that do not test for `null`). Any kind. -/
@[reducible] def hasEntry (k : InputKey) (j : Json) : Bool :=
  match j.getObjVal? k.name with
  | .ok _ => true
  | .error _ => false

/-- Set the key to a whole number (the models' `setI`). -/
@[reducible] def setInt (k : InputKey) (j : Json) (v : Int) (_h : k.kind ∈ intKinds := by decide) : Json :=
  j.setObjVal! k.name (toJson v)

/-- Add `d` to the key's number, an absent key counting as `0`; unchanged when `d = 0` (the models' `addI`). -/
@[reducible] def addInt (k : InputKey) (j : Json) (d : Int) (_h : k.kind ∈ intKinds := by decide) : Json :=
  if d == 0 then j else j.setObjVal! k.name (toJson (intField j k.name + d))

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A key that `has` reports absent reads as the default (`null` and absent both): the presence test and the read
agree, so `if k.has j then … k.int j … else …` cannot see a value the test denied. -/
theorem int_of_not_has (k : InputKey) (j : Json) (d : Int) (h : k.kind ∈ intKinds) (hk : k.has j = false) :
    k.int j d h = d := by
  simp only [has] at hk
  simp only [int, intField]
  revert hk
  generalize j.getObjVal? k.name = r
  cases r with
  | error e => intro _; rfl
  | ok v => cases v <;> simp
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem bool_of_not_has (k : InputKey) (j : Json) (d : Bool) (h : k.kind ∈ boolKinds) (hk : k.has j = false) :
    k.bool j d h = d := by
  simp only [has] at hk
  simp only [bool, boolField]
  revert hk
  generalize j.getObjVal? k.name = r
  cases r with
  | error e => intro _; rfl
  | ok v => cases v <;> simp

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- `has` is `hasEntry` without an explicit `null`. -/
theorem has_imp_hasEntry (k : InputKey) (j : Json) (hk : k.has j = true) : k.hasEntry j = true := by
  simp only [has] at hk
  simp only [hasEntry]
  revert hk
  generalize j.getObjVal? k.name = r
  cases r with
  | error e => simp
  | ok v => intro _; rfl

end InputKey

/-! ## The kind check rejects what it should (examples, checked at build) -/

-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
/-- A flag key cannot be read as a number, nor a number as a flag. -/
example : InputKind.flag ∉ intKinds := by decide
example : InputKind.amount ∉ boolKinds := by decide
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)
example : InputKind.list ∉ strKinds := by decide
/-- An undecided key (kind `any`) cannot be read by the int, bool, str or arr reads. -/
example : InputKind.any ∉ intKinds ∧ InputKind.any ∉ boolKinds ∧ InputKind.any ∉ strKinds ∧ InputKind.any ∉ arrKinds := by
  decide

end TaxKernel
