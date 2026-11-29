import TaxKernel.Global.Years
import TaxKernel.Global.CrossBorder

/-!
# TaxKernel.Global.LineGuard (2.13.2, 2026-11-22): a line whose year or date cannot be read computes nothing

Until 2.13.1 a line whose `"year"` was present but not a JSON number (`"year": "2028"`), or whose `"date"` (in the line
or `--date`) was not `YYYY-MM-DD`, was answered with the full 2025 rules (KERNEL_REQUESTS b6c): the 1.x `parseCanon`
and `parseGlobal` read the year with `natField j "year" 2025` (a non-number = absent = 2025; `lineWhen` then also ignores
the line's date, because the key is present), `lineDate?` drops a date whose first four characters are not digits
(year 2025), and `lineWhen (some d)` takes the year `(dateYear? d).getD g.year` (2025).

From 2.13.2 every `--global` loop (`yearsLoop`, `periodsLoop`, `headingsLoop`, `annualGainsLoop`) reads each input line
through `guardLine` before the line function sees it (so before `parseGlobal` and the vendored 1.x `parseCanon`):

* no `"year"`, no `"date"`, no `--date`: the line is passed on as it is (the 2025 default; `guardLine_absent`);
* `"year"` (the line's, or its household's): a JSON whole number >= 0 is read as it is; a string of exactly 4 digits
  is that year (the line is passed on with the number); anything else is malformed;
* `"date"` and `--date`: a `YYYY-MM-DD` string naming a calendar day is read as it is; anything else is malformed;
* a malformed line is answered by the 2.0 error line `{"id":…,"error":"malformed <field>: …"}` (the line a bad JSON
  line or a missing id gets: no `taxes`, no `pit`, no `total`), and no model is run (`guardLine_malformed`).

A line read as it is gives exactly the 2.13.1 answer (`guardLine_asIs`); with no year and no date, the 2025 path
(`guardLine_yearsLine_2025`). Without `--global` the exe is the 1.x exe, untouched (`globalMain_legacy`).
-/

namespace TaxKernel.Global
open Lean TaxKernel

def kernelVersionGuard : String := "TaxKernel 2.13.2 (2026-11-22)"

/-- Gregorian leap year. -/
def leapYear (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- The days of month `m` (1-12) in year `y`. -/
def monthDays (y m : Nat) : Nat :=
  if m == 2 then (if leapYear y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- A `YYYY-MM-DD` string naming a calendar day (`dateKey?` and the length of the month). -/
def validDate (s : String) : Bool :=
  match dateKey? s with
  | some n => decide (n % 100 ≤ monthDays (n / 10000) (n / 100 % 100))
  | none => false

/-- A present `"year"` value: `.ok none` = read as it is (a JSON whole number >= 0, which `natField` reads exactly);
`.ok (some y)` = a string of exactly 4 digits, the year `y`; `.error ()` = malformed. -/
def yearValue (v : Json) : Except Unit (Option Nat) :=
  match v with
  | .num n => if 0 ≤ n.mantissa ∧ n.mantissa % (10 : Int) ^ n.exponent = 0 then .ok none else .error ()
  | .str s => if s.length = 4 ∧ s.all Char.isDigit then .ok (some s.toNat!) else .error ()
  | _ => .error ()

/-- The error text: the field, its value as given, what is expected. -/
def malformedMsg (field value want : String) : String :=
  s!"malformed {field}: {value} (expected {want}); nothing computed"

/-- `--date`: a message when it is given and malformed. -/
def lawDateCheck : Option String → Option String
  | some d => if validDate d then none else some (malformedMsg "--date" (Json.str d).compress "YYYY-MM-DD")
  | none => none

/-- The `"year"` of the object `j` (`field` names it): `.ok none` absent or read as it is, `.ok (some y)` a 4-digit
string, `.error` malformed. -/
def yearCheck (field : String) (j : Json) : Except String (Option Nat) :=
  match j.getObjVal? "year" with
  | .error _ => .ok none
  | .ok v =>
    match yearValue v with
    | .ok y => .ok y
    | .error _ => .error (malformedMsg field v.compress "a whole number, or a string of 4 digits")

/-- The line's `"date"`: a message when it is present and malformed. -/
def dateCheck (j : Json) : Option String :=
  match j.getObjVal? "date" with
  | .error _ => none
  | .ok v =>
    match v with
    | .str d => if validDate d then none else some (malformedMsg "\"date\"" v.compress "YYYY-MM-DD")
    | _ => some (malformedMsg "\"date\"" v.compress "YYYY-MM-DD")

/-- The line's household object (`null` when it gives none). -/
def householdOf (j : Json) : Json :=
  match j.getObjVal? "household" with
  | .ok h => h
  | .error _ => Json.null

/-- **The guard on one parsed line**: `.ok none` = read the line as it is, `.ok (some j')` = read it as `j'` (a
4-digit string year written as that number), `.error e` = malformed (the message). `--date` first, then the line's
`"year"`, its household's `"year"`, its `"date"`. -/
def jsonGuard (lawDate : Option String) (j : Json) : Except String (Option Json) :=
  match lawDateCheck lawDate with
  | some e => .error e
  | none =>
    match yearCheck "\"year\"" j with
    | .error e => .error e
    | .ok ty =>
      match yearCheck "\"household.year\"" (householdOf j) with
      | .error e => .error e
      | .ok hy =>
        match dateCheck j with
        | some e => .error e
        | none =>
          match ty, hy with
          | none, none => .ok none
          | _, _ =>
            let j1 := match ty with
              | some y => j.setObjVal! "year" (toJson y)
              | none => j
            .ok (some (match hy with
              | some y => j1.setObjVal! "household" ((householdOf j).setObjVal! "year" (toJson y))
              | none => j1))

/-- 2.22.0, the off switch of input VAT attribution: every company input of the line read as `"mixed"` (the rule before
2.22.0). A line that is not a JSON object with a `"company"` object holding an `"inputs"` array comes back as it is. -/
def mixInputs (t : String) : String :=
  match Json.parse t with
  | .error _ => t
  | .ok j =>
    match j.getObjVal? "company" with
    | .ok c =>
      match c.getObjVal? "inputs" with
      | .ok (.arr xs) =>
        let ys := xs.map fun x => match x with
          | .obj _ => x.setObjVal! "use" (Json.str "mixed")
          | _ => x
        (j.setObjVal! "company" (c.setObjVal! "inputs" (Json.arr ys))).compress
      | _ => t
    | _ => t

/-- 2.22.0: the switch is off when `VAT_INPUT_USE` is `0` or `off`, or the file
exists. -/
def inputUseOff : IO Bool := do
  match ← IO.getEnv "VAT_INPUT_USE" with
  | some v => if v == "0" || v == "off" then return true
  | none => pure ()
  match ← IO.getEnv "HOME" with
  | some h => System.FilePath.pathExists (System.FilePath.mk h / "cmp20/global/household/TOOLING/VAT_INPUT_USE_OFF")
  | none => return false

/-- 2.22.0: the line every `--global` loop hands on. A line with no `"use"` key is the same string, whatever the switch;
with the switch off, a line with one has every company input read as `"mixed"` (`mixInputs`). -/
def inputUseLine (t : String) : IO String := do
  if (t.splitOn "\"use\"").length ≤ 1 then return t
  if (← inputUseOff) then return mixInputs t
  return t

/-- The id of a line as the 2.0 error lines give it. -/
def lineId (j : Json) : String :=
  match j.getObjVal? "id" with
  | .ok (.str s) => s
  | _ => ""

/-- One input line: `.ok` the line to answer (the same string when it is read as it is), `.error` its error line. A
line that is not JSON is passed on (the line function gives its 2.0 `bad JSON` error line). -/
def lineGuard (lawDate : Option String) (t : String) : Except String String :=
  match Json.parse t with
  | .error _ => .ok t
  | .ok j =>
    match jsonGuard lawDate j with
    | .ok none => .ok t
    | .ok (some j') => .ok j'.compress
    | .error e => .error (errorLine (lineId j) e)

/-- **The 2.13.2 line**: the line function `f` (`yearsLine`, `periodsLine`, `headingsLine`, `annualGainsLine` with the
loop's `--date`) on a readable line, the error line on a malformed one. -/
def guardLine (lawDate : Option String) (f : String → String) (t : String) : String :=
  match lineGuard lawDate t with
  | .ok t' => CrossBorder.apply f t'  -- 2.21.0: the shared cross-border rules
  | .error e => e

/-! ### A readable line is answered as in 2.13.1 -/

/-- A line whose year, household year and date are absent. -/
def NoYearNoDate (t : String) : Prop :=
  ∀ j, Json.parse t = .ok j → (j.getObjVal? "year").toOption = none ∧
    ((householdOf j).getObjVal? "year").toOption = none ∧ (j.getObjVal? "date").toOption = none

/-- Every field read as it is: `jsonGuard` passes the line on unchanged. -/
theorem jsonGuard_asIs (l : Option String) (j : Json) (hl : lawDateCheck l = none)
    (hy : yearCheck "\"year\"" j = .ok none) (hh : yearCheck "\"household.year\"" (householdOf j) = .ok none)
    (hd : dateCheck j = none) : jsonGuard l j = .ok none := by
  unfold jsonGuard
  simp only [hl, hy, hh, hd]

/-- **No year, no household year, no date, no `--date`: the line is passed on unchanged.** -/
theorem jsonGuard_absent (j : Json) (hy : (j.getObjVal? "year").toOption = none)
    (hh : ((householdOf j).getObjVal? "year").toOption = none) (hd : (j.getObjVal? "date").toOption = none) :
    jsonGuard none j = .ok none := by
  apply jsonGuard_asIs none j rfl
  · unfold yearCheck
    cases h : j.getObjVal? "year" with
    | error e => rfl
    | ok v => rw [h] at hy; simp [Except.toOption] at hy
  · unfold yearCheck
    cases h : (householdOf j).getObjVal? "year" with
    | error e => rfl
    | ok v => rw [h] at hh; simp [Except.toOption] at hh
  · unfold dateCheck
    cases h : j.getObjVal? "date" with
    | error e => rfl
    | ok v => rw [h] at hd; simp [Except.toOption] at hd

/-- A line read as it is reaches the line function as the same string. -/
theorem lineGuard_asIs (l : Option String) (t : String)
    (h : ∀ j, Json.parse t = .ok j → jsonGuard l j = .ok none) : lineGuard l t = .ok t := by
  unfold lineGuard
  cases hp : Json.parse t with
  | error e => rfl
  | ok j => simp only [h j hp]

/-- **2.13.2 = 2.13.1 on every line read as it is**: the loop prints `f t`, the 2.13.1 line, byte for byte. -/
theorem guardLine_asIs (l : Option String) (f : String → String) (t : String)
    (h : ∀ j, Json.parse t = .ok j → jsonGuard l j = .ok none) : guardLine l f t = CrossBorder.apply f t := by
  unfold guardLine; rw [lineGuard_asIs l t h]

/-- **An absent year and date (no `--date`) is answered exactly as in 2.13.1**, by every line function. -/
theorem guardLine_absent (f : String → String) (t : String) (h : NoYearNoDate t) :
    guardLine none f t = CrossBorder.apply f t :=
  guardLine_asIs none f t fun j hp => (h j hp).elim fun a bc => bc.elim fun b c => jsonGuard_absent j a b c

/-- **The 2025 byte-identity**: a 2025 line with no year and no date is the 2.9.0 (= 2.13.1) line of the 2025 model. -/
theorem guardLine_yearsLine_2025 (base m : GlobalModel) (ms : YearModels) (args : List String) (t : String)
    (h : ms 2025 = some m) (h25 : Line2025 t) (ha : NoYearNoDate t) :
    guardLine none (yearsLine base ms args none) t =
      CrossBorder.applyWith (yearsLine base ms args none) (globalLineV29 m args t) t := by
  rw [guardLine_absent _ t ha]; unfold CrossBorder.apply; rw [yearsLine_2025 base m ms args t h h25]

/-- ... and so for every 2.0-2.9 model (`globalMain`). -/
theorem guardLine_globalLine_2025 (m : GlobalModel) (args : List String) (t : String) (h25 : Line2025 t)
    (ha : NoYearNoDate t) : guardLine none (globalLine m args) t =
      CrossBorder.applyWith (globalLine m args) (globalLineV29 m args t) t := by
  rw [guardLine_absent _ t ha]; unfold CrossBorder.apply; rw [globalLine_2025 m args t h25]

/-! ### A malformed line computes nothing -/

/-- The 2.0 error object (`errorLine id e` is its compressed text). -/
def errorObj (id e : String) : Json := Json.mkObj [("id", Json.str id), ("error", Json.str e)]

theorem errorLine_obj (id e : String) : errorLine id e = (errorObj id e).compress := rfl

/-- The error line has no charges (`taxes`), no `pit`, no `total`. -/
theorem errorObj_nothing (id e : String) :
    ((errorObj id e).getObjVal? "taxes").toOption = none ∧ ((errorObj id e).getObjVal? "pit").toOption = none ∧
    ((errorObj id e).getObjVal? "total").toOption = none := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- A malformed line's answer is its error line ... -/
theorem guardLine_error (l : Option String) (f : String → String) (t e : String) (h : lineGuard l t = .error e) :
    guardLine l f t = e := by
  unfold guardLine; rw [h]

/-- ... the same whatever the line function: no model of any year is run. -/
theorem guardLine_model_free (l : Option String) (f f' : String → String) (t e : String)
    (h : lineGuard l t = .error e) : guardLine l f t = guardLine l f' t := by
  rw [guardLine_error l f t e h, guardLine_error l f' t e h]

/-- A guard error is a 2.0 error line. -/
theorem lineGuard_errorLine (l : Option String) (t e : String) (h : lineGuard l t = .error e) :
    ∃ id msg, e = errorLine id msg := by
  unfold lineGuard at h
  cases hp : Json.parse t with
  | error x => rw [hp] at h; cases h
  | ok j =>
    rw [hp] at h
    cases hg : jsonGuard l j with
    | ok o => cases o <;> simp [hg] at h
    | error m => simp only [hg, Except.error.injEq] at h; exact ⟨_, _, h.symm⟩

/-- A malformed `--date` makes every line malformed. -/
theorem jsonGuard_badLawDate (d : String) (j : Json) (h : validDate d = false) :
    ∃ e, jsonGuard (some d) j = .error e :=
  ⟨malformedMsg "--date" (Json.str d).compress "YYYY-MM-DD", by simp [jsonGuard, lawDateCheck, h]⟩

/-- A present `"year"` that is neither a whole number nor 4 digits makes the line malformed. -/
theorem jsonGuard_badYear (l : Option String) (j v : Json) (hv : j.getObjVal? "year" = .ok v)
    (hb : yearValue v = .error ()) : ∃ e, jsonGuard l j = .error e := by
  unfold jsonGuard
  cases hl : lawDateCheck l with
  | some e => exact ⟨e, rfl⟩
  | none =>
    exact ⟨malformedMsg "\"year\"" v.compress "a whole number, or a string of 4 digits", by simp [yearCheck, hv, hb]⟩

/-- So does such a household `"year"`. -/
theorem jsonGuard_badHouseholdYear (l : Option String) (j v : Json) (hv : (householdOf j).getObjVal? "year" = .ok v)
    (hb : yearValue v = .error ()) : ∃ e, jsonGuard l j = .error e := by
  unfold jsonGuard
  cases hl : lawDateCheck l with
  | some e => exact ⟨e, rfl⟩
  | none =>
    cases hy : yearCheck "\"year\"" j with
    | error e => exact ⟨e, rfl⟩
    | ok ty => exact ⟨malformedMsg "\"household.year\"" v.compress "a whole number, or a string of 4 digits",
        by simp [yearCheck, hv, hb]⟩

/-- And a present `"date"` that is not a `YYYY-MM-DD` day. -/
theorem jsonGuard_badDate (l : Option String) (j : Json) (m : String) (hd : dateCheck j = some m) :
    ∃ e, jsonGuard l j = .error e := by
  unfold jsonGuard
  cases hl : lawDateCheck l with
  | some e => exact ⟨e, rfl⟩
  | none =>
    cases hy : yearCheck "\"year\"" j with
    | error e => exact ⟨e, rfl⟩
    | ok ty =>
      cases hh : yearCheck "\"household.year\"" (householdOf j) with
      | error e => exact ⟨e, rfl⟩
      | ok hy => exact ⟨m, by simp [hd]⟩

/-- **A malformed year or date yields no charges**: the answer is an error line with no `taxes` and no `pit`,
whatever the model (`guardLine_model_free`). -/
theorem guardLine_malformed (l : Option String) (f : String → String) (t : String) (j : Json)
    (hp : Json.parse t = .ok j) (hm : ∃ e, jsonGuard l j = .error e) :
    ∃ id msg, guardLine l f t = errorLine id msg ∧ ((errorObj id msg).getObjVal? "taxes").toOption = none ∧
      ((errorObj id msg).getObjVal? "pit").toOption = none := by
  obtain ⟨e, he⟩ := hm
  have hl : lineGuard l t = .error (errorLine (lineId j) e) := by
    unfold lineGuard; rw [hp]; simp only [he]
  exact ⟨lineId j, e, guardLine_error l f t _ hl, (errorObj_nothing _ _).1, (errorObj_nothing _ _).2.1⟩

/-- A `"year"` that is `null`, `true`/`false`, an array or an object is malformed (strings and numbers: `yearValue`;
the `#guard`s "2.13.2" in examples/Global2.lean). -/
theorem yearValue_other (v : Json) (h : ∀ s, v ≠ .str s) (h' : ∀ n, v ≠ .num n) : yearValue v = .error () := by
  cases v with
  | str s => exact absurd rfl (h s)
  | num n => exact absurd rfl (h' n)
  | _ => rfl

end TaxKernel.Global
