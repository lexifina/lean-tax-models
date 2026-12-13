import TaxKernel.Global.Years
import TaxKernel.Global.CrossBorder
import TaxKernel.Global.DayText
import TaxKernel.Global.VehicleKind
import TaxKernel.Keys
import Std.Data.HashSet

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
  match j.getObjVal? TaxKernel.K.«year».name with
  | .error _ => .ok none
  | .ok v =>
    match yearValue v with
    | .ok y => .ok y
    | .error _ => .error (malformedMsg field v.compress TaxKernel.K.«a whole number, or a string of 4 digits».name)

/-- The line's `"date"`: a message when it is present and malformed. -/
def dateCheck (j : Json) : Option String :=
  match j.getObjVal? TaxKernel.K.«date».name with
  | .error _ => none
  | .ok v =>
    match v with
    | .str d => if validDate d then none else some (malformedMsg "\"date\"" v.compress "YYYY-MM-DD")
    | _ => some (malformedMsg "\"date\"" v.compress "YYYY-MM-DD")

/-- The line's household object (`null` when it gives none). -/
def householdOf (j : Json) : Json :=
  match j.getObjVal? TaxKernel.K.«household».name with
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
              | some y => j.setObjVal! TaxKernel.K.«year».name (toJson y)
              | none => j
            .ok (some (match hy with
              | some y => j1.setObjVal! TaxKernel.K.«household».name ((householdOf j).setObjVal! TaxKernel.K.«year».name (toJson y))
              | none => j1))

/-- 2.22.0, the off switch of input VAT attribution: every company input of the line read as `"mixed"` (the rule before
2.22.0). A line that is not a JSON object with a `"company"` object holding an `"inputs"` array comes back as it is. -/
def mixInputs (t : String) : String :=
  match Json.parse t with
  | .error _ => t
  | .ok j =>
    match j.getObjVal? TaxKernel.K.«company».name with
    | .ok c =>
      match c.getObjVal? TaxKernel.K.«inputs».name with
      | .ok (.arr xs) =>
        let ys := xs.map fun x => match x with
          | .obj _ => x.setObjVal! TaxKernel.K.«use».name (Json.str "mixed")
          | _ => x
        (j.setObjVal! TaxKernel.K.«company».name (c.setObjVal! TaxKernel.K.«inputs».name (Json.arr ys))).compress
      | _ => t
    | _ => t

/-- 2.22.0: the switch is off when `VAT_INPUT_USE` is `0` or `off`, or the file
`$HOME/cmp20/global/household/TOOLING/VAT_INPUT_USE_OFF` exists. -/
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
  match j.getObjVal? TaxKernel.K.«id».name with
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

/-- `guardLine` with the cross-border off switch given (`CrossBorder.applyOn`): what the kernel's loops print. -/
def guardLineOn (on : Bool) (lawDate : Option String) (f : String → String) (t : String) : String :=
  match lineGuard lawDate t with
  | .ok t' => CrossBorder.applyOn on f t'
  | .error e => e
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem guardLineOn_true (l : Option String) (f : String → String) (t : String) :
    guardLineOn true l f t = guardLine l f t := rfl

/-! ### Unknown inputs (2.24.0, 2026-12-11, a reviewer: L016, L059)

Until 2.23 a key of the input line that no model reads was ignored without a word, so a misspelt or misplaced input
(`"selfemployment"`, `"dividend"` for `"dividends"`) silently read as absent (0, false, no entries). From 2.24.0 every
object line a `--global` loop prints carries `"unknownInputs"`: the keys of the input line, at any depth, that no
declaration in `TaxKernel.Keys` knows (sorted, each once; `[]` when there are none). The answer itself is unchanged:
the field only reports. A key that some other country's model reads is declared, so it is not listed here even if
this country ignores it. -/

/-- The declared key names (`TaxKernel.declaredKeyNames`, one per line) as a set. -/
def declaredKeySet : Std.HashSet String :=
  Std.HashSet.ofList (TaxKernel.declaredKeyNames.splitOn "\n")

/-- Every object key of `j` down to depth `n` (keys of objects inside arrays included). -/
def jsonKeys : Nat → Json → List String
  | 0, _ => []
  | n + 1, .obj kvs => kvs.foldl (fun acc k v => acc ++ (k :: jsonKeys n v)) []
  | n + 1, .arr a => a.toList.flatMap (jsonKeys n)
  | _ + 1, _ => []

/-- The keys of the input line that no declaration knows, sorted, each once (`[]` for a line that is not JSON). -/
def unknownInputs (input : String) : List String :=
  match Json.parse input with
  | .ok j => ((jsonKeys 64 j).filter (fun k => !declaredKeySet.contains k)).eraseDups.mergeSort (· ≤ ·)
  | .error _ => []

/-- The printed line with `"unknownInputs"` added when it is a JSON object; any other line is printed as it is (the
2.24.0 `withUnknownInputs`; reviewer D7 2026-12-12: renamed, `withUnknownInputs` below also adds `"assumedInputs"`). -/
def withUnknownInputsOnly (input out : String) : String :=
  match Json.parse out with
  | .ok j@(.obj _) => (j.setObjVal! "unknownInputs" (Json.arr ((unknownInputs input).map Json.str).toArray)).compress
  | _ => out

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A declared key is never listed. -/
theorem unknownInputs_not_declared (input k : String) (h : k ∈ unknownInputs input) :
    declaredKeySet.contains k = false := by
  unfold unknownInputs at h
  split at h
  · have h1 := List.mem_eraseDups.mp (List.mem_mergeSort.mp h)
    simpa using (List.mem_filter.mp h1).2
  · simp at h

/-! ### Assumed and out-of-range household inputs (2026-12-12, reviewer D4: L018, L012)

The kernel's household reader fills an absent or unreadable input with a modelling assumption (`parseAdult`,
`parseCanon`, `parseGlobal`): an adult's `"age"` that is absent or not a number reads as 40, a child's as 0, a negative
age as 0 (`InputKey.nat`; a model that re-reads the line with its own reader may read it otherwise, JP keeps a negative age);
a line with no `"year"` (its own or its household's) and no `"date"` is a 2025 line. Until
now none of this showed in the answer, so a missing age could not be told from a stated 40 (L018: the failure was
unreachable). Every object line a `--global` loop prints now carries `"assumedInputs"` when the input line has such an
input: one note per input, naming its path and the value read. The same list names an age above `maxAge` (L012: the
age is constrained by a plausibility bound; such a line is computed as given and reported). The answer itself is
unchanged, and a line with its year and every age in 0..`maxAge` gets no `"assumedInputs"` key
(`withAssumedInputs_none`). -/

/-- The highest age read without a note (L012): a stated age above it is computed as given and reported. -/
def maxAge : Nat := 130

/-- The note for the `"age"` of the person object `p` at `path`, which the reader reads with default `dflt`
(`none`: read as given, a whole number in 0..`maxAge`). -/
def ageNote (path : String) (dflt : Nat) (p : Json) : Option String :=
  match p.getObjVal? TaxKernel.K.«age».name with
  | .error _ => some s!"{path}.age absent: read as {dflt}"
  | .ok (.num n) =>
    if numToInt n < 0 then some s!"{path}.age {(Json.num n).compress} is negative, not an age: the household reader reads 0"
    else if maxAge < (numToInt n).toNat then some s!"{path}.age {(Json.num n).compress} is above {maxAge}: computed as given"
    else none
  | .ok v => some s!"{path}.age {v.compress} is not a number: read as {dflt}"

/-- **An input date that is not a calendar day** (reviewer D7 2026-12-12; audit RG2 regression DATE-STRICT): the note for
the date text `t` at `path`, or `none` when `t` is empty or a day (`CalDay.ofText?`: `YYYY-MM-DD`, or with a one-digit
month or day). Such a date (`2026-02-29`, `2026-13-01`, `01.10.2026`) is read as no date (`DateIn.bad`): rules that date
the line treat it as undated, as a line without `"date"` (`DateIn.bad_reported`: the reader's `bad` always has its note). -/
def dateNote (path t : String) : Option String :=
  if t = "" then none
  else if (CalDay.ofText? t).isSome then none
  else some s!"{path} \"{t}\" is not a calendar day: read as no date (the line is undated)"

/-- The notes for the consumption lines of `j` whose date (their own `"date"`, else the line's `"date"`, as
`consumptionX` reads it) is not a calendar day: one per line with its own date, one for the line's `"date"`. -/
def consumptionDateNotes (j : Json) : List String :=
  let top := TaxKernel.K.«date».str j ""
  let lines := (TaxKernel.K.«consumption».arr j).toList.zipIdx
  let own := lines.filterMap fun (c, i) =>
    match c.getObjVal? TaxKernel.K.«date».name with
    | .ok _ => dateNote s!"consumption[{i}].date" (TaxKernel.K.«date».str c top)
    | .error _ => none
  let usesTop := lines.any fun (c, _) => (c.getObjVal? TaxKernel.K.«date».name).toOption.isNone
  own ++ (if usesTop then (dateNote "date (of the consumption lines without their own)" top).toList else [])

/-- L057 (reviewer D9 2026-12-12): the vehicles of the line whose kind (as `Vehicle.ofJson` reads it: an asset's
`"vehicleKind"`, a company vehicle's `"vehicleKind"` else `"kind"`, default `"car"`) is not a declared `VehicleKind`. -/
def vehicleKindNotes (j : Json) : List String :=
  let assets := (TaxKernel.K.«assets».arr j).toList.zipIdx.filterMap fun (a, i) =>
    if TaxKernel.K.«kind».str a == "vehicle" then
      VehicleKind.note s!"assets[{i}].vehicleKind" (TaxKernel.K.«vehicleKind».str a (strField a "vehicleKind" "car"))
    else none
  let co := match j.getObjVal? TaxKernel.K.«company».name with | .ok c => c | .error _ => Json.null
  let fleet := (TaxKernel.K.«vehicles».arr co).toList.zipIdx.filterMap fun (v, i) =>
    VehicleKind.note s!"company.vehicles[{i}].kind" (TaxKernel.K.«vehicleKind».str v (strField v "kind" "car"))
  assets ++ fleet

/-- The household inputs of the line `j` that the reader fills with an assumption, or that are out of range (module
doc): the year first, then each adult, then each child. A value that is not a JSON object has none. -/
def assumedInputs (j : Json) : List String :=
  match j with
  | .obj _ =>
    let hj := j.getObjVal? TaxKernel.K.«household».name
    let h := match hj with | .ok h => h | .error _ => j
    let pre := if hj.isOk then "household." else ""
    let yearNote :=
      if (j.getObjVal? TaxKernel.K.«year».name).isOk || (h.getObjVal? TaxKernel.K.«year».name).isOk
          || (j.getObjVal? TaxKernel.K.«date».name).isOk then []
      else ["year absent (no \"year\", no household \"year\", no \"date\"): read as 2025 unless --date is given"]
    let adults := (TaxKernel.K.«adults».arr h).toList.zipIdx.filterMap fun (a, i) => ageNote s!"{pre}adults[{i}]" 40 a
    let kids := (TaxKernel.K.«children».arr h).toList.zipIdx.filterMap fun (c, i) => ageNote s!"{pre}children[{i}]" 0 c
    yearNote ++ adults ++ kids ++ consumptionDateNotes j ++ vehicleKindNotes j
  | _ => []

/-- L057 (reviewer D10 2026-12-12): the `"assumedInputs"` the printed object already carries (the model's own
`inputNotes`, `OutGlobal.toJson`), as strings. -/
def printedAssumed (o : Json) : List String :=
  match o.getObjVal? "assumedInputs" with
  | .ok (.arr a) => a.toList.filterMap fun x => match x with | .str s => some s | _ => none
  | _ => []

/-- The printed line with `"assumedInputs"` added when the input line has any (`assumedInputs`) and the printed line
is a JSON object; otherwise the printed line as it is. L057 (reviewer D10): the notes the model printed itself (values
outside its declared vocabularies) are kept after the kernel's, not overwritten. -/
def withAssumedInputs (input out : String) : String :=
  match Json.parse input with
  | .error _ => out
  | .ok j =>
    match assumedInputs j with
    | [] => out
    | ns =>
      match Json.parse out with
      | .ok o@(.obj _) =>
        (o.setObjVal! "assumedInputs" (Json.arr ((ns ++ (printedAssumed o).filter (fun x => !ns.contains x)).map Json.str).toArray)).compress
      | _ => out

/-- **The report fields of a printed line** (reviewer D7 2026-12-12): `"unknownInputs"` (`withUnknownInputsOnly`) and, when
the input line has any, `"assumedInputs"` (`withAssumedInputs`). About twenty countries print their `--global` lines
with their own loop (`*Run.lean`, `Main.lean`) that calls this function and not `loopOutput`, so until now their lines
carried no `"assumedInputs"` (audit RG2: 7 of 20 models), and an input date that is not a day went unreported there. On
a line `loopOutput` prints, the outer `withAssumedInputs` sets the same list again, so its output is unchanged. -/
def withUnknownInputs (input out : String) : String := withAssumedInputs input (withUnknownInputsOnly input out)

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- An absent age always gets its note, naming the default the reader uses. -/
theorem ageNote_absent (path : String) (dflt : Nat) (p : Json) (e : String)
    (h : p.getObjVal? TaxKernel.K.«age».name = .error e) :
    ageNote path dflt p = some s!"{path}.age absent: read as {dflt}" := by
  simp [ageNote, h]

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **L018: an absent adult age is read as 40 and reported.** The reader's default (`parseAdult`) and the note
(`ageNote`, with the same default) for the same object: the failure is no longer silent. -/
theorem absent_adult_age_reported (a : Json) (path : String) (e : String)
    (h : a.getObjVal? TaxKernel.K.«age».name = .error e) :
    (parseAdult a).age = 40 ∧ ageNote path 40 a = some s!"{path}.age absent: read as {(40 : Nat)}" :=
  ⟨by simp [parseAdult, InputKey.nat, natField, intField, h], ageNote_absent path 40 a e h⟩

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **L018: an absent child age is read as 0 and reported** (the child reader of `parseCanon` and `ageNote`). -/
theorem absent_child_age_reported (c : Json) (path : String) (e : String)
    (h : c.getObjVal? TaxKernel.K.«age».name = .error e) :
    TaxKernel.K.«age».nat c = 0 ∧ ageNote path 0 c = some s!"{path}.age absent: read as {(0 : Nat)}" :=
  ⟨by simp [InputKey.nat, natField, intField, h], ageNote_absent path 0 c e h⟩

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- **L012: an age above `maxAge` is reported** (it is still computed as given). -/
theorem age_above_max_reported (p : Json) (path : String) (n : JsonNumber) (dflt : Nat)
    (h : p.getObjVal? TaxKernel.K.«age».name = .ok (.num n)) (hn : 0 ≤ numToInt n) (hm : maxAge < (numToInt n).toNat) :
    (ageNote path dflt p).isSome := by
  simp [ageNote, h, Int.not_lt.mpr hn, hm]

-- provenance: property (a property of the reader for all inputs; not a check of the law's figures)
/-- A line without assumed inputs is printed exactly as before. -/
theorem withAssumedInputs_none (input out : String) (h : ∀ j, Json.parse input = .ok j → assumedInputs j = []) :
    withAssumedInputs input out = out := by
  unfold withAssumedInputs
  split
  · rfl
  · rename_i j hj
    simp [h j hj]

-- provenance: regression (fixed example lines; the expected notes are the reader's own output)
#guard assumedInputs (Json.parse "{\"id\":\"a\",\"year\":2026,\"household\":{\"adults\":[{\"wages\":1},{\"age\":200}],\"children\":[{},{\"age\":-2}]}}").toOption.get! ==
  ["household.adults[0].age absent: read as 40", "household.adults[1].age 200 is above 130: computed as given",
   "household.children[0].age absent: read as 0", "household.children[1].age -2 is negative, not an age: the household reader reads 0"]
#guard assumedInputs (Json.parse "{\"id\":\"a\",\"adults\":[{\"age\":\"40\"}]}").toOption.get! ==
  ["year absent (no \"year\", no household \"year\", no \"date\"): read as 2025 unless --date is given",
   "adults[0].age \"40\" is not a number: read as 40"]
#guard assumedInputs (Json.parse "{\"id\":\"a\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}],\"children\":[{\"age\":4}]}}").toOption.get! == []
-- provenance: regression (fixed example lines, reviewer D7: a consumption date that is not a day is named; a day, padded or
-- not, is not)
#guard assumedInputs (Json.parse "{\"id\":\"a\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1,\"date\":\"2026-02-29\"},{\"good\":\"petrol\",\"amount\":1,\"date\":\"2026-9-30\"},{\"good\":\"other\",\"amount\":1,\"date\":\"2026-10-01\"}]}").toOption.get! ==
  ["consumption[0].date \"2026-02-29\" is not a calendar day: read as no date (the line is undated)"]
#guard assumedInputs (Json.parse "{\"id\":\"a\",\"year\":2026,\"date\":\"2026-13-01\",\"household\":{\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"beer\",\"amount\":1},{\"good\":\"other\",\"amount\":1}]}").toOption.get! ==
  ["date (of the consumption lines without their own) \"2026-13-01\" is not a calendar day: read as no date (the line is undated)"]

/-! ### Declared aliases (2.25.0, 2026-12-11, a reviewer: L051)

Two spellings of one concept on one record (`hsaContribution` / `hsaContributions`, `GBq` / `gbq`, ...) are declared
once as `(alias, canonical)` in `TaxKernel.keyAliases`. Before any model sees a line, every object of the line that has
an alias key and not its canonical key gets the canonical key with the alias's value (the alias key is dropped); a line
without alias keys is passed on as the same string (`aliasLine_none`). Models read the canonical key only, so a value
is never read twice under two spellings, and an input written with either spelling gives the same answer. -/

/-- Some object of `j` (down to depth `n`) has a declared alias key. -/
def hasAliasKey : Nat → Json → Bool
  | 0, _ => false
  | n + 1, .obj kvs => kvs.foldl (fun acc k v => acc || (TaxKernel.keyAliases.any (·.1 == k)) || hasAliasKey n v) false
  | n + 1, .arr a => a.toList.any (hasAliasKey n)
  | _ + 1, _ => false

/-- One object with its aliases read as their canonical keys (a canonical key already present wins). -/
def canonObj (o : Json) : Json :=
  TaxKernel.keyAliases.foldl (fun o (a, c) =>
    match o.getObjVal? a, o.getObjVal? c with
    | .ok v, .error _ => match o with
      | .obj kvs => Json.mkObj (kvs.foldl (fun acc k w => if k == a then acc else (k, w) :: acc) [(c, v)])
      | _ => o
    | _, _ => o) o

/-- Every object of `j` (down to depth `n`) with its aliases read as their canonical keys. -/
def canonAliases : Nat → Json → Json
  | 0, j => j
  | n + 1, .obj kvs => canonObj (Json.mkObj (kvs.foldl (fun acc k v => (k, canonAliases n v) :: acc) []))
  | n + 1, .arr a => Json.arr (a.map (canonAliases n))
  | _ + 1, j => j

/-- The line the models see: the same string unless it has an alias key, then the line with aliases read as their
canonical keys. -/
def aliasLine (t : String) : String :=
  match Json.parse t with
  | .ok j => if hasAliasKey 64 j then (canonAliases 64 j).compress else t
  | .error _ => t

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line with no alias key reaches the models unchanged. -/
theorem aliasLine_none (t : String) (j : Json) (hp : Json.parse t = .ok j) (h : hasAliasKey 64 j = false) :
    aliasLine t = t := by
  simp [aliasLine, hp, h]

/-- 2.25.0: what a `--global` loop prints for the input line `t`, given the line function `answer` (the guarded line
function after `inputUseLine`): the answer on the line with aliases read as canonical keys (`aliasLine`), with
`"unknownInputs"` of the line as given (`withUnknownInputs`), and `"assumedInputs"` when the line has any
(`withAssumedInputs`, reviewer D4 2026-12-12). A country's own loop should print `loopOutput t answer`. -/
def loopOutput (t : String) (answer : String → IO String) : IO String := do
  return withAssumedInputs t (withUnknownInputs t (← answer (aliasLine t)))  -- D4 2026-12-12: assumedInputs (L018)

/-- At most this many lines are read by one `--global` loop (the fuel that makes `lineLoop` total; 10^18 lines, far
beyond any input). -/
def loopFuel : Nat := 1000000000000000000

/-- **The `--global` loop** (2.23, trust audit 2026-12-11; was five `partial def`s): read `h` line by line until the
end of the input (an empty read) or `fuel` lines, and print `guardLineOn on lawDate f` of each line that is not
blank, after `aliasLine` (2.25.0) and `inputUseLine`, with `"unknownInputs"` added (`loopOutput`, 2.24.0). Structural recursion on `fuel`, so the kernel knows what the loop is. -/
def lineLoop (on : Bool) (lawDate : Option String) (f : String → String) (h o : IO.FS.Stream) : Nat → IO Unit
  | 0 => pure ()
  | fuel + 1 => do
    let line ← h.getLine
    if line.isEmpty then return
    let t := line.trimAscii.toString
    if !t.isEmpty then
      o.putStrLn (← loopOutput t (fun t => do return guardLineOn on lawDate f (← inputUseLine t)))  -- 2.13.2: LineGuard; 2.22.0: input use switch; 2.24.0: unknownInputs; 2.25.0: aliases
    lineLoop on lawDate f h o fuel

/-! ### A readable line is answered as in 2.13.1 -/

/-- A line whose year, household year and date are absent. -/
def NoYearNoDate (t : String) : Prop :=
  ∀ j, Json.parse t = .ok j → (j.getObjVal? TaxKernel.K.«year».name).toOption = none ∧
    ((householdOf j).getObjVal? TaxKernel.K.«year».name).toOption = none ∧ (j.getObjVal? TaxKernel.K.«date».name).toOption = none

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Every field read as it is: `jsonGuard` passes the line on unchanged. -/
theorem jsonGuard_asIs (l : Option String) (j : Json) (hl : lawDateCheck l = none)
    (hy : yearCheck "\"year\"" j = .ok none) (hh : yearCheck "\"household.year\"" (householdOf j) = .ok none)
    (hd : dateCheck j = none) : jsonGuard l j = .ok none := by
  unfold jsonGuard
  simp only [hl, hy, hh, hd]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **No year, no household year, no date, no `--date`: the line is passed on unchanged.** -/
theorem jsonGuard_absent (j : Json) (hy : (j.getObjVal? TaxKernel.K.«year».name).toOption = none)
    (hh : ((householdOf j).getObjVal? TaxKernel.K.«year».name).toOption = none) (hd : (j.getObjVal? TaxKernel.K.«date».name).toOption = none) :
    jsonGuard none j = .ok none := by
  apply jsonGuard_asIs none j rfl
  · unfold yearCheck
    cases h : j.getObjVal? TaxKernel.K.«year».name with
    | error e => rfl
    | ok v => rw [h] at hy; simp [Except.toOption] at hy
  · unfold yearCheck
    cases h : (householdOf j).getObjVal? TaxKernel.K.«year».name with
    | error e => rfl
    | ok v => rw [h] at hh; simp [Except.toOption] at hh
  · unfold dateCheck
    cases h : j.getObjVal? TaxKernel.K.«date».name with
    | error e => rfl
    | ok v => rw [h] at hd; simp [Except.toOption] at hd

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A line read as it is reaches the line function as the same string. -/
theorem lineGuard_asIs (l : Option String) (t : String)
    (h : ∀ j, Json.parse t = .ok j → jsonGuard l j = .ok none) : lineGuard l t = .ok t := by
  unfold lineGuard
  cases hp : Json.parse t with
  | error e => rfl
  | ok j => simp only [h j hp]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **2.13.2 = 2.13.1 on every line read as it is**: the loop prints `f t`, the 2.13.1 line, byte for byte. -/
theorem guardLine_asIs (l : Option String) (f : String → String) (t : String)
    (h : ∀ j, Json.parse t = .ok j → jsonGuard l j = .ok none) : guardLine l f t = CrossBorder.apply f t := by
  unfold guardLine; rw [lineGuard_asIs l t h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **The off switch**: with the cross-border rules off, a line read as it is gets the line function's answer. -/
theorem guardLineOn_off_asIs (l : Option String) (f : String → String) (t : String)
    (h : ∀ j, Json.parse t = .ok j → jsonGuard l j = .ok none) : guardLineOn false l f t = f t := by
  unfold guardLineOn; rw [lineGuard_asIs l t h]
  exact CrossBorder.applyWithOn_off f (f t) t

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **An absent year and date (no `--date`) is answered exactly as in 2.13.1**, by every line function. -/
theorem guardLine_absent (f : String → String) (t : String) (h : NoYearNoDate t) :
    guardLine none f t = CrossBorder.apply f t :=
  guardLine_asIs none f t fun j hp => (h j hp).elim fun a bc => bc.elim fun b c => jsonGuard_absent j a b c

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **The 2025 byte-identity**: a 2025 line with no year and no date is the 2.9.0 (= 2.13.1) line of the 2025 model. -/
theorem guardLine_yearsLine_2025 (base m : GlobalModel) (ms : YearModels) (args : List String) (t : String)
    (h : ms 2025 = some m) (h25 : Line2025 t) (ha : NoYearNoDate t) :
    guardLine none (yearsLine base ms args none) t =
      CrossBorder.applyWith (yearsLine base ms args none) (globalLineV29 m args t) t := by
  rw [guardLine_absent _ t ha]; unfold CrossBorder.apply; rw [yearsLine_2025 base m ms args t h h25]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- ... and so for every 2.0-2.9 model (`globalMain`). -/
theorem guardLine_globalLine_2025 (m : GlobalModel) (args : List String) (t : String) (h25 : Line2025 t)
    (ha : NoYearNoDate t) : guardLine none (globalLine m args) t =
      CrossBorder.applyWith (globalLine m args) (globalLineV29 m args t) t := by
  rw [guardLine_absent _ t ha]; unfold CrossBorder.apply; rw [globalLine_2025 m args t h25]

/-! ### A malformed line computes nothing -/

/-- The 2.0 error object (`errorLine id e` is its compressed text). -/
def errorObj (id e : String) : Json := Json.mkObj [("id", Json.str id), ("error", Json.str e)]
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

theorem errorLine_obj (id e : String) : errorLine id e = (errorObj id e).compress := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The error line has no charges (`taxes`), no `pit`, no `total`. -/
theorem errorObj_nothing (id e : String) :
    ((errorObj id e).getObjVal? TaxKernel.K.«taxes».name).toOption = none ∧ ((errorObj id e).getObjVal? TaxKernel.K.«pit».name).toOption = none ∧
    ((errorObj id e).getObjVal? TaxKernel.K.«total».name).toOption = none := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A malformed line's answer is its error line ... -/
theorem guardLine_error (l : Option String) (f : String → String) (t e : String) (h : lineGuard l t = .error e) :
    guardLine l f t = e := by
  unfold guardLine; rw [h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- ... the same whatever the line function: no model of any year is run. -/
theorem guardLine_model_free (l : Option String) (f f' : String → String) (t e : String)
    (h : lineGuard l t = .error e) : guardLine l f t = guardLine l f' t := by
  rw [guardLine_error l f t e h, guardLine_error l f' t e h]

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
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

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A malformed `--date` makes every line malformed. -/
theorem jsonGuard_badLawDate (d : String) (j : Json) (h : validDate d = false) :
    ∃ e, jsonGuard (some d) j = .error e :=
  ⟨malformedMsg "--date" (Json.str d).compress "YYYY-MM-DD", by simp [jsonGuard, lawDateCheck, h]⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A present `"year"` that is neither a whole number nor 4 digits makes the line malformed. -/
theorem jsonGuard_badYear (l : Option String) (j v : Json) (hv : j.getObjVal? TaxKernel.K.«year».name = .ok v)
    (hb : yearValue v = .error ()) : ∃ e, jsonGuard l j = .error e := by
  unfold jsonGuard
  cases hl : lawDateCheck l with
  | some e => exact ⟨e, rfl⟩
  | none =>
    exact ⟨malformedMsg "\"year\"" v.compress "a whole number, or a string of 4 digits", by simp [yearCheck, hv, hb]⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- So does such a household `"year"`. -/
theorem jsonGuard_badHouseholdYear (l : Option String) (j v : Json) (hv : (householdOf j).getObjVal? TaxKernel.K.«year».name = .ok v)
    (hb : yearValue v = .error ()) : ∃ e, jsonGuard l j = .error e := by
  unfold jsonGuard
  cases hl : lawDateCheck l with
  | some e => exact ⟨e, rfl⟩
  | none =>
    cases hy : yearCheck "\"year\"" j with
    | error e => exact ⟨e, rfl⟩
    | ok ty => exact ⟨malformedMsg "\"household.year\"" v.compress "a whole number, or a string of 4 digits",
        by simp [yearCheck, hv, hb]⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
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

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- **A malformed year or date yields no charges**: the answer is an error line with no `taxes` and no `pit`,
whatever the model (`guardLine_model_free`). -/
theorem guardLine_malformed (l : Option String) (f : String → String) (t : String) (j : Json)
    (hp : Json.parse t = .ok j) (hm : ∃ e, jsonGuard l j = .error e) :
    ∃ id msg, guardLine l f t = errorLine id msg ∧ ((errorObj id msg).getObjVal? TaxKernel.K.«taxes».name).toOption = none ∧
      ((errorObj id msg).getObjVal? TaxKernel.K.«pit».name).toOption = none := by
  obtain ⟨e, he⟩ := hm
  have hl : lineGuard l t = .error (errorLine (lineId j) e) := by
    unfold lineGuard; rw [hp]; simp only [he]
  exact ⟨lineId j, e, guardLine_error l f t _ hl, (errorObj_nothing _ _).1, (errorObj_nothing _ _).2.1⟩

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- A `"year"` that is `null`, `true`/`false`, an array or an object is malformed (strings and numbers: `yearValue`;
the `#guard`s "2.13.2" in examples/Global2.lean). -/
theorem yearValue_other (v : Json) (h : ∀ s, v ≠ .str s) (h' : ∀ n, v ≠ .num n) : yearValue v = .error () := by
  cases v with
  | str s => exact absurd rfl (h s)
  | num n => exact absurd rfl (h' n)
  | _ => rfl

end TaxKernel.Global
