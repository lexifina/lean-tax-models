import TaxKernel.Global.Consumption
import TaxKernel.Global.Years
import TaxKernel.Global.LineGuard

/-!
# TaxKernel.Global.Run (2.0.0; 2.10.0): the exe speaks both contracts

    def main (args : List String) : IO UInt32 :=
      TaxKernel.Global.globalMain (TaxKernel.worldMain XxTax.country) XxGlobal.model args

* **Without `--global`** the exe is the 1.x exe: `globalMain legacy m args = legacy args` (`globalMain_legacy`), so
  every 1.x output line, `--version` and `--help` are byte-identical.
* **With `--global`** each input line is a `CanonGlobal` (`schema: "global/2.0"`; a 1.x line is read as `ofCanon` of
  its parse, `parseGlobal_legacy`), and each output line is `OutGlobal.toJson`: the 1.x line verbatim under `"pit"`,
  every charge under `"taxes"`, totals by OECD heading, what is not levied (cited) and what is not modelled. The other
  options are passed to the PIT model unchanged (`--global` removed).
* **2.10.0** (`Years`): each line is answered by the model of its tax year and event date; a plain model has 2025 only,
  so a line of another year lists its taxes as grade C "not modelled" instead of getting 2025 rules. 2025 lines are
  byte-identical to 2.9.0 (`globalLine_2025`). `--date YYYY-MM-DD` (or `--date=…`) answers every line as of that date
  (removed before the PIT model sees the options); `--years` prints the tax years the exe answers. A multi-year model
  (`TaxKernel.Global2.Years`, `datedMain`) runs through `yearsRun` with its own years.
-/

namespace TaxKernel.Global
open Lean TaxKernel

def kernelVersionGlobal : String := "TaxKernel 2.0.0 (2026-11-21)"

/-- The kernel release that dispatches lines by year (printed by `--years` only: `--version` is unchanged). -/
def kernelVersionYears : String := "TaxKernel 2.10.0 (2026-11-22)"

/-- 2.23: `lineLoop` (total) with the cross-border switch read once, when the loop starts. -/
def globalLoop (m : GlobalModel) (args : List String) (h o : IO.FS.Stream) : IO Unit := do
  lineLoop (← CrossBorder.switchIO) none (globalLine m args) h o loopFuel

/-- 2.23: `lineLoop` (total) with the cross-border switch read once, when the loop starts. -/
def yearsLoop (base : GlobalModel) (ms : YearModels) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  lineLoop (← CrossBorder.switchIO) lawDate (yearsLine base ms args lawDate) h o loopFuel

/-- `--date D` / `--date=D`: the date, and the options without it. -/
def dateArg : List String → Option String × List String
  | [] => (none, [])
  | a :: rest =>
    if a == "--date" then
      match rest with
      | d :: rest' => (some d, (dateArg rest').2)
      | [] => (none, [])
    else
      let p := dateArg rest
      if a.startsWith "--date=" then (some (a.drop 7).toString, p.2) else (p.1, a :: p.2)

/-- Tax years 2000-2100 a model answers. -/
def modelledYears (ms : YearModels) : List Nat := (List.range 101).filterMap fun i =>
  if (ms (2000 + i)).isSome then some (2000 + i) else none

def yearsRun (base : GlobalModel) (ms : YearModels) (args : List String) : IO UInt32 := do
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if rest.contains "--version" then
    IO.println (Json.compress (Json.mkObj [("country", Json.str base.code), ("name", Json.str base.name),
      ("currency", Json.str base.currency), ("year", Json.str (base.yearLabel.getD (toString base.year))), ("kernel", Json.str kernelVersionGlobal),
      ("schema", Json.str "global/2.0")]))
    return 0
  if rest.contains "--years" then
    IO.println (Json.compress (Json.mkObj [("country", Json.str base.code),
      ("years", Json.arr ((modelledYears ms).map (fun y => toJson y)).toArray),
      ("kernel", Json.str kernelVersionYears), ("schema", Json.str "global/2.0")]))
    return 0
  let o ← IO.getStdout
  yearsLoop base ms rest lawDate (← IO.getStdin) o
  o.flush
  return 0

def globalRun (m : GlobalModel) (args : List String) : IO UInt32 := yearsRun m (singleYear m) args

/-- The exe's `main`: the 1.x `main` unless `--global` is given. -/
def globalMain (legacy : List String → IO UInt32) (m : GlobalModel) (args : List String) : IO UInt32 :=
  if args.contains "--global" then globalRun m args else legacy args

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Without `--global` the exe is exactly the 1.x exe. -/
theorem globalMain_legacy (legacy : List String → IO UInt32) (m : GlobalModel) (args : List String)
    (h : args.contains "--global" = false) : globalMain legacy m args = legacy args := by
  unfold globalMain; rw [h]; rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- Without `--date` the options reach the PIT model as before. -/
theorem dateArg_none (args : List String) (h : ∀ a ∈ args, a ≠ "--date" ∧ ¬ a.startsWith "--date=") :
    dateArg args = (none, args) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    have ha := h a (by simp)
    have hr := ih (fun b hb => h b (by simp [hb]))
    have h1 : (a == "--date") = false := by simp [ha.1]
    have h2 : a.startsWith "--date=" = false := by simpa using ha.2
    rw [dateArg.eq_def]
    simp [h1, h2, hr]

end TaxKernel.Global
