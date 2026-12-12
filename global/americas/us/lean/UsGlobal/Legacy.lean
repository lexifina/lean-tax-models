import Compare.Us
import UsGlobal.Y2026.Pit.Compare.Us
import TaxKernel.Keys

/-!
# The 1.x US exe as `cmptax us` runs it (from cmp/compare/lean/Compare/Main.lean, the `us` branch only)

`legacyMain args` prints, for each input line, exactly what `cmptax us` prints: the US output line or the same
error line. The French branch of `cmptax` is not part of this project.
-/

open Lean Compare

/-- Dispatch to 2025 or 2026 Compare path based on the "year" field in the JSON input.
    IRC §1(j)(2)(C), §63(c)(7)(A)(ii), Rev. Proc. 2025-32 §3.01. -/
def usRunOne (line : String) : String :=
  match Json.parse line with
  | .error e => Json.compress (Json.mkObj [("error", Json.str s!"bad JSON: {e}")])
  | .ok j =>
    let year := natField j TaxKernel.K.«year».name (match j.getObjVal? TaxKernel.K.«household».name with
      | .ok h => natField h TaxKernel.K.«year».name 2025 | _ => 2025)
    if year == 2026 then
      match Compare26.parseCanon j with
      | .error e => Json.compress (Json.mkObj [("error", Json.str e)])
      | .ok c => Json.compress (Compare26.Us.out c).toJson
    else
      match parseCanon j with
      | .error e => Json.compress (Json.mkObj [("error", Json.str e)])
      | .ok c => Json.compress (Us.out c).toJson

partial def usLoop (h : IO.FS.Stream) (o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then o.putStrLn (usRunOne t)
  usLoop h o

def legacyMain (_ : List String) : IO UInt32 := do
  usLoop (← IO.getStdin) (← IO.getStdout)
  return 0
