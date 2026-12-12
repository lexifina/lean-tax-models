import BeGlobal.OtherTaxes2025
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace BeGlobal.OtherTaxes2025Run
open Lean TaxKernel TaxKernel.Global

/-- L29June1981art38§2; ONSS2025/3 «S = (W/H) x U», «P = (H/U) x R».
The root dated half-time employer flag states the same one-worker ordinary
service as the household PIT input. Preserve it when parsing nested global
households, so wage deductions and employee contributions use those hours.
Official held source/conditions: jobs/ownbeb/X-b69759c1-sources.json.
Only the 2025-specific confirmation is copied, without inferring 2026 hours. -/
def payrollServiceLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j =>
    match j.getObjVal? TaxKernel.K.«household».name with
    | .error _ => line
    | .ok h =>
      if TaxKernel.K.«year».int j (TaxKernel.K.«year».int h) == 2025 &&
          (j.getObjValAs? Bool "beStructural2025DatedHalfTimeSingleConfirmed").toOption.getD false then
        (j.setObjVal! TaxKernel.K.«household».name
          (h.setObjVal! TaxKernel.K.«beStructural2025DatedHalfTimeSingleConfirmed».name (Json.bool true))).compress
      else line

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := payrollServiceLine line.trimAscii.toString
  if !t.isEmpty then
    let selected := OtherTaxes2025.select dm lawDate t
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (guardLine lawDate (yearsLine selected.base selected.forYear args lawDate) (← inputUseLine (TaxKernel.Global.aliasLine t))))
  loop dm args lawDate h o
def main (legacy : List String -> IO UInt32) (dm : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" then return <- datedMain legacy dm args
  -- The kernel owns help, version and supported-year responses.
  if args.contains "--version" || args.contains "--years" || args.contains "--help" then
    return <- datedMain legacy dm args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  let o <- IO.getStdout
  loop dm rest lawDate (<- IO.getStdin) o
  o.flush
  return 0
end BeGlobal.OtherTaxes2025Run
