import GyGlobal.Model
import GyGlobal.Y2026.Model
import GyGlobal.HouseholdConcepts

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain GyGlobal.model args
namespace GyGlobal.DeclaredConsumption
open Lean TaxKernel TaxKernel.Global

def dated : DatedModel :=
  { (GyGlobal.HouseholdConcepts.dated GyGlobal.dated) with base := GyGlobal.Consumption.withDeclaredExcise2025 (GyGlobal.HouseholdConcepts.dated GyGlobal.dated).base }

def line (args : List String) (lawDate : Option String) (text : String) : String :=
  let original := (GyGlobal.HouseholdConcepts.dated GyGlobal.dated)
  match Json.parse text with
  | .error _ => yearsLine original.base original.forYear args lawDate text
  | .ok j =>
    match parseGlobal j with
    | .error _ => yearsLine original.base original.forYear args lawDate text
    | .ok g =>
      let w := lineWhen lawDate g
      let selected := if w.year == 2025 && w.eventYear == 2025 && GyGlobal.Consumption.declaredExcisePresent2025 g
        then dated else original
      yearsLine selected.base selected.forYear args lawDate text

partial def loop (args : List String) (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let text ← h.getLine
  if text.isEmpty then return
  let text := text.trimAscii.toString
  if !text.isEmpty then o.putStrLn (guardLine lawDate (line args lawDate) text)
  loop args lawDate h o

def run (args : List String) : IO UInt32 := do
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return ← datedMain legacyMain (GyGlobal.HouseholdConcepts.dated GyGlobal.dated) args
  let o ← IO.getStdout
  loop rest lawDate (← IO.getStdin) o
  o.flush
  return 0
end GyGlobal.DeclaredConsumption

def main (args : List String) : IO UInt32 :=
  if args.contains "--global" then GyGlobal.DeclaredConsumption.run args else legacyMain args
