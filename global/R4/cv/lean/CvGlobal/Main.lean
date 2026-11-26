import CvGlobal.Model
import CvGlobal.Y2026.Model
import CvGlobal.MF
-- statutory corrections (cover/MF): CvGlobal.MF.dated wraps CvGlobal.dated; further layers build on CvGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain CvGlobal.model args
namespace CvGlobal.LocalConsumption
open Lean TaxKernel TaxKernel.Global

def dated : DatedModel :=
  { CvGlobal.MF.dated with base := withLocalAlcohol2025 CvGlobal.MF.dated.base }

def line (args : List String) (lawDate : Option String) (text : String) : String :=
  let original := CvGlobal.MF.dated
  match Json.parse text with
  | .error _ => yearsLine original.base original.forYear args lawDate text
  | .ok j =>
    match parseGlobal j with
    | .error _ => yearsLine original.base original.forYear args lawDate text
    | .ok g =>
      let w := lineWhen lawDate g
      let selected := if w.year == 2025 && w.eventYear == 2025 && localAlcoholPresent2025 g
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
    return ← datedMain legacyMain CvGlobal.MF.dated args
  let o ← IO.getStdout
  loop rest lawDate (← IO.getStdin) o
  o.flush
  return 0
end CvGlobal.LocalConsumption

def main (args : List String) : IO UInt32 :=
  if args.contains "--global" then CvGlobal.LocalConsumption.run args else legacyMain args
