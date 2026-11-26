import InGlobal.Property
import TaxKernel.Global2.Periods

namespace InGlobal.PropertyRun
open Lean TaxKernel TaxKernel.Global

/-- Add the property family only to an explicitly qualified 2025 property line. -/
def select (dm : DatedModel) (ps : Periods) (lawDate : Option String) (line : String) : DatedModel :=
  match Json.parse line >>= parseGlobal with
  | .error _ => dm
  | .ok g =>
    if (keyWhen ps lawDate g).annual == some 2025 &&
        Property.statedResidential25 { g with year := 2025 } then
      { dm with base := dm.base.withFamily Property.residentialFamily25 }
    else dm

partial def loop (dm : DatedModel) (ps : Periods) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    let selected := select dm ps lawDate t
    o.putStrLn (guardLine lawDate (periodsLine selected.base selected.forYear ps args lawDate) t)
  loop dm ps args lawDate h o

def main (legacy : List String -> IO UInt32) (dm : DatedModel) (ps : Periods) (args : List String) : IO UInt32 := do
  if !args.contains "--global" || args.contains "--version" || args.contains "--years" then
    return <- periodMain legacy dm ps args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  let o <- IO.getStdout
  loop dm ps rest lawDate (<- IO.getStdin) o
  o.flush
  return 0

end InGlobal.PropertyRun
