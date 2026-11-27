import AtGlobal.Gratuitous
import AtGlobal.EmployerDz
import AtGlobal.HealthSettlement

namespace AtGlobal.GratuitousRun
open Lean TaxKernel TaxKernel.Global
partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    let parsed := (Json.parse t >>= parseGlobal).toOption
    let selected := (parsed.map (Gratuitous.selectParsed dm lawDate)).getD dm
    let result := guardLine lawDate (yearsLine selected.base selected.forYear args lawDate) t
    o.putStrLn (match parsed with
      | some profile => HealthSettlement.supplement lawDate profile (EmployerDz.supplement args lawDate profile result)
      | none => result)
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
end AtGlobal.GratuitousRun
