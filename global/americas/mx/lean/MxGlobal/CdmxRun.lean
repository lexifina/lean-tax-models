import MxGlobal.Cdmx

namespace MxGlobal.CdmxRun
open Lean TaxKernel TaxKernel.Global
partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    let selected := Cdmx.select dm lawDate t
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (guardLineOn (← TaxKernel.Global.CrossBorder.switchIO) lawDate (yearsLine selected.base selected.forYear args lawDate) (← inputUseLine (TaxKernel.Global.aliasLine t))))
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
end MxGlobal.CdmxRun
