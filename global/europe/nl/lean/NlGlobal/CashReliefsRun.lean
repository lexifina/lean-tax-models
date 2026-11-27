import NlGlobal.CashReliefs
import NlGlobal.DividendAccounting

namespace NlGlobal.CashReliefsRun
open Lean TaxKernel TaxKernel.Global
partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  -- Wet Vpb arts.7/13: accounting receipts also enter ledger gross and net.
  let t := DividendAccounting.normalizeLine (line.trimAscii.toString)
  if !t.isEmpty then
    let selected := CashReliefs.select dm lawDate t
    o.putStrLn (guardLine lawDate (yearsLine selected.base selected.forYear args lawDate) t)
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
end NlGlobal.CashReliefsRun
