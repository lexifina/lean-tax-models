import PlGlobal.OtherTaxes2025
import PlGlobal.CompanyCarRun

namespace PlGlobal.OtherTaxes2025Run
open Lean TaxKernel TaxKernel.Global
partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    let selected := OtherTaxes2025.select dm lawDate t
    o.putStrLn (guardLine lawDate (CompanyCarRun.valueLine selected (CompanyCarRun.wrapDated selected) args lawDate) t)
  loop dm args lawDate h o
def main (legacy : List String -> IO UInt32) (dm : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" then return <- CompanyCarRun.main legacy dm args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return <- yearsRun dm.base dm.forYear args
  let o <- IO.getStdout
  loop dm rest lawDate (<- IO.getStdin) o
  o.flush
  return 0
end PlGlobal.OtherTaxes2025Run
