import TrGlobal.Property2025

namespace TrGlobal.Property2025Run
open Lean TaxKernel TaxKernel.Global

def normalizeCompanyShareGain (line : String) : String := Id.run do
  let .ok input := Json.parse line | return line
  if strField input "entity" != "company" then return line
  let company := input.getObjValD "company"
  let treatment := strField company "trCITShareGainTreatment"
  let gain := intField company "shareGain"
  if gain <= 0 || (treatment != "nonqualifyingOutsideProfit" && treatment != "nonqualifyingInProfit") then
    return line
  let .num _ := company.getObjValD "profit" | return line
  let accounting := company.setObjVal! "shareGain" Json.null
  let accounting := if treatment == "nonqualifyingOutsideProfit" then
    accounting.setObjVal! "profit" (toJson (intField company "profit" + gain)) else accounting
  return (input.setObjVal! "company" accounting).compress

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    let t := normalizeCompanyShareGain t
    let selected := Property2025.select dm lawDate t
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
end TrGlobal.Property2025Run
