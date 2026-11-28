import NlGlobal.CashReliefs
import NlGlobal.DividendAccounting
import NlGlobal.RecognizedPay
import NLTax.DirectorProfile

namespace NlGlobal.CashReliefsRun
open Lean TaxKernel TaxKernel.Global
/-- WetLB11(1)(c),18(3),2025/2026; national Netherlands:
"volgens de in of krachtens hoofdstuk IIB gestelde normeringen en beperkingen".
Forward an existing incomplete PIT assessment status to the global result next
 to its numerical tax totals. The displayed amounts remain partial; this does
not classify funding, determine exemption or change any tax amount. Dated
 official XML URLs/hashes/originals: ownnl/Xe438b859_law.json. -/
def assessmentStatusLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j =>
    let pit := j.getObjValD "pit"
    if (pit.getObjValAs? String "assessmentStatus").toOption != some "incomplete" then line else
    let out := j.setObjVal! "assessmentStatus" (Json.str "incomplete")
    (out.setObjVal! "uncomputedInputs" (pit.getObjValD "uncomputedInputs")).compress

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  -- Wet Vpb arts.7/13: accounting receipts also enter ledger gross and net.
  let t := NLTax.DirectorProfile.normalizeLine
    (RecognizedPay.normalizeLine (DividendAccounting.normalizeLine (line.trimAscii.toString)))
  if !t.isEmpty then
    let selected := CashReliefs.select dm lawDate t
    o.putStrLn (NLTax.DirectorProfile.coverage t
      (assessmentStatusLine (guardLine lawDate (yearsLine selected.base selected.forYear args lawDate) t)))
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
