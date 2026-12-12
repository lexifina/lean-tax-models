import HnGlobal.Model
import HnGlobal.Y2026.Model
import HnGlobal.MF
import HnGlobal.HouseholdConcepts
import HnGlobal.CxeConcepts
import HnGlobal.Owner2026
-- statutory corrections (cover/MF): HnGlobal.MF.dated wraps HnGlobal.dated; further layers build on HnGlobal.MF.dated

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain HnGlobal.model args
open TaxKernel.Global Lean

-- Decreto 48-2024 arts. 1-2: emit the country's unpriced social status using
-- the existing dated dispatcher and LineGuard, with no shared-kernel change.
partial def statusLoop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (TaxKernel.Global.withUnknownInputs t
      (guardLine lawDate (HnGlobal.Owner2026.statusYearsLine dm args lawDate) (← inputUseLine (TaxKernel.Global.aliasLine t))))
  statusLoop dm args lawDate h o

def main (args : List String) : IO UInt32 := do
  let dm := HnGlobal.Owner2026.dated (HnGlobal.HouseholdConcepts.dated (HnGlobal.CxeConcepts.wrapD HnGlobal.MF.dated))
  if !args.contains "--global" || args.contains "--version" || args.contains "--years" then
    return ← TaxKernel.Global.datedMain legacyMain dm args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  let o ← IO.getStdout
  statusLoop dm rest lawDate (← IO.getStdin) o
  o.flush
  return 0
