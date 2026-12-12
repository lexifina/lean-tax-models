import PtGlobal.Y2026.Pit.Country
import PtGlobal.Y2026.Pit.Withholding
import TaxKernel.Keys
-- Y2026 copy: the root import PTTax replaced by the copied modules (builder 2)

-- Copied from the vendored 1.x `PTTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace PTTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace PTTax26R
/-! `pttax`: the kernel's runner, except that money is written in euros with cents (the IRS computes in cents,
the kernel's `Out.toJson` writes whole units). Detail fields ending in `_cents` stay in cents. -/

open TaxKernel Lean

def jEur (c : Int) : Json := Json.num ⟨c, 2⟩

def outJson (o : Out) : Json :=
  Json.mkObj [("id", Json.str o.id), ("country", Json.str o.country), ("currency", Json.str o.currency),
    ("incomeTax", jEur o.incomeTax),
    ("surtaxes", Json.mkObj (o.surtaxes.map fun (k, v) => (k, jEur v))),
    ("localIncomeTax", jEur o.localIncomeTax), ("employeeSocial", jEur o.employeeSocial),
    ("benefits", jEur o.benefits), ("detail", Json.mkObj o.detail),
    ("unsupported", Json.arr (o.unsupported.map Json.str).toArray)]

def runLinePT (args : List String) (line : String) : String :=
  match Json.parse line with
  | .error e => errorLine "" s!"bad JSON: {e}"
  | .ok j =>
    match parseCanon j with
    | .error e =>
      let id := match j.getObjVal? TaxKernel.K.«id».name with | .ok (.str s) => s | _ => ""
      errorLine id e
    | .ok c => Json.compress (outJson (PTTax26.country.computeWith args c))

partial def loopPT (args : List String) (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (runLinePT args t)
    o.flush
  loopPT args h o

def legacyMain (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "--version" then
    return ← countryMain PTTax26.country args
  let o ← IO.getStdout
  loopPT args (← IO.getStdin) o
  return 0

end PTTax26R
