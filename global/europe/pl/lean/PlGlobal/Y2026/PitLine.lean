import PlGlobal.Pit
import PlGlobal.Y2026.Pit

-- input (L024, reviewer D2, 2026-12-11): global/europe/pl/lean/PlGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Poland 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py, 2026 parameters patched)

`copyLine` reads the year from the line (the copy check: for every year but 2026 it is the 1.x line, byte for byte);
`pitLine26` is the 2026 model's PIT: tax year 2026 whatever the line says. -/

namespace PlGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def copyLine (args : List String) (j : Json) : Json :=
  let h := { PlTax26R.parseHousehold j with fyStart := args.contains "--fy-start" }
  PlTax26R.resultJson h (PlTax26.compute h)

def pitLine26 (args : List String) (j : Json) : Json :=
  let h := { PlTax26R.parseHousehold j with fyStart := args.contains "--fy-start", year := 2026 }
  PlTax26R.resultJson h (PlTax26.compute h)

/-- The 2026 income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine26 args c.raw)

end PlGlobal.Y2026
