import UkGlobal.Pit
import UkGlobal.Y2026.Pit.Legacy

-- input (L024, reviewer D2, 2026-12-11): global/europe/uk/lean/UkGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # United Kingdom 2026-27: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py, 2026-27 parameters patched
by y2026/build/b1/uk_patch26.py: `p2026` in the copy's Params, `paramsFor 2026`, the year notes)

`copyLine` reads the year from the line (the copy check: for every year but 2026 it is the 1.x line, byte for byte);
`pitLine26` is the 2026 model's PIT: tax year 2026-27 whatever the line says. -/

namespace UkGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def readingOf (args : List String) : UkTax26.Reading :=
  let base := if args.contains "--oecd" then UkTax26.Reading.oecd
              else if args.contains "--literal" then UkTax26.Reading.literal
              else if args.contains "--pe" then UkTax26.Reading.pe else UkTax26.Reading.hmrc
  { base with
    peRasDeduction := base.peRasDeduction || args.contains "--pe-ras"
    peMaUnused := base.peMaUnused || args.contains "--pe-ma"
    peNoGiftAidCharge := base.peNoGiftAidCharge || args.contains "--pe-ga"
    peNoMca := base.peNoMca || args.contains "--pe-mca"
    psaLiteral := base.psaLiteral || args.contains "--psa-literal"
    ras := if args.contains "--ras-literal" then .mainRatesOnly
           else if args.contains "--ras-unconditional" || args.contains "--pe-cgt" then .unconditional
           else base.ras }

def copyLine (args : List String) (j : Json) : Json :=
  let hh := UkTax26R.parseHousehold j
  UkTax26R.outputJson hh (UkTax26.householdCalc (UkTax26.paramsFor hh.year) (readingOf args) hh)

def pitLine26 (args : List String) (j : Json) : Json :=
  let hh := { UkTax26R.parseHousehold j with year := 2026 }
  UkTax26R.outputJson hh (UkTax26.householdCalc (UkTax26.paramsFor hh.year) (readingOf args) hh)

/-- The 2026-27 income tax of a household (for stacking). -/
def pitOf26 (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (pitLine26 args c.raw)

end UkGlobal.Y2026
