import MkGlobal.Model
import MkGlobal.Y2026.Pit
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/mk/lean/MkGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # North Macedonia 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 patched in `Y2026/Pit/`
by build/bB9/mk_patch26.py: employee contributions for pay of July-December 2026, Службен весник 148/2026 член 5)

`origLine` is the 1.x line (`MkTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 the 1.x line itself); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace MkGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (MkTax.country.computeWith args c).toJson

/-- The patched copy (2026 rates, whatever the line's year). -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (MkTax26.country.computeWith args c).toJson

/-- The copy is a 2026-only module (year-less constants in the 1.x): 2026 lines to it, every other year to the 1.x. -/
def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-- The line as of tax year 2026; a company line without a household (`HouseholdLine.raw` = `null`) is passed on unchanged
(PATTERN at2026 form). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

/-- The 2026 model's PIT of a parsed line: a line with a household object through `pitLine26`; a company line without a
household (`HouseholdLine.raw` = `null`) is computed by the 2026 copy on the parsed canon (no tax, as the 1.x answered it
before), never `{"error": "missing id"}`. -/
def pitOfCanon26 (args : List String) (c : HouseholdLine) : Json :=
  match c.raw with
  | .obj _ => pitLine26 args c.raw
  | _ => (MkTax26.country.computeWith args c).toJson
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitOfCanon26 [] { id := "c" }) == 0
#guard (pitOfCanon26 [] { id := "c" }).getObjValD TaxKernel.K.«error».name == Json.null

/-! Guards (builder B9). Single employee, gross pay 1 200 000 MKD. 2025 (the 1.x): contributions 28 % = 336 000, base
1 200 000 - 336 000 - 123 240 = 740 760, tax 74 076. 2026: 600 000 January-June at 28 % = 168 000, 600 000 July-December
at 32 % (119 400 + 24 000 + 45 000 + 3 000 + 600) = 192 000; contributions 360 000, base 1 200 000 - 360 000 - 131 184 = 708 816, tax 70 882 (half up). The date
1.7.2026 is not an input (annual pay): the boundary is the split of the year's pay. Rent only: equal in both years. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def socOf (j : Json) : Int := (j.getObjValAs? Int "employeeSocial").toOption.getD (-1)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 1200000)) == 70882
#guard socOf (pitLine26 [] (hh 1200000)) == 360000
#guard jsonIncomeTax (origLine [] (hh 1200000)) == 74076
#guard socOf (origLine [] (hh 1200000)) == 336000
-- a line without a year is a 2025 line: the 1.x
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hh 1200000) == origLine [] (hh 1200000)
-- each July-December rate: 100 000 at 19,9 + 4 + 7,5 + 0,5 + 0,1 % = 32 000; January-June 28 000
#guard MkTax26.contribH2 100000 == 32000
#guard MkTax.contrib 100000 == 28000
#guard MkTax26.contrib26 100000 == 30000
-- odd pay: the rounded-down half to January-June
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard MkTax26.contrib26 3 == MkTax.contrib 1 + MkTax26.contribH2 2
#guard MkTax26.contrib26 0 == 0
-- below the tax reduction: no tax in either year, contributions differ
#guard jsonIncomeTax (pitLine26 [] (hh 100000)) == 0 && socOf (pitLine26 [] (hh 100000)) == 30000 && socOf (origLine [] (hh 100000)) == 28000
-- rent only (no pay): the same tax in both years
def rentOnly : Json := Json.mkObj [("id", "r"), ("rentalIncome", (100000 : Nat)), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat))]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] rentOnly) == 9000 && jsonIncomeTax (origLine [] rentOnly) == 9000

end MkGlobal.Y2026
