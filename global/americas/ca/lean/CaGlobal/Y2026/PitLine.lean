import CaGlobal.Model
import CaGlobal.Y2026.Pit.Household
import TaxKernel.Keys

/-! # Canada 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 parameters patched in
`Y2026/Pit/Params.lean`: `y2026`, `ypFor 2026`, by build/b2/ca_patch26.py)

`origLine` is the 1.x line (`CaTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace CaGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (CaTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (CaTax26.country.computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (fix reviewer 2026-11-22, y2026/build/at26fix: `setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

-- CRA indexation, 2026-03-12: "Canada employment amount (maximum)" $1,501; "Maximum benefit for single
-- individuals with no children" $1,665 (ITA ss.118(10),122.7(2)). Official URL/version/hash and independent
-- guard arithmetic: owners/CA/guards2026.json / SOURCE_INDEX.md. At $30,000: federal $1,397.37 minus CWB
-- $1,313.55 plus Ontario $0 and health premium $300 = $383.82, rounded $384.

/-! Guards (PATTERN.md § 7): an Ontario employee aged 40 by wages, 2026 against 2025 (`origLine`, the 1.x 2025 line). -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def det (j : Json) (k : String) : Int := (((j.getObjValD TaxKernel.K.«detail».name).getObjValD k).getInt?).toOption.getD 0
-- 60 000 $: taxable 59 435 (CPP enhanced deduction 565): 58 523 x 14 % + 912 x 20.5 % = 8 380.18; credits
-- (BPA 16 452 + CEA 1 501 + CPP base 2 796.75 + EI 978) x 14 % = 3 041.89; federal 5 338.29
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 60000)) "fedTaxCents" == 533829
-- EI 1.63 % up to 68 900 (2025: 1.64 % to 65 700) (before RESUME 9 the 2025 YMPE: CPP 4 382.10)
-- RESUME 9: CPP 2026 (YMPE 74 600, YAMPE 85 000): 4 230.45 + 4 % x 5 400 + EI 1 123.07
#guard det (pitLine26 [] (hh 80000)) "cppEiCents" == 556952
-- total income tax (federal + Ontario, dollars): 2026 below 2025 at every level (14 % rate, indexed brackets)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [30000, 60000, 120000, 300000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [384, 8320, 26888, 114094]
#guard [30000, 60000, 120000, 300000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [597, 8676, 27601, 115126]
-- nothing to tax: equal in both years
#guard jsonIncomeTax (pitLine26 [] (hh 0)) == jsonIncomeTax (origLine [] (hh 0))

end CaGlobal.Y2026
