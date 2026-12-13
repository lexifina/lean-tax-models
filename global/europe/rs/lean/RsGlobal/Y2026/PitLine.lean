import RsGlobal.Pit
import RsGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/rs/lean/RsGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Serbia 2026: the PIT line (a 2026-only copy of the 1.x model by y2026/tools/pit_copy.py in `Y2026/Pit/`, patched by
build/b2/rs_patch26.py: neoporezivi iznos zarade 34 221 dinara a month from 1.1.2026, ZPDG čl. 15a as amended by
Sl. glasnik RS 109/25, secondary, B). The 1.x model has no year, so the patched copy serves only `pitLine26` (copy check
diff=0 before patching). -/

namespace RsGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (RsTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (RsTax26.country.computeWith args c).toJson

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

def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard RsTax26.monthlyNonTaxable == 34221 && RsTax.monthlyNonTaxable == 28423
-- salary tax 10 % above the monthly non-taxable amount: 12 x 5 798 x 10 % = 580 a month (monthly rounding) = 6 960 less a year in 2026
#guard (jsonIncomeTax (origLine [] (hh 1200000)), jsonIncomeTax (pitLine26 [] (hh 1200000))) == (85896, 78936)
-- below 34 221 a month (2026) but above 28 423 (2025): no salary tax in 2026 only
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hh 360000)) == 0 && jsonIncomeTax (origLine [] (hh 360000)) > 0

end RsGlobal.Y2026
