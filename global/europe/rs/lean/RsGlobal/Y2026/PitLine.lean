import RsGlobal.Pit
import RsGlobal.Y2026.Pit.Basic

/-! # Serbia 2026: the PIT line (a 2026-only copy of the 1.x model, patched by
neoporezivi iznos zarade 34 221 dinara a month from 1.1.2026, ZPDG čl. 15a as amended by
Sl. glasnik RS 109/25, secondary). The 1.x model has no year, so the patched copy serves only `pitLine26` (copy check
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

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
#guard RsTax26.monthlyNonTaxable == 34221 && RsTax.monthlyNonTaxable == 28423
-- salary tax 10 % above the monthly non-taxable amount: 12 x 5 798 x 10 % = 580 a month (monthly rounding) = 6 960 less a year in 2026
#guard (jsonIncomeTax (origLine [] (hh 1200000)), jsonIncomeTax (pitLine26 [] (hh 1200000))) == (85896, 78936)
-- below 34 221 a month (2026) but above 28 423 (2025): no salary tax in 2026 only
#guard jsonIncomeTax (pitLine26 [] (hh 360000)) == 0 && jsonIncomeTax (origLine [] (hh 360000)) > 0

end RsGlobal.Y2026
