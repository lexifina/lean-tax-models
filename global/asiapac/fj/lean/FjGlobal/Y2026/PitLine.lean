import FjGlobal.Pit
import FjGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # Fiji 2026: the PIT line (builder 6, errata reviewer M3 fj pit). The 1.x FNPF rates are year-less constants, so the
copy (`Y2026/Pit/Basic.lean`, namespace `FjTax26`, by y2026/tools/pit_copy.py) is a 2026-only module patched by
build/b6/fjpit_b.py; `copyLine` sends 2026 lines to it and every other year to the 1.x line (`origLine`). -/

namespace FjGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (FjTax.country.computeWith args c).toJson

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (FjTax26.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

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

/-! Guards (PATTERN.md § 7): the dated FNPF (employee share) by annual wages; income tax unchanged. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def fnpfOf (j : Json) : Int := ((j.getObjValD TaxKernel.K.«employeeSocial».name).getInt?).toOption.getD (-1)
-- Act 21 of 2026 s 2: total 16 % from August; s 39(1) recovery remains 8/18.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard FjTax26.fnpfYear 20049 == 1530 && FjTax.fnpfYear 20049 == 1605
#guard fnpfOf (pitLine26 [] (hh 20049)) == 1530 && fnpfOf (origLine [] (hh 20049)) == 1605
#guard FjTax26.fnpfYear 30000 == 2289 && FjTax.fnpfYear 30000 == 2400
#guard FjTax26.fnpfMonthCents26 250000 == 17778 && FjTax.fnpfMonthCents 250000 == 20000
-- Total 16 % of 3 cents is 0.48 cents: nearest cent is zero (s 37(4A)).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard FjTax26.fnpfMonthCents26 3 == 0
-- income tax unchanged: FJD 60 000
#guard jsonIncomeTax (pitLine26 [] (hh 60000)) == jsonIncomeTax (origLine [] (hh 60000))
#guard copyLine [] (hh 60000) == origLine [] (hh 60000)

end FjGlobal.Y2026
