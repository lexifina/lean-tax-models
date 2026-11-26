import FjGlobal.Pit
import FjGlobal.Y2026.Pit.Basic

/-! # Fiji 2026: the PIT line (fj pit). The 1.x FNPF rates are year-less constants, so the
copy (namespace `FjTax26`) is a 2026-only module patched by
`copyLine` sends 2026 lines to it and every other year to the 1.x line (`origLine`). -/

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

/-! Guards (PATTERN.md § 7): the dated FNPF (employee share) by annual wages; income tax unchanged. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def fnpfOf (j : Json) : Int := ((j.getObjValD "employeeSocial").getInt?).toOption.getD (-1)
-- 16 % from August: the month rounding differs by a dollar at FJD 20 049 (1 605 in 2025, 1 604 in 2026)
#guard FjTax26.fnpfYear 20049 == 1604 && FjTax.fnpfYear 20049 == 1605
#guard fnpfOf (pitLine26 [] (hh 20049)) == 1604 && fnpfOf (origLine [] (hh 20049)) == 1605
-- 8 % either way at FJD 30 000: 2 400 in both years, the whole line equal but for nothing
#guard FjTax26.fnpfYear 30000 == 2400 && FjTax.fnpfYear 30000 == 2400
#guard FjTax26.fnpfMonthCents26 250000 == 20000 && FjTax.fnpfMonthCents 250000 == 20000
-- income tax unchanged: FJD 60 000
#guard jsonIncomeTax (pitLine26 [] (hh 60000)) == jsonIncomeTax (origLine [] (hh 60000))
#guard copyLine [] (hh 60000) == origLine [] (hh 60000)

end FjGlobal.Y2026
