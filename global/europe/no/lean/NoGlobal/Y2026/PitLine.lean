import NoGlobal.Model
import NoGlobal.Y2026.Pit.Household

/-! # Norway 2026: the PIT line (the 1.x model; 2026 parameters patched in
(`yp2026`, `ypFor 2026`))

`origLine` is the 1.x line (`NoGlobal.countryFor`); `copyLine` the copy with the year the line gives (for every year
but 2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace NoGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((NoGlobal.countryFor args).computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((NOTax26.country (args.contains "--oecd")).computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): an employee aged 40 by annual wages, inntektsåret 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def ss (j : Json) : String := (j.getObjValD "employeeSocial").compress
-- 300 000: (300 000 - 95 700 - 114 540) x 22 % = 19 747,20 + trinn 1 (300 000 - 226 100) x 1,7 % = 1 256,30 -> 21 002
-- (rounded per line); 2025: (300 000 - 92 000 - 108 550) x 22 % + (300 000 - 217 400) x 1,7 % -> 23 281
#guard [300000, 600000, 1000000, 2000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [21002, 98581, 229868, 623196]
#guard [300000, 600000, 1000000, 2000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [23281, 101142, 236246, 629139]
-- trygdeavgift lønn 7,7 -> 7,6 %
#guard ss (pitLine26 [] (hh 300000)) == "22800" && ss (origLine [] (hh 300000)) == "23100"
-- below the nedre grense 99 650 (unchanged): no trygdeavgift in either year
#guard ss (pitLine26 [] (hh 90000)) == ss (origLine [] (hh 90000))

end NoGlobal.Y2026
