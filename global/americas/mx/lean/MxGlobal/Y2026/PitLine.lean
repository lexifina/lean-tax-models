import MxGlobal.Model
import MxGlobal.Y2026.Pit.Household

/-! # Mexico 2026: the PIT line (the 1.x model; 2026 parameters patched in
`mxY2026`, tarifas 2026, subsidio 2026)

`origLine` is the 1.x line (`MxTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace MxGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (MxTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (MxTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): an employee aged 40 by annual wages (pesos), ejercicio 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- tarifas 2026 (limits x 1.1321), UMA 117.31 from February, subsidio 15.02 % up to 11,492.66 a month
#guard [100000, 300000, 1000000, 6000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [0, 40292, 223249, 1912318]
#guard [100000, 300000, 1000000, 6000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [920, 42977, 232077, 1934068]
-- IMSS: the excess quota over 3 UMA falls with the 2026 UMA (7 831 -> 7 813); nothing below it (100 000: 0 both years)
#guard ((pitLine26 [] (hh 300000)).getObjValD "employeeSocial").compress == "7813"
#guard ((origLine [] (hh 300000)).getObjValD "employeeSocial").compress == "7831"
#guard ((pitLine26 [] (hh 100000)).getObjValD "employeeSocial") == ((origLine [] (hh 100000)).getObjValD "employeeSocial")
#guard MxTax26.subsidyMonth2026 2 == 53565 && MxTax26.subsidyMonth2026 1 == 53621
-- RESUME 9: salario mínimo 2026 315.04 (x 365 = 114 989.60): at 110 000 no employee IMSS quota in 2026 (LSS art. 36,
-- the 1.x rule), still due in 2025 (278.80 x 365 = 101 762); less ISR as the quota is not withheld
#guard MxTax26.mxY2026.salMin == 31504 && MxTax26.salarioMinimo == 27880
#guard ((pitLine26 [] (hh 110000)).getObjValD "employeeSocial").compress == "0"
#guard ((origLine [] (hh 110000)).getObjValD "employeeSocial").compress != "0"
#guard jsonIncomeTax (pitLine26 [] (hh 110000)) == 751 && jsonIncomeTax (origLine [] (hh 110000)) == 1999

end MxGlobal.Y2026
