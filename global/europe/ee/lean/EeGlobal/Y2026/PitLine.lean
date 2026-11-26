import EeGlobal.Model
import TaxKernel.Global2

/-! # Estonia 2026: the PIT line. The 1.x model already holds tax year 2026 as versioned law (`EeTax.exemption2026`:
TuMS § 23 (1) in redaction 118122025017, in force 1. 1. 2026, "maksuvaba tulu 8400 eurot", § 23 (2)-(5) "Kehtetu";
rate 22 %: the 24 % of RT I 08.07.2025, 1 § 3 never entered into force; A): `pitLine26` is the 1.x line with the year
forced to 2026 (no copy). -/

namespace EeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => EeGlobal.base.pit args c

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := origLine args (at2026 j)

/-! Guards: employee aged 40; 2026 flat exemption 8 400 (2025: 7 848 tapered to 0 between 14 400 and 25 200). -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
#guard [10000, 30000, 60000, 120000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [273, 4514, 10877, 23602]
#guard [10000, 30000, 60000, 120000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [394, 6362, 12725, 25450]

end EeGlobal.Y2026
