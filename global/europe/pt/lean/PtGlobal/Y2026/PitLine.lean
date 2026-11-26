import PtGlobal.Model
import PtGlobal.Y2026.Pit.Legacy

/-! # Portugal 2026: the PIT line (the 1.x model; 2026 parameters patched in
(`y2026`, `ypFor 2026`))

`copyLine` is `PtGlobal.pitLine` on the copy, with the year the line gives (for every year but 2026 byte-identical to
`PtGlobal.pitLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace PtGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json := PtGlobal.pitLine args j

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => PTTax26R.outJson (PTTax26.country.computeWith args c)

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

/-! Guards (PATTERN.md § 7): an employee aged 40 by annual wages (IRS Jovem not applicable), 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- art. 68.º taxa média at 12 587: (8 342 x 12,2 + 4 245 x 15,2) / 12 587 = 13,212 %
#guard (PTTax26.y2026.rows.take 2) == [(8342, 15200, 12200), (12587, 20700, 13212)]
-- top-up: IAS 537,13 -> deducao especifica 4 587,09 (2025: 4 462,15) and minimo de
-- existencia 12 880 (2025: 12 180): 30 000 pays 124,94 x 30,6 % = 38 less; 15 000 gets the larger art. 70.º abatimento
#guard [15000, 30000, 60000, 150000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [1151, 4700, 15203, 53859]
#guard PTTax26.y2026.dedEsp == 458709 && PTTax26.y2026.meRef == 1288000 && PTTax26.y2025.meRef == 1218000
#guard [15000, 30000, 60000, 150000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [1404, 5007, 15722, 54478]
#guard jsonIncomeTax (pitLine26 [] (hh 0)) == jsonIncomeTax (origLine [] (hh 0))

end PtGlobal.Y2026
