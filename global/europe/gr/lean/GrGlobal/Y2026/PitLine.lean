import GrGlobal.Model
import GrGlobal.Y2026.Pit.Country

/-! # Greece 2026: the PIT line. The 1.x model already holds tax year 2026 (KFE art. 15 par. 1 scale and art. 40 par. 4
rent scale as replaced by n. 5246/2025, from the official codification of 06.04.2026 the 1.x cites): `pitLine26` is the
1.x line with the year forced to 2026 (no copy). EFKA rates, art. 16 reduction and child benefit for 2026 not re-read
(the 1.x keeps its 2025 values for year >= 2025). -/

namespace GrGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (`setObjVal!` panicked on it; the panic's value was
that same `null`, so no output changes). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

/-- The 1.x line (`GrGlobal.pitLine`). -/
def origLine (args : List String) (j : Json) : Json := GrGlobal.pitLine args j

/-- The copy (`Y2026/Pit`, namespace `GRTax26`): the 1.x with a `year = 2026` branch
for the EFKA ceiling. -/
def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => _root_.outJson (GRTax26.country.computeWith args c)

/-- 2026 lines to the copy, every other year to the 1.x. -/
def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def hh (w : Nat) (r : Nat := 0) : Json := Json.mkObj [("id", "a"), ("rentalIncome", r), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]

-- Guards: employee aged 40; 2026 scale 9/20/26/34/39/44 % (2025: 9/22/28/36/44 %). 30 000: EFKA 4 011, taxable 25 989:
-- 900 + 2 000 + 26 % x 5 989 = 4 457 less art. 16 reduction 497 = 3 960 (2025: 4 280)
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [3960, 10042, 20794]
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (GrGlobal.pitLine [] (hh w))) == [4280, 10808, 22394]
-- art. 40 par. 4 rent scale 2026 (15/25/35/45 %): rent 30 000, net 28 500: 1 800 + 3 000 + 1 575 = 6 375 (2025: 7 575)
#guard jsonIncomeTax (pitLine26 [] (hh 0 30000)) == 6375 && jsonIncomeTax (GrGlobal.pitLine [] (hh 0 30000)) == 7575
-- first band only: equal
#guard jsonIncomeTax (pitLine26 [] (hh 10000)) == jsonIncomeTax (GrGlobal.pitLine [] (hh 10000))

-- EFKA employee ceiling (ν. 4387/2016 art. 38 par. 2): 13,37 % up to 12 x 7 761,94 = 93 143,28 in 2026 (12 x 7 572,62 =
-- 90 871,44 in 2025): 120 000 pays 12 453,26 in 2026, 12 149,51 on the 2025 ceiling; 90 000 (below both) the same in both years
def soc (j : Json) : String := (j.getObjValD "employeeSocial").compress
#guard soc (pitLine26 [] (hh 120000)) == "12453.26" && soc (origLine [] (hh 120000)) == "12149.51"
#guard soc (origLine [] (at2026 (hh 120000))) == "12453.26" -- Circular4/2026: same published2026ceiling in both entry points.
#guard ((pitLine26 [] (hh 120000)).getObjValD "incomeTax").compress == "37620.57"
#guard ((origLine [] (at2026 (hh 120000))).getObjValD "incomeTax").compress == "37620.57" -- KFE14(1)(δ): deduct the2026 statutory contribution.
#guard soc (pitLine26 [] (hh 90000)) == soc (origLine [] (hh 90000))
-- the copy answers every other year as the 1.x
#guard copyLine [] (hh 120000) == origLine [] (hh 120000)

end GrGlobal.Y2026
