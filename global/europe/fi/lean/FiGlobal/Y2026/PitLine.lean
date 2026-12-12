import FiGlobal.Model
import FiGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

/-! # Finland 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 patched in `Y2026/Pit/Years.lean`
(`yp2026`, `ypFor 2026`), `Assess`/`Household` 2026 branches by build/b2/fi_patch26.py)

`origLine` is the 1.x line (`FiGlobal.countryFor`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace FiGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((FiGlobal.countryFor args).computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => ((FiTax26.country (args.contains "--euromod")).computeWith args c).toJson

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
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

/-! Guards (PATTERN.md section 7): one employee aged 40 by annual wages (Helsinki 5,30 %), 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("municipalRateBp", (530 : Nat)), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def pp (w : Nat) : Json := Json.mkObj [("id", "a"), ("municipalRateBp", (530 : Nat)), ("adults", Json.arr #[Json.mkObj [("age", (70 : Nat)), ("pension", w)]])]
def det (j : Json) (k : String) : String := ((j.getObjValD TaxKernel.K.«detail».name).getObjValD k).compress
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [1714, 7983, 19371]
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [2167, 8663, 20205]
-- 50 000: net earned 49 250; TyEL 7,30 % 3 650 + unemployment 0,89 % 445 + paivaraha 0,88 % 440 = 4 535; taxable 44 715
-- (perusvahennys 4 265 tapered to 0); state 2 780,80 + 2 014,00 + 2 268,75 + 1 534,49 = 8 598,04; tyotulovahennys
-- 3 430 - 2 % x (49 250 - 35 000) = 3 145
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 50000)) "taxBeforeCreditsCents" == "859804" && det (pitLine26 [] (hh 50000)) "workCreditCents" == "314500"
-- the taper stops at 50 550 in 2026: 80 000 keeps 3 430 - 2 % x 15 550 = 3 119 (2025: 3 225 - 2,22 % / 3,44 % taper)
#guard det (pitLine26 [] (hh 80000)) "workCreditCents" == "311900"
-- +105 per child (TVL 125 § 4 mom): 20 000 of wages, one child: min(3 600, 3 430 + 105)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard FiTax26.workCreditY FiTax26.yp2026 { wages := FiTax26.eur 20000, kids := 1 } == 353500
-- elaketulon lisavero threshold 47 000 -> 60 000: pension 80 000 (no elaketulovahennys at that income): 5,85 % x 20 000
#guard FiTax26.pensionSurtax26 { pension := FiTax26.eur 80000, age := 70 } == 117000
#guard FiTax26.pensionSurtax { pension := FiTax26.eur 80000, age := 70 } == 193050
-- elaketulovahennys full amount 11 080 (kansanelake 787,07 x 12 x 1,173, up to 10 euros); 2025: 11 030
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard FiTax26.pensionDed26Full == 1108000 && FiTax26.pensionDeductionFull == 1103000
#guard [30000, 80000].map (fun w => jsonIncomeTax (pitLine26 [] (pp w))) == [5055, 27086]
#guard [30000, 80000].map (fun w => jsonIncomeTax (origLine [] (pp w))) == [5170, 26685]

end FiGlobal.Y2026
