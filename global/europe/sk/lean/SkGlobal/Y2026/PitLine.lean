import SkGlobal.Model
import SkGlobal.Y2026.Pit.Legacy
import TaxKernel.Keys

-- input (L024, reviewer D2, 2026-12-11): global/europe/sk/lean/SkGlobal/Y2026/Pit/COPIED_FROM.sha256 (sha256 of every copied source module); the vendored 1.x modules. Hashes are of the files today: the generator did not record the version it read.
/-! # Slovakia 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 patched in `Y2026/Pit/`
by build/b2/sk_patch26.py)

`origLine` is the 1.x line (`SkTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace SkGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SkTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SkTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): one employee aged 40 by annual wages, 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
-- every wage: health 5 % (2025: 4 %) lowers the base; above 43 983,32 the 25 / 30 / 35 % bands
-- RESUME 9 (sk_patch26_ncz.py): § 11 NCZD 2026 (21 / 91,8 / 51,6 x ŽM 284,13, ZD/3) raises the tax at 50 000 and lowers it at 10 000 / 30 000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [10000, 30000, 50000, 70000, 100000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [493, 3746, 8057, 12341, 20553]
#guard [10000, 30000, 50000, 70000, 100000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [552, 3869, 7983, 12249, 18744]
-- 100 000: social 9 399,73 + health 5 000 -> base 85 600,27; 19 % x 43 983,32 + 25 % x 16 365,89 + 30 % x 14 661,11
-- + 35 % x 10 589,95 = 20 553,12 (NCZD 0 at this base)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pitLine26 [] (hh 100000)).getObjValD TaxKernel.K.«detail».name).getObjValD TaxKernel.K.«incomeTax_cents».name == toJson (2055312 : Int)
#guard SkTax26.schedY 2026 == Schedule.ofList [(0, 1900), (4398332, 2500), (6034921, 3000), (7501032, 3500)]
#guard SkTax26.schedY 2025 == SkTax.sched
-- 2025 lines through the copy are the 1.x lines
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard copyLine [] (hh 70000) == origLine [] (hh 70000)



/-! RESUME 9 guards: § 11 NCZD and spouse 2026 (ZDP at slovakia-law HEAD, version 1. 1. 2026), max VZ 16 764 (B). -/
-- 20 000 <= 91,8 x 284,13 = 26 083,13: 21 x 284,13 = 5 966,73; 30 000: 51,6 x 284,13 = 14 661,11 - 10 000 = 4 661,11
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [SkTax26.nczTaxpayerY 2026 2000000, SkTax26.nczTaxpayerY 2026 3000000] == [596673, 466111]
#guard [SkTax26.nczTaxpayerY 2025 2000000, SkTax26.nczTaxpayerY 2025 3000000] == [SkTax.nczTaxpayer 2000000, SkTax.nczTaxpayer 3000000]
-- spouse: ZD 50 000 > 154,8 x ŽM: 70,8 x 284,13 = 20 116,40 - 16 666,67 = 3 449,73; ZD 30 000, own 1 000: 5 455,30 - 1 000
#guard [SkTax26.nczSpouseY 2026 5000000 0, SkTax26.nczSpouseY 2026 3000000 100000] == [344973, 445530]
-- year boundary: ZD 45 000 is above 2026's 154,8 x ŽM (43 983,32) but below 2025's 176,8 x 273,99 (48 441,43)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard SkTax26.nczSpouseY 2025 4500000 0 == SkTax.nczSpouse 4500000 0 && SkTax.nczSpouse 4500000 0 == 526061
#guard SkTax26.nczSpouseY 2026 4500000 0 == 2011640 - 1500000
#guard SkTax26.socMaxMonthlyFor 2026 == 1676400 && SkTax26.socMaxMonthlyFor 2025 == 1573000
#guard jsonIncomeTax (pitLine26 [] (hh 250000)) == 67100

end SkGlobal.Y2026
