import AtGlobal.Model
import AtGlobal.Y2026.Pit.Household
import TaxKernel.Keys

/-! # Austria 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 parameters patched in
`Y2026/Pit/Params.lean`: `yp2026`, `ypOf 2026`, by build/b2/at_patch26.py)

`origLine` is the 1.x line (`AtTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace AtGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (AtTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (AtTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): one employee aged 40 by annual wages, and one pensioner aged 70, 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def hp (p : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (70 : Nat)), ("pension", p)]])]
-- § 33 Abs. 1 brackets and VAB: at 60 000 the tax falls by 0,2 x 231 + 0,1 x 375 + 0,1 x 622 + 9 (VAB) = 155
-- RESUME 9 (at_patch26_alv.py): AMPFG § 2a bands 2026: 30 000 / 14 = 2 143 a month is 0 % AV in 2026 (to 2 225), 1 % in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [30000, 60000, 120000, 300000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [663, 8142, 28267, 109862]
#guard AtTax26.yp2026.avStep1 == 222500 && AtTax26.yp2026.avStep3 == 263000 && (AtTax26.ypOf 2025).avStep1 == 207400
#guard ((pitLine26 [] (hh 30000)).getObjValD TaxKernel.K.«employeeSocial».name).compress == "4493"
#guard ((origLine [] (hh 30000)).getObjValD TaxKernel.K.«employeeSocial».name).compress == "4793"
#guard ((pitLine26 [] (hh 26000)).getObjValD TaxKernel.K.«employeeSocial».name) == ((origLine [] (hh 26000)).getObjValD TaxKernel.K.«employeeSocial».name)
#guard [30000, 60000, 120000, 300000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [684, 8297, 29027, 110713]
-- ASVG Höchstbeitragsgrundlage 231 a day: social contributions up only above the 2025 ceiling (120 000), equal below
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((pitLine26 [] (hh 120000)).getObjValD TaxKernel.K.«employeeSocial».name).compress == "17393"
#guard ((origLine [] (hh 120000)).getObjValD TaxKernel.K.«employeeSocial».name).compress == "16188"
#guard ((pitLine26 [] (hh 60000)).getObjValD TaxKernel.K.«employeeSocial».name) == ((origLine [] (hh 60000)).getObjValD TaxKernel.K.«employeeSocial».name)
-- § 33 Abs. 6 PAB and Abs. 8 pensioners' SV-Rückerstattung
-- ASVG § 73 Abs. 1 Z 1 at 2026-01-01: "in der Höhe von 6%" for all 2026 months; kvPenOld=600 → KV rises by €77,
-- reducing taxable pension income and hence tax (more negative tax at 20 000, lower at 26 000).
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [20000, 26000].map (fun w => jsonIncomeTax (pitLine26 [] (hp w))) == [-446, 634]
#guard [20000, 26000].map (fun w => jsonIncomeTax (origLine [] (hp w))) == [-352, 716]
-- below every changed amount the SV-Rückerstattung is 55 % of the contributions: equal in both years
#guard jsonIncomeTax (pitLine26 [] (hh 15000)) == jsonIncomeTax (origLine [] (hh 15000))

end AtGlobal.Y2026
