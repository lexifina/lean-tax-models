import ChGlobal.Model
import ChGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # Switzerland (Zürich) 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 parameters patched in
`Y2026/Pit/Params.lean`: `fed2026`, `fedFor 2026`, by build/b2/ch_patch26.py)

`origLine` is the 1.x line (`ChTax.country`); `copyLine` the copy with the year the line gives (for every year but
2026 byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace ChGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (ChTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (ChTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): a single employee aged 40 in the City of Zürich by annual wages, 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def det (j : Json) (k : String) : Int := (((j.getObjValD TaxKernel.K.«detail».name).getObjValD k).getInt?).toOption.getD 0
-- 100 000: DBG on 85 800: 1 502,95 (row 82 100) + 37 x 6,60 = 1 747,15; StG ZH § 35 on 84 700: 100 + 144 + 320 +
-- 485 + 672 + 917 + 1 408 + 8 300 x 9 % = 4 793; Kanton 95 % = 4 553,35; City 119 % = 5 703,67
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 100000)) "fedTaxRp" == 174715
#guard det (pitLine26 [] (hh 100000)) "zhSimpleTaxRp" == 479300 && det (pitLine26 [] (hh 100000)) "cantonTaxRp" == 455335
#guard [60000, 100000, 200000, 1000000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [4693, 12028, 40562, 346437]
#guard [60000, 100000, 200000, 1000000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [4794, 12256, 41143, 350064]
-- the DBG rows reproduce the table rule: 2026 row at 794 000 is 11,5 % flat
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ChTax26.fedSingleRows2026.getLast? == some ⟨794000, 9131000, 1150⟩
-- top-up (build/b2/ch_patch26_married.py): DBG Art. 36 Abs. 2 married tariff 2026; one earner of 200 000, DBG taxable
-- 174 000: 2026 5 692.00 + 216 x 13.00 = 8 500.00 (2025: 5 686.00 + 217 x 13.00 = 8 507.00); 11.5 % flat at the top
def cp (w : Nat) : Json := Json.mkObj [("id", "m"), ("married", true), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)], Json.mkObj [("age", (40 : Nat)), ("wages", (0 : Nat))]])]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (cp 200000)) "fedTaxRp" == 850000 && det (origLine [] (cp 200000)) "fedTaxRp" == 850700
#guard det (pitLine26 [] (cp 1200000)) "fedTaxRp" == det (origLine [] (cp 1200000)) "fedTaxRp"
#guard ChTax26.fedMarriedRows2026.getLast? == some ⟨941400, 10826100, 1150⟩
#guard jsonIncomeTax (pitLine26 [] (hh 0)) == jsonIncomeTax (origLine [] (hh 0))

end ChGlobal.Y2026
