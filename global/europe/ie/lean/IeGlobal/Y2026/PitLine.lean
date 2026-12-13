import IeGlobal.Model
import IeGlobal.Y2026.Pit.Household
import TaxKernel.Keys

/-! # Ireland 2026: the PIT line (the 1.x model copied by y2026/tools/pit_copy.py; 2026 parameters patched in
`Y2026/Pit/Params.lean` (`yp2026`, `ypFor 2026`) by build/b2/ie_patch26.py)

`origLine` is the 1.x line (`IeTax.country`); `copyLine` the copy with the year the line gives (for every year but 2026
byte-identical to `origLine`); `pitLine26` the 2026 model's PIT (tax year 2026 whatever the line says). -/

namespace IeGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (IeTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (IeTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md section 7): a single employee aged 40 by annual wages, 2026 against 2025. -/
def hh (w : Nat) : Json := Json.mkObj [("id", "a"), ("adults", Json.arr #[Json.mkObj [("age", (40 : Nat)), ("wages", w)]])]
def det (j : Json) (k : String) : String := ((j.getObjValD TaxKernel.K.«detail».name).getObjValD k).compress
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (pitLine26 [] (hh w))) == [2433, 8233, 21631]
#guard [30000, 50000, 80000].map (fun w => jsonIncomeTax (origLine [] (hh w))) == [2446, 8246, 21644]
-- USC 50 000: 12 012 x 0,5 % + 16 688 x 2 % + 21 300 x 3 % = 60,06 + 333,76 + 639,00 = 1 032,82
-- (2025: 60,06 + 15 370 x 2 % + 22 618 x 3 % = 1 046,00)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 50000)) "uscCents" == "103282" && det (origLine [] (hh 50000)) "uscCents" == "104600"
-- PRSI A1 50 000 (961,54 a week): 39 x 4,2 % + 13 x 4,35 % = 2 118,75 (2025: 4,1 % / 4,2 % -> 2 062)
#guard det (pitLine26 [] (hh 50000)) "prsiClassA1Cents" == "211875" && ((origLine [] (hh 50000)).getObjValD TaxKernel.K.«employeeSocial».name).compress == "2063"
-- income tax unchanged (bands and credits as in 2025): equal in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard det (pitLine26 [] (hh 50000)) "incomeTaxCents" == det (origLine [] (hh 50000)) "incomeTaxCents"
-- the 8 % band starts at 70 044 in both years: USC at 80 000 = 60,06 + 333,76 + 1 240,32 + 796,48 = 2 430,62 (2025: 2 443,80)
#guard det (pitLine26 [] (hh 80000)) "uscCents" == "243062" && det (origLine [] (hh 80000)) "uscCents" == "244380"

end IeGlobal.Y2026
