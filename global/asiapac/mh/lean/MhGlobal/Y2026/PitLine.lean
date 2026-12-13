import MhTax.Legacy
import TaxKernel.Global
import MhGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # Marshall Islands 2026: the PIT line (builder B16, research mh pit, reviewer R9, A)

The 1.x model (`MhTax`) is calendar 2025 with two s. 103 (1) schedules (P.L. 2024-14 to September, P.L. 2025-34 from
1 October 2025) and the s. 103 (3) all-or-nothing exemption. Its amounts are year-less constants, so the copy
(`Y2026/Pit/Basic.lean`, namespace `MhTax26`, by y2026/tools/pit_copy.py) is a 2026-only module patched by
build/bB16/mh_patch26.py; `copyLine` sends 2026 lines to it and every other year to the 1.x line (`origLine`).

2026 (research mh pit): s. 103 (1) 8 % on the first $866.67 a month and 12 % above all year (P.L. 2025-34, effective
1.10.2025; re-enacted unchanged by P.L. 2026-68); s. 103 (3): January-March 2026 the cliff (wages of $693.33 a month or
less exempt, none above); from April 2026 (P.L. 2026-68, certified 1.4.2026) every employee is exempt on the first
$693.33 a month. The Act does not say whether the 8 % band is counted before or after the exemption: by default before
(8 % on $693.33-$866.67, 12 % above), switch `"mhExemption2026": "bandsOnNet"` for after. Social security (8 %)
unchanged. -/

namespace MhGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (MhTax.country.computeWith args c).toJson

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (MhTax26.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-- The line as of tax year 2026. A company line without a household has no PIT line (`HouseholdLine.raw` = `null`): it is
passed on unchanged (PATTERN.md, at2026 form). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD TaxKernel.K.«year».name == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

end MhGlobal.Y2026
