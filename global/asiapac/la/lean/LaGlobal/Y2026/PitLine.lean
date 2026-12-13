import LaTax.Legacy
import TaxKernel.Global
import LaGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # Laos 2026: the PIT line (builder B16, research la pit, reviewer R14, B)

The 1.x model (`LaTax`) is calendar 2025: Law 67/NA for January-August, the amended Law on Income Tax (NA resolution
164/NA of 25.6.2025, art. 74: in force from 1.9.2025) from September. Its amounts are year-less constants, so the copy
(`Y2026/Pit/Basic.lean`, namespace `LaTax26`, by y2026/tools/pit_copy.py) is a 2026-only module patched by
build/bB16/la_patch26.py; `copyLine` sends 2026 lines to it and every other year to the 1.x line (`origLine`).

2026 (research la pit): the art. 38(1) scale of the amended law (0 % to LAK 2 500 000 a month, 5 % to 5 000 000, 10 % to
15 000 000, 15 % to 25 000 000, 20 % to 65 000 000, 25 % above; PwC Lao PDR, last reviewed 7.8.2026, the same scale) for
all twelve months; social security as the 1.x model (5.5 %, no ceiling: errata reviewer R14 reads a LAK 4 500 000 monthly
ceiling, a 2025 question left to the 2025-fix protocol). -/

namespace LaGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LaTax.country.computeWith args c).toJson

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LaTax26.country.computeWith args c).toJson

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

end LaGlobal.Y2026
