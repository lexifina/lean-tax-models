import SzTax.Legacy
import TaxKernel.Global
import SzGlobal.Y2026.Pit.Basic

/-! # Eswatini 2026: the PIT line (pit)

The 1.x model (`SzTax`) is the year of assessment 2025/26 (1 July 2025 - 30 June 2026), the model's key 2025; key 2026 is
the year 2026/27. Its amounts are year-less constants, so the copy (namespace `SzTax26`, by
) is a 2026-only module patched; `copyLine` sends 2026 lines to it
and every other year to the 1.x line (`origLine`).

2026/27 changes (pit): ENPF (Statutory Contributions) Regulations 2025 (Legal Notice No. 5 of 2025) reg. 2
(1) (b)-(c), as reproduced by the Fund: the employee's 5 % on wages up to E4,300 a month in calendar 2026 and E4,600 in
2027, so July-December 2026 at E4,300 and January-June 2027 at E4,600 (2025/26: E4,000 then E4,300). Rates (20-33 %),
the rebate (E8,200; E10,900 over 60) and the 10 % on dividends and interest: unchanged (PwC Eswatini, last reviewed
17.11.2026). -/

namespace SzGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SzTax.country.computeWith args c).toJson

def copy26 (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (SzTax26.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => if c.year == 2026 then copy26 args j else origLine args j

/-- The line as of tax year 2026. A company line without a household has no PIT line (`Canon.raw` = `null`): it is
passed on unchanged (PATTERN.md, at2026 form). -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null
#guard (at2026 (Json.mkObj [("id", "a")])).getObjValD "year" == toJson (2026 : Int)

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

end SzGlobal.Y2026
