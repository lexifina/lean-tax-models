import TtGlobal.Pit
import TtGlobal.Y2026.Pit.Basic

/-! # Trinidad and Tobago 2026: the PIT line (a 2026-only copy of the 1.x model,
patched NIS 16.2 % from 5.1.2026). The 1.x model has no year, so the patched copy serves
only `pitLine26` (copy check diff=0 before patching). -/

namespace TtGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (TtTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (TtTax26.country.computeWith args c).toJson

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

/-! Guards (PATTERN.md § 7): one employee aged 40, 2026 (`pitLine26`) against 2025 (`origLine`): (employeeSocial, income tax). -/
def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
-- class VII (1 153 a week): 52 x 65.30 = 3 395.60 (2025: 52 x 53.20); class XVI: 52 x 169.50 = 8 814 (2025: 7 181.20)
#guard ((pitLine26 [] (hh 60000)).getObjValD "employeeSocial", (origLine [] (hh 60000)).getObjValD "employeeSocial") == (toJson (3396 : Int), toJson (2766 : Int))
#guard ((pitLine26 [] (hh 200000)).getObjValD "employeeSocial", (origLine [] (hh 200000)).getObjValD "employeeSocial") == (toJson (8814 : Int), toJson (7181 : Int))
-- 70 % of the higher NIS is deductible: income tax 26 387 (2025: 26 673); below the allowance nothing changes
#guard (jsonIncomeTax (pitLine26 [] (hh 200000)), jsonIncomeTax (origLine [] (hh 200000))) == (26387, 26673)
#guard jsonIncomeTax (pitLine26 [] (hh 60000)) == jsonIncomeTax (origLine [] (hh 60000))

end TtGlobal.Y2026
