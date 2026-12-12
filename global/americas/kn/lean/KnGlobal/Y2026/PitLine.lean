import KnGlobal.Pit
import KnGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # Saint Kitts and Nevis 2026: the PIT line (employee contributions) and the stacked family (builder B15)

A 2026-only copy of the 1.x model (y2026/tools/pit_copy.py, `Y2026/Pit/`; copy check diff=0 before patching): the Housing
and Social Development Levy on employees uses the Act 14 of 2025 threshold ($27,040 a year, XCD 2,253.33 a month) for the
whole of 2026 (the 2025 model weights 2025 six months at $23,400 and six at $27,040); rates and bands unchanged; employee
social security 5 % to XCD 6,500 a month unchanged (Deloitte St Kitts and Nevis Highlights 2026, updated January 2026;
Budget Address 2026: no rate change; research kn pit, reviewer R16, B). No tax on individuals' income (Income Tax Act
Cap. 20.22 s. 3 (3)). Patched `-- Y2026` in `Y2026/Pit/Basic.lean` (hsdlPerson). -/

namespace KnGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (KnTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (KnTax26.country.computeWith args c).toJson

/-- The line as of tax year 2026; a non-object (a company line without a household) is passed on unchanged. -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def pitEvidence26 : String :=
  "HSDL Act Cap. 20.21 s. 3 (2) as amended by Act 14 of 2025: employee threshold $27,040 a year (XCD 2,253.33 a month) for the whole of 2026, bands and rates (3.5 % to 6,500 a month, 10 % to 8,000, 12 % above) unchanged; Social Security Regs Sched. 1 Part I: employee 5 % to XCD 6,500 a month unchanged (Deloitte KN Highlights 2026; Budget Address 2026: no rate change; research kn pit, reviewer R16, B; builder B15)"

/-- The stacked family rebuilt on this key's PIT (the copy; PATTERN 2: never `.same`): no tax on individuals' income, so
nothing is due in either year. -/
def capF26 : Family :=
  stackFamily (fun args c => jsonIncomeTax ((KnTax26.country.computeWith args c).toJson))
    "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax); 2026: no tax on individuals' income (Income Tax Act Cap. 20.22 s. 3 (3))"

def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
def es (j : Json) : Int := (j.getObjValAs? Int "employeeSocial").toOption.getD (-1)
-- the levy alone: a wage between the thresholds ($25,000) pays half a year's levy in 2025 (437) and a full year's none in 2026
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard KnTax26.hsdlPerson { wages := 25000 } == 0 && KnTax.hsdlPerson { wages := 25000 } == 437 -- after patch
-- wage 60,000: 2026 one year at $27,040 = 2,100 (equal to the 2025 weighted 2,100: both thresholds below the wage)
#guard KnTax26.hsdlPerson { wages := 60000 } == 2100 && KnTax.hsdlPerson { wages := 60000 } == 2100
-- HSDL Act Cap. 20.21 s. 14: levy paid into the Consolidated Fund; employeeSocial records social security alone.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (es (pitLine26 [] (hh 25000)), es (origLine [] (hh 25000))) == (1250, 1250)
#guard jsonIncomeTax (pitLine26 [] (hh 60000)) == 2100

end KnGlobal.Y2026
