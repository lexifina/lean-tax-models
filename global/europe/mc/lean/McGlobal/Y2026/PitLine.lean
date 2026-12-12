import McGlobal.Model
import McGlobal.Y2026.Pit.Basic
import TaxKernel.Keys

/-! # Monaco 2026: the PIT line (employee contributions; builder B15)

A 2026-only copy of the 1.x model (y2026/tools/pit_copy.py, `Y2026/Pit/`; copy check diff=0 before patching) with the 2026
ceilings (patched `-- Y2026` in `Y2026/Pit/Basic.lean`). Caisses Sociales de Monaco tables (official; research mc pit,
reviewer R19, B): the ceilings and the CAR variable rate change every 1 October, the unemployment ceiling every 1 January.
2026 = January-September under the 1.10.2025 values + October-December under the 1.10.2026 values (as the 2025 model
splits 2025): CAR EUR 6,112 then 6,276 a month; unemployment EUR 16,020 (2025: 15,700); CMRC Tranche A EUR 3,971 then
4,067. Employee rates unchanged (CAR 6.85 %, unemployment 2.40 %, CMRC 40 % of 10.02 % TA / 24.29 % TB). No Monegasque
income tax on residents' wages (French nationals: French tax, not modelled). -/

namespace McGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (McTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (McTax26.country.computeWith args c).toJson

/-- The line as of tax year 2026; a non-object (a company line without a household) is passed on unchanged. -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def pitEvidence26 : String :=
  "Caisses Sociales de Monaco tables (official): employee rates unchanged (CAR 6.85 %, unemployment 2.40 %, CMRC 4.008 % TA / 9.716 % TB); ceilings: CAR EUR 6,112 (from 1.10.2025) and 6,276 (from 1.10.2026), unemployment EUR 16,020 from 1.1.2026, CMRC Tranche A EUR 3,971 and 4,067; no Monegasque income tax on residents' wages (research mc pit, reviewer R19, B; builder B15)"

def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
def es (j : Json) : Int := (j.getObjValAs? Int "employeeSocial").toOption.getD (-1)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard McTax26.p1.car == 6112 && McTax26.p2.car == 6276 && McTax26.p1.unemp == 16020 && McTax26.p2.ta == 4067 -- after patch
-- below every ceiling (EUR 30,000 a year) nothing changes; at EUR 100,000 the higher ceilings raise the contributions
#guard es (pitLine26 [] (hh 30000)) == es (origLine [] (hh 30000)) -- after patch
-- CAR up (higher ceiling); CMRC down: a higher Tranche A ceiling moves wages from TB (9.716 %) to TA (4.008 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard McTax26.car 100000 > McTax.car 100000 && McTax26.cmrc 100000 < McTax.cmrc 100000 -- after patch
#guard McTax26.unemp 200000 > McTax.unemp 200000 -- after patch
#guard es (pitLine26 [] (hh 100000)) > es (origLine [] (hh 100000)) -- after patch
#guard jsonIncomeTax (pitLine26 [] (hh 100000)) == 0

end McGlobal.Y2026
