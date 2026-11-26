import GdGlobal.Pit
import GdGlobal.Y2026.Pit.Basic

/-! # Grenada 2026: the PIT line

A 2026-only copy of the 1.x model (copy check diff=0 before patching) with the
employee's National Insurance contribution at 6.25 % (patched `-- Y2026`): National Insurance
(Collection of Contributions) Regulations Cap. 205, Schedule Part II as amended by S.R.O. 43 of 2023, row "January 1,
2026: 6.25 %" (6 % in 2025); maximum insurable earnings $5,200 a month (Part III) unchanged. Income tax (Fifth Schedule,
s. 42A allowance) unchanged: pit. The 1.x model has no year, so the patched copy serves only
`pitLine26`. -/

namespace GdGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (GdTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (GdTax26.country.computeWith args c).toJson

/-- The line as of tax year 2026; a non-object (a company line without a household) is passed on unchanged. -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def pitEvidence26 : String :=
  "NI (Collection of Contributions) Regs Cap. 205 Schedule Part II as amended by S.R.O. 43 of 2023: employee 6.25 % from 1 January 2026 (6 % in 2025), maximum insurable earnings $5,200 a month (Part III) unchanged; Income Tax Act Cap. 149 Fifth Schedule (10 % to $24,000, 28 % above) and s. 42A allowance $36,000 unchanged: Budget Statement 2026 and Mid-Year Review 2026 introduce no income-tax measure, no Income Tax order in the 2024-25 S.R.O. lists (pit, B)"

def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
def ni (j : Json) : Int := (j.getObjValAs? Int "employeeSocial").toOption.getD (-1)
-- the patched value: 6.25 % vs 6 % of $5,200 a month (the ceiling): 325 vs 312 a month
#guard GdTax26.niMonth 5200 == 325 && GdTax.niMonth 5200 == 312
-- wages 36,000 a year (3,000 a month): NI 187 x 12 = 2,244 in 2026 (6.25 % of 3,000 = 187.5, rounded down), 180 x 12 = 2,160 in 2025
#guard (ni (pitLine26 [] (hh 36000)), ni (origLine [] (hh 36000))) == (2244, 2160)
-- above the ceiling: 325 x 12 = 3,900 vs 312 x 12 = 3,744
#guard (ni (pitLine26 [] (hh 120000)), ni (origLine [] (hh 120000))) == (3900, 3744)
-- income tax unchanged: wages 120,000: chargeable 84,000: 2,400 + 28 % of 60,000 = 19,200 in both years
#guard (jsonIncomeTax (pitLine26 [] (hh 120000)), jsonIncomeTax (origLine [] (hh 120000))) == (19200, 19200)

end GdGlobal.Y2026
