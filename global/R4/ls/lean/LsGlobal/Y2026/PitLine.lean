import LsGlobal.Model
import LsGlobal.Y2026.Pit.Basic

/-! # Lesotho 2026 key (year of assessment 2026/27, 1.4.2026-31.3.2027): the PIT line

A 2026-only copy of the 1.x model (copy check diff=0 before patching) with the
2026/27 amounts (patched `-- Y2026`): RSL Guide on Taxation of Employment Income 26-27 (official
guide; pit): chargeable income to M 6,480 a month at 20 % and the excess at 30 % (25-26: M 6,170),
non-refundable personal tax credit M 1,020 a month (25-26: M 970); employees earning M 5,100 a month or less pay no tax.
Legal Notice 24 of 2026, regs. 1, 3 and 4, effective 1 April 2026: annual band M77,760 and annual personal credit M12,240. -/

namespace LsGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LsTax.country.computeWith args c).toJson

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LsTax26.country.computeWith args c).toJson

/-- The line as of key 2026; a non-object (a company line without a household) is passed on unchanged. -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! "year" (toJson (2026 : Int))
  | _ => j
#guard at2026 Json.null == Json.null

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def pitEvidence26 : String :=
  "RSL Guide on Taxation of Employment Income 26-27 (official guide): 20 % to M 6,480 a month, 30 % above (25-26: M 6,170), non-refundable personal tax credit M 1,020 a month (25-26: M 970), no tax at M 5,100 a month or less; rates unchanged; annual band and credit: Legal Notice 24 of 2026, regs. 1, 3 and 4, effective 1 April 2026"

def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
#guard LsTax26.band == 77760 && LsTax.band == 74040 -- after patch
#guard LsTax26.credit == 12240 && LsTax.credit == 11640 -- after patch
-- wages 120,000: 2026 20 % of 77,760 + 30 % of 42,240 - 12,240 = 15,984; 2025 14,808 + 13,788 - 11,640 = 16,956
#guard (jsonIncomeTax (pitLine26 [] (hh 120000)), jsonIncomeTax (origLine [] (hh 120000))) == (15984, 16956) -- after patch
-- M 5,000 a month (60,000): no tax in 2026 (credit 12,240 > 12,000), 360 in 2025
#guard (jsonIncomeTax (pitLine26 [] (hh 60000)), jsonIncomeTax (origLine [] (hh 60000))) == (0, 360) -- after patch

end LsGlobal.Y2026
