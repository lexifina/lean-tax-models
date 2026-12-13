import LsGlobal.Model
import LsGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! # Lesotho 2026 key (year of assessment 2026/27, 1.4.2026-31.3.2027): the PIT line (builder B15)

A 2026-only copy of the 1.x model (y2026/tools/pit_copy.py, `Y2026/Pit/`; copy check diff=0 before patching) with the
2026/27 amounts (patched `-- Y2026` in `Y2026/Pit/Basic.lean`): RSL Guide on Taxation of Employment Income 26-27 (official
guide; research ls pit, reviewer R17, B): chargeable income to M 6,480 a month at 20 % and the excess at 30 % (25-26: M 6,170),
non-refundable personal tax credit M 1,020 a month (25-26: M 970); employees earning M 5,100 a month or less pay no tax.
Legal Notice 24 of 2026, regs. 1, 3 and 4, effective 1 April 2026: annual band M77,760 and annual personal credit M12,240. -/

namespace LsGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

def origLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c => (LsTax.country.computeWith args c).toJson

/-- Non-resident individual. ITA 1993 s. 73 (1): "A resident individual (other than a resident minor) is allowed a non
refundable personal credit"; s. 12 (2): "A non-resident individual taxpayer who lives permanently outside Lesotho but
who is employed full-time in Lesotho or who is engaged full-time in a business or trade in Lesotho, is subject to tax in
respect of his or her chargeable employment income and chargeable business income at the rate prescribed in the Second
Schedule." An adult with `resident = false` is taken as employed full-time in Lesotho: the Second Schedule rates, no
personal credit (the credit the 1.x copy took off is added back). s. 12 (1) (the standard rate for other non-residents)
needs a fact the input does not carry. -/
def nrCreditBack (c : HouseholdLine) : Int :=
  let js := TaxKernel.K.«adults».arr c.raw
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let nr (i : Nat) : Bool := match js[i]? with
    | some j => (match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false)
    | none => false
  sumInts ((c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    if !(nr i) then 0 else
    let ti := pos (a.wages + a.selfEmployment + a.pension + share c.rentalIncome i +
      pos (share c.interest i - LsTax26.interestExempt) - share c.pensionContributions i)
    min LsTax26.credit (LsTax26.sched.tax Rule.unitDown ti))

def copyLine (args : List String) (j : Json) : Json :=
  match parseCanon j with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let o := LsTax26.country.computeWith args c
    let b := nrCreditBack c
    let u := o.unsupported ++ ["non-resident individual: no personal credit (ITA s. 73 (1)); taken as employed full-time in Lesotho (s. 12 (2))"]
    (if b == 0 then o else { o with incomeTax := o.incomeTax + b, unsupported := u }).toJson

/-- The line as of key 2026; a non-object (a company line without a household) is passed on unchanged. -/
def at2026 (j : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! TaxKernel.K.«year».name (toJson (2026 : Int))
  | _ => j
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard at2026 Json.null == Json.null

def pitLine26 (args : List String) (j : Json) : Json := copyLine args (at2026 j)

def pitEvidence26 : String :=
  "RSL Guide on Taxation of Employment Income 26-27 (official guide): 20 % to M 6,480 a month, 30 % above (25-26: M 6,170), non-refundable personal tax credit M 1,020 a month (25-26: M 970), no tax at M 5,100 a month or less; rates unchanged; annual band and credit: Legal Notice 24 of 2026, regs. 1, 3 and 4, effective 1 April 2026"

def P (s : String) : Json := (Json.parse s).toOption.getD Json.null
def hh (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard LsTax26.band == 77760 && LsTax.band == 74040 -- after patch
#guard LsTax26.credit == 12240 && LsTax.credit == 11640 -- after patch
-- wages 120,000: 2026 20 % of 77,760 + 30 % of 42,240 - 12,240 = 15,984; 2025 14,808 + 13,788 - 11,640 = 16,956
#guard (jsonIncomeTax (pitLine26 [] (hh 120000)), jsonIncomeTax (origLine [] (hh 120000))) == (15984, 16956) -- after patch
-- M 5,000 a month (60,000): no tax in 2026 (credit 12,240 > 12,000), 360 in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (jsonIncomeTax (pitLine26 [] (hh 60000)), jsonIncomeTax (origLine [] (hh 60000))) == (0, 360) -- after patch
-- s. 73 (1): the same 120,000 for a non-resident: 15,984 + the 12,240 credit = 28,224
def hhNR (w : Nat) : Json := P ("{\"id\":\"a\",\"year\":2025,\"adults\":[{\"age\":40,\"resident\":false,\"wages\":" ++ toString w ++ "}],\"children\":[]}")
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard jsonIncomeTax (pitLine26 [] (hhNR 120000)) == 28224

end LsGlobal.Y2026
