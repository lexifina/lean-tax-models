import CnhkGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead
import CnhkGlobal.FamilyIds

/-!
# Hong Kong 2026/27: qualifying debt instruments in the profits tax (1200), IRO (Cap. 112) ss. 14A and 26A

Source: global-law hong-kong/national/acts/cap-112 (DoJ bulk files, record to 2026-08-01; ss. 14A, 26A last changed by
21 of 2025, in force 2025-06-06).
* s. 14A (1B): "interest paid or payable on a debt instrument issued on or after 1 April 2018; and (b) any gain or profit
  on the sale or other disposal, or on the redemption ... are not chargeable to tax under this Part"; (1C) not for an
  associate of the issuer.
* s. 14A (1): interest and gains on a medium term or short term debt instrument "are chargeable to tax under this Part at
  one-half of the rate specified in Schedule 1 or Schedule 8" (corporations: 16.5 % / 2 = 8.25 %); (1A) not for an
  associate of the issuer of a medium term instrument issued on or after 25 March 2011 or of a short term instrument.
  These profits are not "section 14 assessable profits", so the Sch. 8B two-tier rate does not reach them.
* s. 26A (1) (h)-(i): interest and gains on a long term debt instrument (issued 5 March 2003 to 31 March 2018, 7 years
  or more) are not included in profits; (1B) not for an associate when issued on or after 25 March 2011.
* Not modelled: s. 14A (7) (losses on post-2018 instruments not set off), whether an instrument meets the s. 14A (4)
  definition (input).

Input (company): `qdiIncome` [{`amount` (interest and gains, included in `profit`), `issueDate` YYYY-MM-DD (default
2018-04-01), `term` short | medium | long (default medium; used for instruments issued before 1 April 2018),
`associate` (default false)}]. Absent: every line as before.
-/

namespace CnhkGlobal.Y2026.Qdi
open TaxKernel TaxKernel.Global

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def items (g : CanonGlobal) : List Lean.Json :=
  if g.entity != .company then [] else (TaxKernel.K.«qdiIncome».arr (cj g)).toList

/-- 0 = not chargeable (s. 14A (1B) or s. 26A (1) (h)-(i)), 1 = half rate (s. 14A (1)), 2 = ordinary. -/
def treat (j : Lean.Json) : Nat :=
  let d := TaxKernel.K.«issueDate».str j "2018-04-01"
  let a := TaxKernel.K.«associate».bool j
  let t := TaxKernel.K.«term».str j "medium"
  if !(d < "2018-04-01") then (if a then 2 else 0)
  else if t == "long" then (if a && !(d < "2011-03-25") then 2 else if d < "2003-03-05" then 1 else 0)
  else if t == "short" then (if a || d < "2011-03-25" then 2 else 1)
  else (if a && !(d < "2011-03-25") then 2 else 1)

def sumOf (g : CanonGlobal) (k : Nat) : Int :=
  ((items g).filter (fun j => treat j == k)).foldl (fun s j => s + pos (TaxKernel.K.«amount».int j)) 0

def note (e h : Int) : String :=
  s!"; IRO s. 14A (1B), s. 26A (1) (h)-(i): qualifying debt instrument interest and gains {e} not chargeable; s. 14A (1): {h} charged at one-half of the Sch. 8 rate (separate charge), outside the Sch. 8B section 14 assessable profits"

def halfCharge (h : Int) : Charge :=
  charge .cit "Profits tax at the concessionary rate (qualifying debt instruments)" h id (fun b => divR .down (825 * b) BP)
    (statute := "IRO (Cap. 112) s. 14A (1): medium and short term debt instruments \"at one-half of the rate specified in Schedule 1 or Schedule 8\" (16.5 % / 2 = 8.25 %)")

/-- The 2026 profits tax family: the 2025 family's charges, with the QDI rules on `qdiIncome`. -/
def family : Family :=
  { name := "1200 corporate income tax and withholding", id := some CnhkGlobal.FamilyIds.fam1200CorporateIncomeTaxAndWithholding, covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      let co0 := Corporate.companyAfterRetirementRecords g
      let e := sumOf g 0
      let h := sumOf g 1
      let co := if e + h == 0 then co0 else { co0 with exemptIncome := co0.exemptIncome + e + h }
      let st := Corporate.citStatute ++ Corporate.employerMpfStatute g ++ Corporate.rorEmployerRefundStatute g
      [Corporate.sch43 g (Corporate.cit.citCharge co (if e + h == 0 then st else st ++ note e h))]
      ++ (if h == 0 then [] else [halfCharge h])
      ++ Corporate.wht.charges g.company
      ++ Corporate.royaltyCharges g }

private def q (d t : String) (a : Bool) : Lean.Json :=
  Lean.Json.mkObj [("amount", Lean.toJson (400000 : Int)), ("issueDate", Lean.toJson d), ("term", Lean.toJson t),
    ("associate", Lean.toJson a)]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard treat (q "2020-06-01" "medium" false) == 0
#guard treat (q "2020-06-01" "medium" true) == 2
#guard treat (q "2015-01-01" "medium" false) == 1
#guard treat (q "2015-01-01" "medium" true) == 2
#guard treat (q "2010-01-01" "medium" true) == 1
#guard treat (q "2012-01-01" "short" false) == 1
#guard treat (q "2012-01-01" "long" false) == 0
#guard (halfCharge 400000).due == 33000
-- profit 3,000,000 with 400,000 half-rate QDI profits: 2,600,000 two-tier = 165,000 + 99,000; 400,000 x 8.25 % = 33,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard Corporate.cit.citTax { profit := 3000000, exemptIncome := 400000 } == 264000

end CnhkGlobal.Y2026.Qdi
