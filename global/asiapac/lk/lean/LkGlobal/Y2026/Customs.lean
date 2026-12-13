import LkGlobal.Customs
import TaxKernel.Keys

/-! # Sri Lanka 2026: customs import duties (5123; builder 6, research reviewer M5 lk 7, grade B)

WTO IDB applied tariff notified by Sri Lanka for 2026 against 2025 (reviewer M5): 2710.12.90, 2710.19.30, 2710.19.90 (other
light and medium oils) 20 -> 30 %; 3004.90.15, 3004.90.19 (medicaments, retail) 15 -> 10 %; 8703.23 national lines
87032330-87032398 (cars 1 500-3 000 cm3) 20 -> 30 % (87032310/20, with a per-unit alternative, are not modelled). Every
other modelled line equal. The tariff gazette and its effective date were not read: the 2026 rates are applied to every
event of 2026 (grade B). Preferential rates as in 2025. -/

namespace LkGlobal.Y2026
open TaxKernel TaxKernel.Global LkGlobal.Customs

def idb26 : List (HsCode × Int) :=
  [("27101290", 3000), ("27101930", 3000), ("27101990", 3000), ("30049015", 1000), ("30049019", 1000)]

def rate26 (hs : HsCode) : Option Int :=
  if (HsCode.ofText "870323").covers hs && !(hs == HsCode.ofText "87032310") && !(hs == HsCode.ofText "87032320") then some 3000
  else (idb26.find? (·.1 == hs)).map (·.2)

def tariff26 : TariffRule :=
  { tariff with
    lines := tariff.lines.map fun l => match rate26 l.hs with
      | some r => { l with adValoremBp := r, statute := s!"{l.hs}: {r / 100}.0% (WTO IDB 2026; 2025: {l.adValoremBp / 100}.0%)" }
      | none => l,
    statute := "customs tariff of Sri Lanka as notified to the WTO IDB for 2026 (reviewer M5: rates differ from 2025 on 2710.12.90, 2710.19.30, 2710.19.90, 3004.90.15/19 and 8703.23; gazette and effective date not read: B)" }

/-- 2 Dec 2026: Revenue Protection Order 01/2026 (Gazette Extraordinary 2478/03, customs.gov.lk
gz08.pdf), Annexure II items 21 and 22, from 1 April 2026: no customs import duty on "personal items (including gifts)
worth not more than Rs. 20,000 subject to approval of the Director General of Customs" and on "samples in relations to
business worth not more than Rs. 60,000" under his terms. The basket line states the approval in `customsRelief`
(`personalGiftApproved` | `businessSampleApproved`); the value is `customsValue` (else `amount`). -/
def reliefOk (it : Lean.Json) : Bool :=
  let r := (it.getObjValAs? String "customsRelief").toOption.getD ""
  let v := match (it.getObjValAs? Int "customsValue").toOption with
    | some x => x
    | none => (it.getObjValAs? Int "amount").toOption.getD 0
  let d := (it.getObjValAs? String "date").toOption.getD ""
  (d == "" || !(d < "2026-04-01")) && ((r == "personalGiftApproved" && v ≤ 20000) || (r == "businessSampleApproved" && v ≤ 60000))

def relieved (g : CanonGlobal) : CanonGlobal :=
  match g.raw.getObjValAs? (Array Lean.Json) "consumption" with
  | .ok arr => { g with raw := g.raw.setObjVal! TaxKernel.K.«consumption».name (Lean.Json.arr (arr.filter (fun it => !reliefOk it))) }
  | .error _ => g

def customs26base : Family := customsFamily [tariff26] "5123 customs import duty (WTO IDB 2025)"
def customs26 : Family := { customs26base with run := fun a g p => customs26base.run a (relieved g) p }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff26.lines.find? (·.hs == HsCode.ofText "27101290")).map (·.adValoremBp) == some 3000
#guard (tariff.lines.find? (·.hs == HsCode.ofText "27101290")).map (·.adValoremBp) == some 2000
#guard (tariff26.lines.find? (·.hs == HsCode.ofText "30049015")).map (·.adValoremBp) == some 1000
#guard (tariff.lines.find? (·.hs == HsCode.ofText "30049015")).map (·.adValoremBp) == some 1500
#guard (tariff26.lines.find? (·.hs == HsCode.ofText "87032352")).map (·.adValoremBp) == some 3000
#guard (tariff.lines.find? (·.hs == HsCode.ofText "87032352")).map (·.adValoremBp) == some 2000
-- unchanged lines keep their 2025 rate (0901.21 20 %), and exactly 19 lines change
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (tariff26.lines.find? (·.hs == HsCode.ofText "090121")).map (·.adValoremBp) == some 2000
#guard ((tariff.lines.zip tariff26.lines).filter (fun (a, b) => a.adValoremBp != b.adValoremBp)).length == 19

end LkGlobal.Y2026
