import TaxKernel
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Romania 2026: interest on non-bank loans of the self-employed, Codul fiscal art. 68 alin. (5) lit. n)

Source: global-law romania, Legea 227/2015 art. 68 as in force 2026-06-30 (last changed by OUG 8/2026): deductible within
limits "n) dobânzi aferente împrumuturilor de la persoane fizice și juridice, altele decât instituțiile care desfășoară
activitatea de creditare cu titlu profesional, utilizate în desfășurarea activității, pe baza contractului încheiat între
părți, în limita nivelului dobânzii de referință a Băncii Naționale a României, pentru împrumuturile în lei, în vigoare la
data restituirii împrumutului și, respectiv, nivelul ratei dobânzii pentru împrumuturile în valută, prevăzută la art. 27
alin. (7) lit. b)". Art. 27 was repealed (record: "Abrogat.", 2019-01-20), so for foreign-currency loans the text names no
limit: the model leaves their interest deductible and says so.

`selfEmployment` is the net income from independent activity (after expenses): the interest above the limit is added back
to it before the PIT line runs (so the pfa tax, CAS and CASS follow).

Input (adult): `roNonBankLoans` [{`interest` (RON paid in the year), `principal` (RON lent, average), `currency` (default
RON), `bnrRateBp` (the BNR reference rate in force at repayment, basis points; without it the RON cap is not applied)}].
Absent: the line is passed on unchanged.
-/

namespace RoGlobal.Y2026.InterestCap
open TaxKernel Lean

def loans (a : Json) : List Json := (TaxKernel.K.«roNonBankLoans».arr a).toList

/-- Art. 68 (5) (n): interest above principal x the BNR rate (RON loans with a stated rate). -/
def excessOf (l : Json) : Int :=
  let cur := match l.getObjVal? TaxKernel.K.«currency».name with
    | .ok (.str s) => s
    | _ => "RON"
  if cur != "RON" then 0 else
  match l.getObjVal? TaxKernel.K.«bnrRateBp».name with
  | .ok _ => pos (TaxKernel.K.«interest».int l - divR .down (pos (TaxKernel.K.«principal».int l) * pos (TaxKernel.K.«bnrRateBp».int l)) 10000)
  | .error _ => 0

def addBack (a : Json) : Int := (loans a).foldl (fun s l => s + excessOf l) 0

/-- The household line with each adult's `selfEmployment` raised by the add-back (unchanged when there is none). -/
def adjust (j : Json) : Json :=
  let adults := (TaxKernel.K.«adults».arr j).toList
  if adults.all (fun a => addBack a == 0) then j else
  let adults' := adults.map fun a =>
    let x := addBack a
    if x == 0 then a else a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + x))
  j.setObjVal! TaxKernel.K.«adults».name (Json.arr adults'.toArray)

private def l1 : Json := Json.mkObj [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)),
  ("bnrRateBp", toJson (650 : Int))]
-- 20 000 paid on 200 000 at a 6,50 % reference rate: 13 000 deductible, 7 000 added back
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excessOf l1 == 7000
#guard excessOf (Json.mkObj [("interest", toJson (20000 : Int)), ("principal", toJson (200000 : Int)), ("currency", toJson "EUR"), ("bnrRateBp", toJson (650 : Int))]) == 0
#guard adjust (Json.mkObj [("id", toJson "x")]) == Json.mkObj [("id", toJson "x")]

end RoGlobal.Y2026.InterestCap
