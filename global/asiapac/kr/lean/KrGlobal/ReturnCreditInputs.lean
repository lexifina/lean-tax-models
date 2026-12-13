import KrGlobal.Transfers
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead
import KrGlobal.FamilyIds

/-! # Tax-return credit on inheritance and gifts, 2025 and 2026

상속세 및 증여세법 제69조(1)/(2): "제67조[제68조]에 따라 ... 과세표준을 신고한 경우",
"다음 각 호의 금액을 공제한 금액의 100분의 3에 상당하는 금액을 공제한다".
Held official versions and hashes: global/owners/KR/sources/return_credit_2025.json
and transfer_articles_2026.json. National tax. No year-indexed figure is introduced.

`transfers[].krTimelyReturnCredit` states a return under art.67/68 and that the existing
charge includes every applicable credit/relief and has no art.74/75 deferred amount.
It supplies those legal conditions; filing and other reliefs are not inferred.
This credit does not resolve estate valuation, prior-gift aggregation or omitted deductions.
The existing complete cash-gift profile already includes art.69, and is never credited twice.
-/
namespace KrGlobal.ReturnCreditInputs
open TaxKernel TaxKernel.Global Lean

-- 상속세 및 증여세법 제69조 제1항·제2항 (2025/2026): 기한 내 신고서류 미제출(documentationHeld=false) 시 3% 공제 제외
def optOut (j : Json) : Bool :=
  (match j.getObjVal? TaxKernel.K.«krTimelyReturnCredit».name >>= Json.getBool? with
    | .ok false => true
    | _ => false)
  || (match j.getObjVal? TaxKernel.K.«documentationHeld».name >>= Json.getBool? with
    | .ok false => true
    | _ => false)
  || TaxKernel.K.«giftReturnStatus».str j == "credit_not_claimed"

-- 상속세 및 증여세법 제69조 제1항ㆍ제2항 (2025 법률 제20777호 / 2026 법률 제21065호):
-- 제67조(상속세)ㆍ제68조(증여세) 기한 내 신고 시 산출세액(제27조ㆍ제57조 가산액 포함)에서
-- 제58조 기납부세액공제 등 공제ㆍ감면액(제2호)을 뺀 금액의 100분의 3 공제.
-- 단, 직계비속 세대생략(grandchild) + 제47조 제2항 10년 이내 이전 증여는 제57조ㆍ시행령 제46조의3
-- 할증세액 산정이 미모델링이므로 krTimelyReturnCredit 명시 시 적용.
def hasPriorIn10y (j : Json) : Bool :=
  ((TaxKernel.K.«prior».arr j).toList).any fun p => TaxKernel.K.«yearsBefore».int p 99 <= 10

def eligible (kind : String) (j : Json) : Bool :=
  if optOut j then false
  else if kind == "gift" && TaxKernel.K.«relation».str j == "grandchild" && hasPriorIn10y j then
    TaxKernel.K.«krTimelyReturnCredit».bool j || TaxKernel.K.«documentationHeld».bool j
  else true

def claim (g : CanonGlobal) (c : Charge) : Bool :=
  let kind := if c.tax == Transfers.gift.name then "gift" else if c.tax == Transfers.inh.name then "inheritance" else ""
  if kind.isEmpty || (kind == "gift" && Transfers.statedCashGift25 g) then false else
  let rs := ((TaxKernel.K.«transfers».arr g.raw).toList).filter fun j => TaxKernel.K.«kind».str j == kind
  rs.zipIdx.any fun (j, i) => c.event == s!"{kind} {i + 1}" && eligible kind j

def applyCredit (g : CanonGlobal) (c : Charge) : Charge :=
  if (g.year == 2025 || g.year == 2026) && 0 < c.due && claim g c then
    let credit := divR .down (c.due * 3) 100
    if credit == 0 then c else
    { c with
      credit := c.credit + credit,
      due := c.due - credit,
      statute := c.statute ++ "; 상속세 및 증여세법 제69조 제1항ㆍ제2항: 기한 내 신고세액공제 3 %" }
  else c

def wrapFamily (f : Family) : Family :=
  if f.id != some KrGlobal.FamilyIds.fam4300 then f else
    { f with run := fun args g previous => (f.run args g previous).map (applyCredit g) }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily, unsupported := fun args g =>
      let original := m.unsupported args g
      if (g.year == 2025 || g.year == 2026) && !g.transfers.isEmpty &&
          ((TaxKernel.K.«transfers».arr g.raw).toList).all (fun j => eligible (TaxKernel.K.«kind».str j) j) then
        original.filter fun s => !s.startsWith "신고세액공제 3 %"
      else original }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.ReturnCreditInputs
