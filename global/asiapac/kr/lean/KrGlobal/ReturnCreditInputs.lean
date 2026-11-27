import KrGlobal.Transfers
import TaxKernel.Global2.MultiYear

/-! # Tax-return credit on inheritance and gifts, 2025 and 2026

상속세 및 증여세법 제69조(1)/(2): "제67조[제68조]에 따라 ... 과세표준을 신고한 경우",
"다음 각 호의 금액을 공제한 금액의 100분의 3에 상당하는 금액을 공제한다".
Held official versions and hashes
and transfer_articles_2026.json. National tax. No year-indexed figure is introduced.

`transfers[].krTimelyReturnCredit` states a return under art.67/68 and that the existing
charge includes every applicable credit/relief and has no art.74/75 deferred amount.
It supplies those legal conditions; filing and other reliefs are not inferred.
This credit does not resolve estate valuation, prior-gift aggregation or omitted deductions.
The existing complete cash-gift profile already includes art.69, and is never credited twice.
-/
namespace KrGlobal.ReturnCreditInputs
open TaxKernel TaxKernel.Global Lean

def claim (g : CanonGlobal) (c : Charge) : Bool :=
  let kind := if c.tax == Transfers.gift.name then "gift" else if c.tax == Transfers.inh.name then "inheritance" else ""
  if kind.isEmpty || (kind == "gift" && Transfers.statedCashGift25 g) then false else
  let rs := ((arrField g.raw "transfers").toList).filter fun j => strField j "kind" == kind
  rs.zipIdx.any fun (j, i) => c.event == s!"{kind} {i + 1}" && boolField j "krTimelyReturnCredit"

def applyCredit (g : CanonGlobal) (c : Charge) : Charge :=
  if (g.year == 2025 || g.year == 2026) && 0 < c.due && claim g c then
    let credit := divR .down (c.due * 3) 100
    if credit == 0 then c else
    { c with
      credit := c.credit + credit,
      due := c.due - credit,
      statute := c.statute ++ "; 상속세 및 증여세법 제69조 제1항ㆍ제2항: 3 % return credit; supplied filing, complete reliefs and no deferred amount" }
  else c

def wrapFamily (f : Family) : Family :=
  if f.name != "4300 상속세·증여세" then f else
    { f with run := fun args g previous => (f.run args g previous).map (applyCredit g) }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily, unsupported := fun args g =>
      let original := m.unsupported args g
      if (g.year == 2025 || g.year == 2026) && !g.transfers.isEmpty &&
          ((arrField g.raw "transfers").toList).all (fun j => boolField j "krTimelyReturnCredit") then
        original.filter fun s => !s.startsWith "신고세액공제 3 %"
      else original }
def dated (d : DatedModel) : DatedModel := { base := wrap d.base, years := d.years.map wrap }
end KrGlobal.ReturnCreditInputs
