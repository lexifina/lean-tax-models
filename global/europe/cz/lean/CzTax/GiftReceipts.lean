import TaxKernel.Global.Types

namespace CzTax.GiftReceipts
open Lean TaxKernel TaxKernel.Global

private def resident (person : Json) : Bool :=
  boolField person "resident" true && strField person "residence" "CZ" == "CZ"

private def cashReceipt (person : Nat) (receipt : Json) : Bool :=
  strField receipt "kind" == "gift" && strField receipt "relation" == "unrelated" &&
  intField receipt "person" == Int.ofNat person && intField receipt "value" > 0 &&
  strField receipt "assetKind" "cash" == "cash" && intField receipt "homeValue" == 0 &&
  intField receipt "businessValue" == 0 && intField receipt "realPropertyValue" ≤ 0 &&
  !boolField receipt "estateTaxExempt" && !boolField receipt "czQualifyingCohabitation"

private def donor (receipt : Json) : Option Json :=
  match receipt.getObjValD "donorId" with
  | .str name => if name.isEmpty then none else some (.str name)
  | .num number => some (.num number)
  | _ => none

private def sameYearPrior (receipt : Json) : Int :=
  ((arrField receipt "prior").toList.filter (fun earlier => intField earlier "yearsBefore" (-1) == 0)).foldl
    (fun total earlier => total + max 0 (intField earlier "value")) 0

private def occasionalBase (receipts : List Json) : Int :=
  let listed := receipts.foldl (fun total receipt => total + intField receipt "value") 0
  let annual := receipts.foldl (fun total receipt => max total (intField receipt "value" + sameYearPrior receipt)) listed
  if annual > 50000 then annual else 0 -- ZDP § 10 odst. 3 písm. c) bod 5: „od téhož poplatníka … nepřevyšuje částku 50 000 Kč“.

def taxableFor (household adult : Json) (person : Nat) (year : Int) : Int :=
  if !(year == 2025 || year == 2026) || !resident household || !resident adult then 0 else
  let receipts := (arrField household "transfers").toList.filter (cashReceipt person)
  let (occasional, regular) := receipts.partition (fun receipt => boolField receipt "czOccasionalGift" true)
  let named := (occasional.filterMap donor).eraseDups
  let known := named.foldl (fun total key => total + occasionalBase (occasional.filter (fun receipt => donor receipt == some key))) 0
  let unnamed := (occasional.filter (fun receipt => (donor receipt).isNone)).foldl (fun total receipt => total + occasionalBase [receipt]) 0
  regular.foldl (fun total receipt => total + intField receipt "value") (known + unnamed)

end CzTax.GiftReceipts
