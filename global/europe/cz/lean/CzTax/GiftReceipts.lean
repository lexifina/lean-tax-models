import TaxKernel.Global.Types
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace CzTax.GiftReceipts
open Lean TaxKernel TaxKernel.Global

private def resident (person : Json) : Bool :=
  TaxKernel.K.«resident».bool person true && TaxKernel.K.«residence».str person "CZ" == "CZ"

private def cashReceipt (person : Nat) (receipt : Json) : Bool :=
  TaxKernel.K.«kind».str receipt == "gift" && TaxKernel.K.«relation».str receipt == "unrelated" &&
  TaxKernel.K.«person».int receipt == Int.ofNat person && TaxKernel.K.«value».int receipt > 0 &&
  TaxKernel.K.«assetKind».str receipt "cash" == "cash" && TaxKernel.K.«homeValue».int receipt == 0 &&
  TaxKernel.K.«businessValue».int receipt == 0 && TaxKernel.K.«realPropertyValue».int receipt ≤ 0 &&
  !TaxKernel.K.«estateTaxExempt».bool receipt && !TaxKernel.K.«czQualifyingCohabitation».bool receipt

private def donor (receipt : Json) : Option Json :=
  match receipt.getObjValD TaxKernel.K.«donorId».name with
  | .str name => if name.isEmpty then none else some (.str name)
  | .num number => some (.num number)
  | _ => none

private def sameYearPrior (receipt : Json) : Int :=
  ((TaxKernel.K.«prior».arr receipt).toList.filter (fun earlier => TaxKernel.K.«yearsBefore».int earlier (-1) == 0)).foldl
    (fun total earlier => total + max 0 (TaxKernel.K.«value».int earlier)) 0

private def occasionalBase (receipts : List Json) : Int :=
  let listed := receipts.foldl (fun total receipt => total + TaxKernel.K.«value».int receipt) 0
  let annual := receipts.foldl (fun total receipt => max total (TaxKernel.K.«value».int receipt + sameYearPrior receipt)) listed
  if annual > 50000 then annual else 0 -- ZDP § 10 odst. 3 písm. c) bod 5: „od téhož poplatníka … nepřevyšuje částku 50 000 Kč“.

def taxableFor (household adult : Json) (person : Nat) (year : Int) : Int :=
  if !(year == 2025 || year == 2026) || !resident household || !resident adult then 0 else
  let receipts := (TaxKernel.K.«transfers».arr household).toList.filter (cashReceipt person)
  let (occasional, regular) := receipts.partition (fun receipt => TaxKernel.K.«czOccasionalGift».bool receipt true)
  let named := (occasional.filterMap donor).eraseDups
  let known := named.foldl (fun total key => total + occasionalBase (occasional.filter (fun receipt => donor receipt == some key))) 0
  let unnamed := (occasional.filter (fun receipt => (donor receipt).isNone)).foldl (fun total receipt => total + occasionalBase [receipt]) 0
  regular.foldl (fun total receipt => total + TaxKernel.K.«value».int receipt) (known + unnamed)

end CzTax.GiftReceipts
