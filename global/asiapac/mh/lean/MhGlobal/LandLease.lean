import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.LandLease
open Lean TaxKernel TaxKernel.Global

def name := "1100 Land lease income"

inductive Receipt where
  | none
  | unknown (reason : String)
  | paid (person : Nat) (rent withheld : Int)

def location (record : Json) (region : String) : Option Bool :=
  let declared := (TaxKernel.K.«situs».str record).toUpper
  let area := region.toUpper
  let localArea := area == "MH" || area.startsWith "MH-"
  let otherArea := area.length > 3 && (area.take 3).toString.endsWith "-" && !localArea
  if TaxKernel.K.«foreign».bool record then
    if declared == "MH" || localArea then none else some false
  else if declared != "" then
    if declared.length != 2 || !(declared.toList.all Char.isAlpha) ||
      (declared == "MH" && otherArea) || (declared != "MH" && localArea) then none
    else some (declared == "MH")
  else if (record.getObjVal? TaxKernel.K.«situs».name).isOk then none
  else if localArea then some true else if otherArea then some false else none

def receipt (g : CanonGlobal) (asset : Asset) (index : Nat) (later : Bool) : Receipt :=
  let recd := assetJson g index
  let rent := nonnegField recd "rent"
  let indicated := (recd.getObjVal? TaxKernel.K.«rent».name).isOk || asset.annualValue > 0 ||
    TaxKernel.K.«let».bool recd || (lesseeOnRecord? recd).isSome
  if !asset.kind.isRealEstate || !indicated || rent == 0 then .none else
  match location recd asset.region with
  | some false => .none
  | none => .unknown "land location absent or inconsistent"
  | some true =>
    if asset.kind != .land then .unknown "rent attributable to the land separately from improvements not given"
    else if rent < 0 then .unknown "gross land rent paid or credited not given; annual value is not a receipt"
    else if g.entity != .household then .unknown "entity exemption status and overlap with business receipts not reconciled"
    else if asset.person >= g.household.adults.length then .unknown "lessor not identified in the household"
    else if (recd.getObjVal? TaxKernel.K.«landRentExempt».name).isOk && (jsonBool? recd "landRentExempt").isNone then
      .unknown "land-rent exemption status unreadable"
    else if TaxKernel.K.«landRentExempt».bool recd then
      if later then .none else .unknown "claimed exemption requires its applicable pre-transition authority"
    else if (recd.getObjVal? TaxKernel.K.«rentWithheld».name).isOk && nonnegField recd "rentWithheld" < 0 then
      .unknown "land-rent tax withheld unreadable"
    else .paid asset.person rent (max 0 (nonnegField recd "rentWithheld"))

def receipts (g : CanonGlobal) (later : Bool) :=
  g.assets.zipIdx.map fun (asset, index) => receipt g asset index later

def family (later : CanonGlobal → Bool) : Family :=
  { name, covers := [.pit], run := fun _ g _ =>
      let after := later g
      let items := receipts g after
      g.household.adults.zipIdx.filterMap fun (_, index) =>
        let amounts := items.foldl (fun (acc : Int × Int) item => match item with
          | .paid owner rent withheld => if owner == index then (acc.1 + rent, acc.2 + withheld) else acc
          | _ => acc) (0, 0)
        if amounts.1 == 0 then none else
          some (charge .pit "Land lease income tax" amounts.1 id (fun gross => divR .down (3 * gross) 100)
            (credit := amounts.2) (event := s!"lessor {index + 1}")
            (statute := if after then "48 MIRC ch. 7 §§704(3)(a), 707, 742, 749(2)" else "48 MIRC ch. 1 §116(1)–(2)")) }

def notes (g : CanonGlobal) (later : Bool) : List String :=
  let items := receipts g later
  let valuation := match readPropNum g.raw .rentalValue with | .num value => value > 0 | _ => false
  let explained := items.any fun item => match item with | .paid .. => true | _ => false
  (items.zipIdx.filterMap fun (item, index) => match item with
    | .unknown reason => some s!"Land lease income, asset {index + 1}: {reason}"
    | _ => none) ++
  (if valuation && !explained then ["Land lease income: property rental value alone does not establish a receipt"] else [])

def later26 (g : CanonGlobal) := decide (eventDate g ≥ "2026-10-01")
def family25 := family (fun _ => false)
def family26 := family later26
def notes25 (g : CanonGlobal) := notes g false
def notes26 (g : CanonGlobal) := notes g (later26 g)

end MhGlobal.LandLease
