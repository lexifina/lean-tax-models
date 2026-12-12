import MhGlobal.FoodEntry
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.RoomTax
open Lean TaxKernel TaxKernel.Global

inductive Room where
  | skip | priced (rent : Int) | incomplete (reason : String)

def classify (g : CanonGlobal) (spend : Spend) (line : Json) : Room := Id.run do
  if spend.good != .hotels then return .skip
  let room := FoodEntry.amount line "operatorRent"
  if spend.amount == 0 && room.getD 0 == 0 then return .skip
  let date := FoodEntry.fieldOr line "date" (FoodEntry.fieldOr g.raw "date" "")
  if date != "" && !FoodEntry.validDate g.year date then return .incomplete "invalid room date or date outside the rule year"
  if g.year == 2026 && date.isEmpty then return .incomplete "dated room charges are needed either side of the October 1 repeal"
  if g.year == 2026 && date ≥ "2026-10-01" then return .skip
  let occupancy := (line.getObjVal? TaxKernel.K.«premisesOccupancy».name).toOption.getD (Json.mkObj [])
  if !occupancy.getObj?.isOk || (FoodEntry.fieldOr occupancy "situs" "MH").toUpper != "MH" ||
      FoodEntry.fieldOr line "hotelCity" "" != "" || (line.getObjVal? TaxKernel.K.«export».name).isOk && jsonBool? line "export" != some false then
    return .incomplete "a domestic hotel or resort facility is not established; no foreign or municipal tariff is used"
  if !["", "accommodation"].contains (FoodEntry.fieldOr line "supplyCategory" "") ||
      !["", "tenantAccommodation"].contains (FoodEntry.fieldOr line "sub" "") then
    return .incomplete "the room classification and the other supplied classification cannot be reconciled"
  if spend.amount < 0 then return .incomplete "refunds and other adjustments need the original room charge"
  let base := room.getD 0
  if base == 0 then return .incomplete "no positive owner's room charge is identified separately from the total paid; a complimentary room carries no tax, but the total may include other charges"
  if base * 108 > spend.amount * 100 then return .incomplete "the owner's room charge plus its national tax exceeds the all-inclusive amount; reconcile the invoice"
  return .priced base

def rooms (g : CanonGlobal) := (g.consumption.zip (TaxKernel.K.«consumption».arr g.raw).toList).map fun (spend, line) => classify g spend line

def family : Family := { name := "5120 tax on hotel and resort facilities", covers := [.goodsOther], run := fun _ g _ => Id.run do
  let rents := (rooms g).filterMap fun | .priced rent => some rent | _ => none
  if rents.isEmpty then return []
  return [charge .goodsOther "Tax on hotel and resort facilities" rents.sum id (fun base => base * 8 / 100)
    (event := "hotel rooms") (bearer := .consumer)
    (statute := "Income Tax Act 1989, 48 MIRC ch. 1 §153(1): eight percent (8%) of the daily room rate; collected by the owner. P.L. 2025-47 §§902, 955(1)(b)–(2), 959(2): before October 1, 2026.")] }

def notes (g : CanonGlobal) := (rooms g).zipIdx.filterMap fun (room, index) => match room with
  | .incomplete reason => some s!"Hotel room tax, basket line {index + 1} (§153): {reason}. No room tax computed for this line."
  | _ => none

def wrap (model : GlobalModel) : GlobalModel :=
  { model with families := model.families ++ [family], unsupported := fun args g => model.unsupported args g ++ notes g }

def dated (models : DatedModel) : DatedModel := { base := wrap models.base, years := models.years.map wrap }

end MhGlobal.RoomTax
