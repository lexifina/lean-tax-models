import TaxKernel.Global.Years
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace AtGlobal.HealthSettlement
open Lean TaxKernel TaxKernel.Global

private def keys : List String :=
  ["atHealthSettlementBasesConfirmed", "atAsvgHealthPaidBaseCents", "atGsvgHealthPaidBaseCents",
   "atHealthDistinctInsuredMonths", "atHealthRefundAlreadyReceived"]

private def whole (record : Json) (key : String) : Option Int :=
  (record.getObjValD key).getInt?.toOption

/-- ASVG § 70a Abs. 1–2: all paid compulsory health bases including special payments,
after any base coordination, for the same person; count each insured calendar month only once. -/
private def assessment (adult : Json) (year : Nat) : Option (Int × Int × Int) := do
  guard (adult.getObjValD TaxKernel.K.«atHealthSettlementBasesConfirmed».name == Json.bool true &&
    adult.getObjValD TaxKernel.K.«atHealthRefundAlreadyReceived».name == Json.bool false)
  let employment ← whole adult "atAsvgHealthPaidBaseCents"
  let trade ← whole adult "atGsvgHealthPaidBaseCents"
  let months ← whole adult "atHealthDistinctInsuredMonths"
  guard (0 < employment && 0 < trade && 1 ≤ months && months ≤ 12)
  -- BGBl. II 417/2024 and 263/2025, Art. 1 § 1 Z 2: daily ceilings €215 and €231.
  let ceiling := months * 35 * (if year == 2025 then 21500 else 23100)
  return (employment + trade, ceiling, max 0 (employment + trade - ceiling))

private def record? (year : Nat) (adult : Json) (index : Nat) : Option Json := do
  let supplied := keys.any (fun key => (adult.getObjVal? key).isOk)
  guard (supplied || (TaxKernel.K.«wages».int adult > 0 && TaxKernel.K.«selfEmployment».int adult > 0))
  let fields := [("adult", toJson (index + 1))]
  if adult.getObjValD TaxKernel.K.«atHealthRefundAlreadyReceived».name == Json.bool true then
    return Json.mkObj (fields ++ [("status", toJson "priorRefundReported")])
  let some (combined, ceiling, excess) := assessment adult year
    | return Json.mkObj (fields ++ [("status", toJson (if supplied then "factsIncomplete" else "paidBasesNotProvided"))])
  return Json.mkObj (fields ++ [("status", toJson (if excess == 0 then "noExcess" else "excessBaseOnly")),
    ("combinedPaidBaseCents", toJson combined), ("ceilingCents", toJson ceiling), ("excessBaseCents", toJson excess)])

def supplement (lawDate : Option String) (g : CanonGlobal) (line : String) : String := Id.run do
  if g.entity != .household || TaxKernel.K.«entity».str g.raw != "household" || lawDate.isSome then return line
  let home := g.raw.getObjValD TaxKernel.K.«household».name
  let year := g.year
  let selected := lineWhen lawDate g
  if !(year == 2025 || year == 2026) || selected.year != year || selected.eventYear != year ||
      whole g.raw "year" != some (Int.ofNat year) ||
      ((home.getObjVal? TaxKernel.K.«year».name).isOk && whole home "year" != some (Int.ofNat year)) then return line
  let entries := ((TaxKernel.K.«adults».arr home).toList.zipIdx).filterMap fun (adult, index) => record? year adult index
  if entries.isEmpty then return line
  let .ok output := Json.parse line | return line
  if (output.getObjVal? TaxKernel.K.«error».name).isOk || !(output.getObjVal? TaxKernel.K.«byOecd».name).isOk then return line
  let text := "ASVG § 70a: reported employee social contributions exclude any separate health refund; an excess base is not a refund amount."
  let result := output.setObjVal! TaxKernel.K.«atHealthSettlement».name (Json.mkObj [("year", toJson year), ("currency", toJson "EUR"),
    ("refundDeductedFrom2100", Json.bool false), ("adults", toJson entries)])
  if entries.all (fun entry => TaxKernel.K.«status».str entry == "noExcess") then return result.compress
  return (result.setObjVal! TaxKernel.K.«unsupported».name (Json.arr ((TaxKernel.K.«unsupported».arr output).push (toJson text)))).compress

end AtGlobal.HealthSettlement
