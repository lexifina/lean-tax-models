import MhGlobal.SoleTrade
import MhGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.PersonalTrade
open Lean TaxKernel TaxKernel.Global

def name := "Individual business receipts and taxable income"

def goodsCosts (record detail : Json) : Except String Int := do
  let split := ["inventoryDisposedCost", "otherAllowedCosts"].any fun key => (detail.getObjVal? key).isOk
  if !split then
    let .ok total := SoleTrade.amount record "businessCosts" | throw "total allowed deductions including the US GAAP cost of inventory disposed of, or both cost components, are required"
    return total
  let .ok inventory := SoleTrade.amount detail "inventoryDisposedCost" | throw "nonnegative US GAAP cost of inventory actually disposed of is required; purchases or unsold stock are not a substitute"
  let .ok other := SoleTrade.amount detail "otherAllowedCosts" | throw "remaining allowed deductions, exclusive of inventory cost, must be stated for the same trade and period"
  if (record.getObjVal? TaxKernel.K.«businessCosts».name).isOk then
    let .ok total := SoleTrade.amount record "businessCosts" | throw "total deductions invalid"
    if total != inventory + other then throw "inventory and other deductions do not reconcile to total allowed business costs"
  return inventory + other

def assessment (later : Bool) (record : Json) (index : Nat) : List Charge × List String := Id.run do
  let event := s!"trade of adult {index + 1}"
  let unknown := fun (message : String) => ([], [s!"Business assessment, {event}: {message}."])
  let accounts := record.getObjValD TaxKernel.K.«soleTradeAccounts».name
  let detail := (record.getObjVal? TaxKernel.K.«mhTradeAdjustments».name).toOption.getD (Json.mkObj [])
  let hasQuarters := ["q1", "q2", "q3", "q4"].any fun key => (accounts.getObjVal? key).isOk
  if !(record.getObjVal? TaxKernel.K.«businessRevenue».name).isOk then
    if hasQuarters then return unknown "gross revenue for the applicable tax year is missing; social-fund calendar quarters are not an income tax return"
    return ([], [])
  let .ok gross := SoleTrade.amount record "businessRevenue" | return unknown "nonnegative annual gross business revenue required; net profit is not a receipt"
  if gross == 0 && !hasQuarters && !TaxKernel.K.«activeWithoutReceipts».bool detail then return ([], [])
  if !detail.getObj?.isOk || ["oldExempt", "newExempt", "registered", "netElectionGranted", "associateReview", "mixedOperations", "activeWithoutReceipts", "timingDifferences", "nonordinaryBase"].any (fun key =>
      (detail.getObjVal? key).toOption.any fun value => !value.getBool?.isOk) then return unknown "business exception or activity facts invalid"
  if gross == 0 && !TaxKernel.K.«activeWithoutReceipts».bool detail then return unknown "zero receipts do not establish that the business was operating in the assessment period"
  if (TaxKernel.K.«workCountry».str accounts).toUpper != "MH" || TaxKernel.K.«mixedOperations».bool detail then
    return unknown "domestic business activity, or the applicable allocation for mixed operations, is not established by residence"
  let activity := ((record.getObjVal? TaxKernel.K.«businessActivity».name).toOption.map (fun value => value.getStr?.toOption.getD "")).getD "services"
  let goods := activity == "goods"
  if !goods && ["goodsOrigin", "goodsAccountingBasis", "inventoryDisposedCost", "otherAllowedCosts"].any (fun key => (detail.getObjVal? key).isOk) then
    return unknown "goods-specific accounts conflict with the reported activity; identify the inventory sale separately"
  if !goods && !["services", "profession"].contains activity then return unknown "this calculation is for an ordinary service or professional trade; goods, production, fishing and other activities require their own classification"
  if goods && (detail.getObjVal? TaxKernel.K.«priorTaxYear».name).toOption.any (fun value => !value.getBool?.isOk) then return unknown "applicable goods tax year is unreadable"
  let later := later && !(goods && TaxKernel.K.«priorTaxYear».bool detail)
  if (if later then TaxKernel.K.«newExempt».bool detail else TaxKernel.K.«oldExempt».bool detail) then
    return ([], [s!"Business assessment, {event}: established exemption of this business income for the applicable regime; no gross or profit tax included."])
  if TaxKernel.K.«nonordinaryBase».bool detail then return unknown "additional, separately classified or overlapping business receipts, entity interests or reliefs require a separate assessment"
  if goods then
    let origin := TaxKernel.K.«goodsOrigin».str detail
    if (detail.getObjVal? TaxKernel.K.«goodsOrigin».name).isOk && !["purchasedForResale", "individualOwnCatch", "ownCopra", "ownAgriculturalProduction"].contains origin then
      return unknown "goods origin is mixed or unclassified; do not equate a receipt for a taking right or processing services with an inventory sale"
    if later && (detail.getObjVal? TaxKernel.K.«goodsAccountingBasis».name).isOk then
      let basis := TaxKernel.K.«goodsAccountingBasis».str detail
      if !["cash", "accrual"].contains basis || (TaxKernel.K.«registered».bool detail && basis != "accrual") then
        return unknown "§720 requires a consistent accounting basis and accrual for a consumption-tax registrant; establish the period amounts before assessment"
    if !later then
      if origin.isEmpty then return unknown "former §102(a) distinguishes a merchant's resale from production by an unincorporated grower and an individual fisher's own catch; receipt origin not established"
      if origin == "individualOwnCatch" && (accounts.getObjVal? TaxKernel.K.«workers».name).isOk && (SoleTrade.amount accounts "workers").toOption != some 0 then
        return unknown "the individual fisher's own catch is not established by a staffed or unreadable operation"
      if origin != "purchasedForResale" then return ([], [s!"Business assessment, {event}: own production outside the former §102(a) business definition; no §109 gross revenue tax on these receipts. Other activities and contributions are separate."])
  if !later then
    if gross == 0 then return unknown "no positive portion of annual gross revenue; active zero-receipt filing treatment not determined under §109"
    if TaxKernel.K.«wages».int record > 0 && !(detail.getObjVal? TaxKernel.K.«oldExcludedInGross».name).isOk then
      return unknown "separate wages or reasonable remuneration paid from the business must be distinguished under §102(i)(iii)"
    let .ok deductions := (if (detail.getObjVal? TaxKernel.K.«oldExcludedInGross».name).isOk then SoleTrade.amount detail "oldExcludedInGross" else .ok 0) | return unknown "invalid statutory receipt exclusions"
    if deductions > gross then return unknown "excluded receipts exceed reported gross revenue"
    let base := gross - deductions
    if base == 0 then return unknown "no positive statutory receipts remain after exclusions; minimum-tax filing treatment not determined"
    return ([charge .salesTax "Individual business gross revenue tax" gross (fun _ => base) Corporate.grt (event := event)
      (statute := "48 MIRC ch. 1 §§102(a),(i),109–111: annual domestic taxable business receipts; $80 through $10,000 plus 3% of the excess; no ordinary business-expense deduction")], [])
  if TaxKernel.K.«timingDifferences».bool detail then return unknown "tax-year receipts and allowed deductions must be established on the applicable basis under §§720–722"
  let profitRegime := gross ≥ 300000 || TaxKernel.K.«registered».bool detail || TaxKernel.K.«netElectionGranted».bool detail
  if !profitRegime then
    if TaxKernel.K.«associateReview».bool detail then return unknown "Secretary's associated-revenue determination under §706(2) is unresolved"
    if gross > 10000 then return unknown "§706(4) prints different thresholds in its opening words and paragraph (b); no amount substituted"
    return ([charge .salesTax "Individual business gross revenue tax" gross id (fun _ => 80) (event := event)
      (statute := "48 MIRC ch. 7 §§705(3),706(1)(a),(3),749(2): $80 in total for the first applicable quarter on annual gross receipts not exceeding $10,000")], [])
  let result := if goods then goodsCosts record detail else
    (SoleTrade.amount record "businessCosts").mapError (fun _ => "§705 profit tax applies, but actual allowed business deductions are not established; turnover is not taxable profit")
  match result with
  | .error reason => return unknown reason
  | .ok costs =>
    let profit := max 0 (gross - costs)
    return ([charge .pit "Individual business net profit tax" gross (fun _ => profit) (fun taxable => 16 * taxable / 100) (event := event)
      (statute := if goods then "48 MIRC ch. 7 §§704–706,709–712,720–722,749(2): 16% of positive domestic taxable inventory-sale income after allowed deductions, including the US GAAP cost of inventory disposed of; no concurrent §706 gross revenue tax" else "48 MIRC ch. 7 §§704–706,709–712,720–722,749(2): 16% of positive domestic taxable service income after allowed deductions; no concurrent §706 gross revenue tax")], [])

def outcomes (g : CanonGlobal) (later : Bool) := if g.entity != .household then [] else
  g.household.adults.zipIdx.map fun (_, index) => assessment later (adultJson g index) index

def family (later : CanonGlobal → Bool) : Family :=
  { name, covers := [.pit, .salesTax], run := fun _ g _ => (outcomes g (later g)).flatMap Prod.fst }

def family25 := family (fun _ => false)
def family26 := family (fun g => decide (eventDate g ≥ "2026-10-01"))
def notes25 (g : CanonGlobal) := (outcomes g false).flatMap Prod.snd
def notes26 (g : CanonGlobal) := (outcomes g (decide (eventDate g ≥ "2026-10-01"))).flatMap Prod.snd

end MhGlobal.PersonalTrade
