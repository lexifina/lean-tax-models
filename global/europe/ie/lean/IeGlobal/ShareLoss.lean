import IeGlobal.CxeConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import IeGlobal.ChargeIds

/-!
Ireland, ordinary capital-share losses, tax years 2025 and 2026.
TCA 1997 ss. 626B and 546(3), Finance Act 2005 s.54:
"5 per cent" of ordinary capital, distributable profits and winding-up assets;
"an uninterrupted period of not less than 12 months";
"is not a chargeable gain"; the same provisions distinguish allowable losses.
Original official text, annual amendment chain, hashes and all conditions:
cover/SG1/IE_SHARE_STATUTE.md and IE_SHARE_PRIMARY_EVIDENCE.json.
This layer covers a declared resident seller's current, direct parent holding
and ordinary recognised loss already included in supplied company profit.
All special history and transaction branches require explicit exclusion facts.
-/
namespace IeGlobal.ShareLoss
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def knownFalse (co : Json) (key : String) : Bool :=
  match co.getObjVal? key with
  | .ok (.bool false) => true
  | _ => false
def eligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  g.entity == .company && [2025, 2026].contains g.year &&
  ["ieShareLossSellerResidentCompany", "ieShareLossIssuerRelevantTerritoryResidence",
   "ieShareLossDirectOrdinaryCapitalHolding", "ieShareLossCurrentParent12CalendarMonths",
   "ieShareLossIssuerMainlyTrading", "ieShareLossOrdinaryDisposal",
   "ieShareLossIncludedInProfit", "ieShareLossNoSpecialHoldingHistory",
   "ieShareLossPropertyValueTestComplete"].all (fun key => boolField co key false) &&
  ["ieShareLossLifeBusinessFund", "ieShareLossIrishLandMineralMajority",
   "ieShareLossNoGainNoLossTransaction", "ieShareLossOtherExemption",
   "ieShareLossSection627Disposal", "ieShareLossSection590Attribution"].all (knownFalse co) &&
  ["participationBp", "ieShareLossProfitEntitlementBp",
   "ieShareLossWindingAssetsEntitlementBp"].all (fun key =>
     let x := intField co key 0
     x >= 500 && x <= 10000)
def addBack (g : CanonGlobal) : Int :=
  if eligible g then pos (-TaxKernel.K.«shareGain».int (companyJ g) 0) else 0
def adjust (g : CanonGlobal) : CanonGlobal :=
  let x := addBack g
  if x == 0 then g else
  let co := (companyJ g).setObjVal! TaxKernel.K.«profit».name
    (toJson (TaxKernel.K.«profit».int (companyJ g) 0 + x))
  { g with company := { g.company with profit := g.company.profit + x },
           raw := g.raw.setObjVal! TaxKernel.K.«company».name co }
def wrapFamily (f : Family) : Family :=
  { f with run := fun a g previous =>
      (f.run a (adjust g) previous).map fun c =>
        if addBack g > 0 && c.isId IeGlobal.ChargeIds.CorporationTax then
          { c with statute := c.statute ++
            "; TCA1997 ss.626B,546(3),FA2005 s.54: declared ordinary capital-share loss on a current direct parent holding is not allowable and is added back when included in supplied profit" }
        else c }
def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || TaxKernel.K.«shareGain».int (companyJ g) 0 >= 0 then [] else
  if eligible g then
    ["IE ordinary capital-share loss, 2025 and2026: explicit current-parent, territory, trade, entitlement, property and transaction facts support full loss add-back under TCA626B and546(3). Other holdings and allowable-capital-loss ordering are not classified by this layer."]
  else
    ["IE share loss: resident company seller, relevant-territory issuer residence, direct ordinary capital holding, current uninterrupted twelve-calendar-month entitlement history, three real 5% entitlements, mainly trading issuer, ordinary recognised loss included in profit, complete property valuation and explicit exclusion/history facts are required. Post-parent lookback, group attribution, special transactions and otherwise allowable loss treatment remain unclassified."]
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end IeGlobal.ShareLoss
