import BeGlobal.CxeConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import BeGlobal.ChargeIds

/-!
Belgium, ordinary corporate share losses, calendar income years 2025 and 2026.
CIR 92 art. 198 § 1, 7°: "Ne sont pas considérés comme des frais professionnels:
... les réductions de valeur et les moins-values sur les actions ou parts".
The same paragraph excepts total asset-distribution losses up to represented
paid-up capital and the specified art.35ter commercial portfolios; §2 defines
capital restoration and commercial-portfolio transfers separately.
Official current historical document 5a1f1b42-9b64-4b97-8386-7e5c82911495,
latest amendment 28 December 2023, fetched 26 November 2026. Original words,
URL/version/hash, applicability and conditions: cover/SG1/BE_LOSS_STATUTE.md
and BE_SHARE_PRIMARY_EVIDENCE.json. No ownership or holding threshold is
introduced for this ordinary nondeductible-loss branch.
Declared homogeneous realised share loss is already included in fiscal profit
and has not previously been added back. Every classification is explicit.
-/
namespace BeGlobal.ShareLoss
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def knownFalse (co : Json) (key : String) : Bool :=
  match co.getObjVal? key with
  | .ok (.bool false) => true
  | _ => false
def eligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  g.entity == .company && [2025, 2026].contains g.year &&
  ["beShareLossCorporateTaxpayer", "beShareLossActualShares",
   "beShareLossOrdinaryDisposal", "beShareLossHomogeneousRecognisedLoss",
   "beShareLossIncludedInProfit", "beShareLossNotPreviouslyAddedBack"].all
    (fun key => boolField co key false) &&
  ["beShareLossTotalAssetDistribution", "beShareLossTradingPortfolio35ter"].all
    (knownFalse co)
def addBack (g : CanonGlobal) : Int :=
  if eligible g then pos (-TaxKernel.K.«shareGain».int (companyJ g) 0) else 0
def adjust (g : CanonGlobal) : CanonGlobal :=
  let x := addBack g
  if x == 0 then g else
  let co := (companyJ g).setObjVal! TaxKernel.K.«addBacks».name
    (toJson (TaxKernel.K.«addBacks».int (companyJ g) 0 + x))
  { g with company := { g.company with addBacks := g.company.addBacks + x },
           raw := g.raw.setObjVal! TaxKernel.K.«company».name co }
def wrapFamily (f : Family) : Family :=
  { f with run := fun a g previous =>
      (f.run a (adjust g) previous).map fun c =>
        if addBack g > 0 && c.oecd == .cit && c.isId BeGlobal.ChargeIds.ImpotDesSocietes then
          { c with statute := c.statute ++
            "; CIR92 art198§1,7°: declared homogeneous ordinary share loss included in profit and not previously added back is nondeductible; total asset distribution and specified commercial portfolio branches excluded" }
        else c }
def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || ![2025, 2026].contains g.year ||
      TaxKernel.K.«shareGain».int (companyJ g) 0 >= 0 then [] else
  if eligible g then
    ["BE ordinary corporate share loss: CIR92 art198§1,7° full add-back on explicitly classified realised loss. Total asset-distribution paid-up-capital losses, specified art35ter commercial portfolios and internal portfolio transfers require separate treatment; existing prior-loss and other deduction rules are retained."]
  else
    ["BE share loss: corporate-taxpayer status, actual shares, ordinary homogeneous recognised disposal, inclusion in profit, no previous add-back, and absence of total asset distribution/art35ter commercial portfolio must be explicit. Other share-loss treatment remains unclassified."]
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end BeGlobal.ShareLoss
