import SeGlobal.CxeConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import SeGlobal.ChargeIds

/-!
Sweden, ordinary losses on unlisted shares, tax years 2025 and 2026.
IL 24 kap. 32-33 §§ and 25 a kap. 3,5 §§:
"ett svenskt aktiebolag ... som inte är ett investmentföretag";
"Andelen ska vara en kapitaltillgång ... Andelen är inte marknadsnoterad";
"En kapitalförlust får dras av bara om en motsvarande kapitalvinst
skulle ha tagits upp ... bortses från ... skalbolagsbeskattning i 9 §".
Official held text, hashes, amendment register and commencement clauses:
cover/SG1/SE_SHARE_STATUTE.md and SE_STATUTE_READINGS.json.
The layer requires ordinary disposal, recognised loss included in profit,
Swedish AB seller/issuer, capital-asset status and explicit classifications.
It does not classify listed shares, foreign issuers or special transactions.
-/
namespace SeGlobal.ShareLoss
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def knownFalse (co : Json) (key : String) : Bool :=
  match co.getObjVal? key with
  | .ok (.bool false) => true
  | _ => false
def eligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  g.entity == .company &&
  ["seShareLossSellerSwedishAB", "seShareLossIssuerSwedishAB",
   "seShareLossCapitalAsset", "seShareLossOrdinaryDisposal",
   "seShareLossIncludedInProfit"].all (fun key => boolField co key false) &&
  ["participationListed", "seShareLossSellerInvestmentCompany",
   "seShareLossIssuerPrivateHousingCompany"].all (knownFalse co)
def addBack (g : CanonGlobal) : Int :=
  if eligible g then pos (-TaxKernel.K.«shareGain».int (companyJ g) 0) else 0
def adjust (g : CanonGlobal) : CanonGlobal :=
  let x := addBack g
  if x == 0 then g else
  let co := (companyJ g).setObjVal! TaxKernel.K.«profit».name
    (toJson (TaxKernel.K.«profit».int (companyJ g) 0 + x))
  { g with company := parseCompany co, raw := g.raw.setObjVal! TaxKernel.K.«company».name co }
def wrapFamily (f : Family) : Family :=
  { f with run := fun a g previous =>
      (f.run a (adjust g) previous).map fun c =>
        if addBack g > 0 && c.isId SeGlobal.ChargeIds.StatligInkomstskattForJuridiskaPersoner then
          { c with statute := c.statute ++
            "; IL 24 kap.32-33 §§,25 a kap.3,5 §§: declared ordinary unlisted Swedish AB capital-share loss included in supplied profit is nondeductible; shell-company taxation is disregarded for loss qualification" }
        else c }
def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || TaxKernel.K.«shareGain».int (companyJ g) 0 >= 0 then [] else
  if eligible g then
    ["SE ordinary unlisted-share loss, 2025 and2026: explicit seller, issuer, capital-asset, listing and recognised-loss facts support the full loss add-back under IL25 a kap.5 §. Listed shares, other seller or issuer classes, special transactions and separate taxable-share loss baskets are not classified by this layer."]
  else
    ["SE share loss: ordinary disposal, loss included in profit, Swedish AB seller and issuer, capital-asset status, unlisted status, non-investment seller and non-private-housing issuer must be explicit for this layer. Other loss treatment remains unclassified, including IL48 kap.26 § share-gain offset and carry-forward conditions."]
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end SeGlobal.ShareLoss
