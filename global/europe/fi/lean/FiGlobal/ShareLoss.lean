import FiGlobal.CxeConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import FiGlobal.ChargeIds

/-!
Finland, national corporate tax, ordinary realised fixed-asset share losses.
EVL 6(1)(1), 6b(1)-(2), 12: "luovutushinta ei ole veronalaista tuloa eikä
osakkeiden hankintameno vähennyskelpoinen meno, jos osakkeet ovat
verovapaasti luovutettavia." Vero VH/2668/00.01.00/2024, 12 July 2024,
in force indefinitely: "käyttöomaisuusosakkeiden luovutusvoitto on verovapaa
ja luovutustappio vähennyskelvoton." The same branch applies in 2025/2026.
Official EVL https://www.finlex.fi/fi/lainsaadanto/1968/360,
held current version 24 April 2026, decoded-source raw SHA256
1d125abcacf9eb1d8b4e9b5d16b94e63a39eed0cd7b05c36196a5ee010248653.
Vero source URL, hash, original paragraphs, yearly scope and conditions:
cover/SG1/FI_loss_20261127/evidence.json.

Six explicit assertions verify seller eligibility, fixed-asset shares, full
6b(2) entitlement, ordinary homogeneous realised fiscal loss, inclusion in
profit and absence of a prior add-back. Full 6b(2) includes at least ten percent
continuous ownership for at least one year during a period ending at most
one year before disposal, the sold-share identity, the property-company
exclusion and domestic/directive/treaty issuer qualification. Calendar holding
history and legal classifications are supplied; days alone do not establish
them. No new rate, calendar approximation or indexed figure is introduced.
Liquidation, mixed fiscal adjustments, other share-loss baskets, CFC and
recapture remain separate branches. Missing facts retain prior arithmetic.
-/
namespace FiGlobal.ShareLoss
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def eligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  g.entity == .company && [2025, 2026].contains g.year &&
  ["fiShareLossSeller6Verified", "fiShareLossFixedAssetSharesVerified",
   "fiShareLossTaxFreeShares6bVerified", "fiShareLossOrdinaryRealisedLossVerified",
   "fiShareLossIncludedInProfit", "fiShareLossNotPreviouslyAddedBack"].all
    (fun key => boolField co key false)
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
        if addBack g > 0 && c.oecd == .cit && c.isId FiGlobal.ChargeIds.YhteisonTulovero then
          { c with statute := c.statute ++
            "; EVL6(1)(1),6b(1)-(2),12: explicitly qualified ordinary fixed-asset share loss is nondeductible; recognised fiscal loss included in profit and not previously added back; entitlement and holding history supplied" }
        else c }
def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || ![2025, 2026].contains g.year ||
      TaxKernel.K.«shareGain».int (companyJ g) 0 >= 0 then [] else
  if eligible g then
    ["FI EVL6b(1): declared loss on tax-free fixed-asset shares added back. Seller, asset, complete share-entitlement, realised-loss and accounting classifications are explicit inputs. Other share losses, liquidation, CFC and recapture require separate treatment."]
  else
    ["FI negative shareGain: loss denial requires explicit eligible seller, fixed-asset shares, full EVL6b(2) entitlement, ordinary realised fiscal loss, inclusion in profit and no prior add-back. Missing classifications retain previous arithmetic."]
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end FiGlobal.ShareLoss
