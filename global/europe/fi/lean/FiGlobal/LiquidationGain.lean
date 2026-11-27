import FiGlobal.ShareLoss

/-!
Finland, national corporate tax. EVL51d(2), read with6(1)(1),6b(1)-(3):
"Purkautuvan yhtiön osakkeiden hankintameno ei ole6§:n1momentin1kohdassa
 tarkoitetulle yhteisölle purkautuvan yhtiön osakkaana vähennyskelpoinen meno
 eikä purkautuvasta yhtiöstä saatu jako-osa luovutushintana veronalaista tuloa,
 jos osakkeet ovat6b§:n1momentissa tarkoitettuja verovapaasti luovutettavia osakkeita."
Official source https://www.finlex.fi/fi/lainsaadanto/1968/360, held current
24April2026, captured26November2026; rawSHA256
1d125abcacf9eb1d8b4e9b5d16b94e63a39eed0cd7b05c36196a5ee010248653.
51d(2) and6b entitlement wording from717/2004 applies in2025 and2026.
Full source quotes and condition inventory: ownfi/liquidation_gain_law_evidence.json.

Six explicit assertions supply eligible seller6(1)(1), full fixed-asset share
entitlement6b(2) (calendar holding and share identity, property-company exclusion
and issuer qualification), no taxable recapture6b(3), an ordinary realised fiscal
liquidation gain, inclusion in profit and absence of a prior exemption.
Ownership days alone do not establish qualification. Missing facts retain prior
arithmetic. A positive liquidationGain represents the ordinary fiscal gain already
included in company.profit; it is not gross distribution proceeds.
-/
namespace FiGlobal.LiquidationGain
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD "company"

def eligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  g.entity == .company && [2025, 2026].contains g.year &&
  ["fiLiquidationSeller6Verified", "fiLiquidationTaxFreeShares6bVerified",
   "fiLiquidationNoTaxableRecaptureVerified", "fiLiquidationOrdinaryFiscalGainVerified",
   "fiLiquidationGainIncludedInProfit", "fiLiquidationGainNotPreviouslyExempted"].all
    (fun key => boolField co key false) &&
  !boolField co "participationPropertyRich" false &&
  -- EVL6b(2)(1),2025/2026: "vähintään kymmenen prosentin" =1000basis points.
  ((co.getObjVal? "participationBp").isError || intField co "participationBp" 0 >= 1000)

def exemption (g : CanonGlobal) : Int :=
  if eligible g then pos (intField (companyJ g) "liquidationGain" 0) else 0

def adjust (g : CanonGlobal) : CanonGlobal :=
  let x := exemption g
  if x == 0 then g else
  -- EVL51d(2),6b(1)-(3): exempt ordinary fiscal gain once; preserve included profit.
  let co := (companyJ g).setObjVal! "exemptIncome"
    (toJson (intField (companyJ g) "exemptIncome" 0 + x))
  { g with company := { g.company with exemptIncome := g.company.exemptIncome + x },
           raw := g.raw.setObjVal! "company" co }

def wrapFamily (f : Family) : Family :=
  { f with run := fun a g previous =>
      (f.run a (adjust g) previous).map fun c =>
        if exemption g > 0 && c.oecd == .cit && c.tax == "Yhteisön tulovero" then
          { c with statute := c.statute ++
            "; EVL51d(2),6(1)(1),6b(1)-(3): qualified ordinary fiscal liquidation gain excluded; seller, full share entitlement, absence of recapture and accounting inclusion explicitly supplied" }
        else c }

def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || ![2025, 2026].contains g.year ||
      intField (companyJ g) "liquidationGain" 0 <= 0 then [] else
  if eligible g then
    ["FI EVL51d(2): qualified ordinary fiscal liquidation gain excluded. Seller, full6b share entitlement, absence of recapture, fiscal character, inclusion in profit and no prior exemption are explicit inputs."]
  else
    ["FI positive liquidationGain: EVL51d(2) exemption requires explicit eligible seller, full6b share entitlement, no taxable recapture, ordinary fiscal gain included in profit and no prior exemption. Missing classifications retain prior arithmetic."]

def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun a g => m.unsupported a g ++ diagnostics g }

def dated (d : DatedModel) : DatedModel :=
  let prior := FiGlobal.ShareLoss.dated d
  { prior with base := wrap prior.base, years := prior.years.map wrap }
end FiGlobal.LiquidationGain
