import FrGlobal.CxeConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import FrGlobal.ChargeIds

/-!
France, central corporate tax: declared pure long-term participation loss.
CGI219 I a quinquies, final paragraph: "l'excédent éventuel des moins-values
à long terme afférentes aux titres de participation définis au troisième alinéa
... ne sont plus imputables ou reportables à partir des exercices ouverts
à compter du 1er janvier 2007." This read historical-start denial applies to
both2025 and2026 on externally verified eligible titles and financial periods.
No ownership, holding-period or rate figure is introduced. The full2025 title
qualification chain is not certified by this module. Third-paragraph accounting,
voting and issuer classification must be supplied under the applicable law;
Finance2026 art15 applies its accounting amendment to financial years closed
from31December2025. Qualification is an explicit input assertion, not inferred.
Official CGI https://www.legifrance.gouv.fr/codes/texte_lc/LEGITEXT000006069577
Held france-law.git HEAD:codes/code-general-des-impots-cgi/219.md,
version2026-02-21, SHA256
ca0839497851fa9d4d5c21bebf43babef77f286608708051fdc9a538d32f1ced.
Original text, source version, annual scope and every condition are recorded in
cover/SG1/FR_PARTICIPATION_LOSS_OPERATIVE.json.
Only a homogeneous realised loss already included in profit, not previously
added back, with no positive long-term gains, is adjusted. Property-rich,
noncooperative, special-regime, internal-transfer, group and liquidation inputs
must be explicitly false. Their treatment and mixed positive-gain periods require
separate classification. An absent condition does not activate this correction.
-/
namespace FrGlobal.ParticipationLoss
open TaxKernel TaxKernel.Global Lean

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def knownFalse (co : Json) (key : String) : Bool :=
  match co.getObjVal? key with
  | .ok (.bool false) => true
  | _ => false
def eligible (g : CanonGlobal) : Bool :=
  let co := companyJ g
  g.entity == .company && [2025, 2026].contains g.year &&
  ["frParticipationLossCorporateTaxpayer", "frParticipationLossTitles219IaQuinquies",
   "frParticipationLossLongTermTreatmentVerified", "frParticipationLossRealisedHomogeneous",
   "frParticipationLossIncludedInProfit", "frParticipationLossNotPreviouslyAddedBack",
   "frParticipationLossNoPositiveLongTermGains", "frParticipationLossExerciseFrom2007"].all
    (fun key => boolField co key false) &&
  ["participationPropertyRich", "frParticipationLossNonCooperative",
   "frParticipationLossSpecialRegime", "frParticipationLossInternalTransfer",
   "frParticipationLossTaxGroup", "frParticipationLossLiquidation"].all (knownFalse co)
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
        if addBack g > 0 && c.oecd == .cit && c.isId FrGlobal.ChargeIds.ImpotSurLesSocietes then
          { c with statute := c.statute ++
            "; CGI219Iaquinquies final paragraph: excess qualifying long-term participation loss not imputable or reportable from financial years opened2007 onward; declared pure realised loss included in profit, not previously added back; title/period classification explicit, excluded branches not assessed" }
        else c }
def diagnostics (g : CanonGlobal) : List String :=
  if g.entity != .company || ![2025, 2026].contains g.year ||
      TaxKernel.K.«shareGain».int (companyJ g) 0 >= 0 then [] else
  if eligible g then
    ["FR CGI219Iaquinquies: declared pure long-term participation loss added back. Applicable-year title/account/period classification is an input assertion; full2025 eligibility is not automatically certified. Positive-gain periods, property-rich/noncooperative issuers, special regimes, internal transfers, groups and liquidation need separate treatment."]
  else
    ["FR negative shareGain: long-term participation-loss denial requires explicit corporate-taxpayer/title/long-term/realised-loss/profit/no-prior-adjustment/no-positive-gain/financial-period facts and explicit absence of excluded branches. Unclassified inputs retain previous monetary computation."]
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end FrGlobal.ParticipationLoss
