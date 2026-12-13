import AuGlobal.CxeConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import AuGlobal.ChargeIds

/-!
Australia, federal company share gains: ITAA1997 ss768-505,768-510,768-515,
768-520 and ordinary net capital losses under ss102-5,102-10.
Official compilations250 (1July2024),258 (1July2025),266 (1July2026),
URLs/raw hashes/original words and condition ledger in
cover/SG1/AU_share_20261127/evidence.json. These cover annual keys2025
(2024-25) and2026 (2025-26); the relevant768-G text matches across all three.

768-505(1)(a): "direct voting percentage of 10% or more ... throughout a
12 month period" beginning "no earlier than 24 months before" the CGT event.
768-520(1): "round ... to the nearest whole percentage point (rounding a
number ending in .5 upwards)"; "less than 10%—zero"; "10% or more, but less
than 90%—that result"; "90% or more—100%".
102-10(2): "You cannot deduct from your assessable income a net capital
loss for any income year." Company profits contain only explicitly declared
ordinary fiscal gain/loss amounts; no inference from current participation.

Gain scope: ordinary resident corporate seller, foreign issuer, verified
calendar voting history, qualifying non-finance share/event, single fiscal
gain without other capital offsets/concessions, included once in profit.
Market election, sufficient evidence, statutory asset classification and
absence of subsidiary/insurance/AFI/group special methods are explicit facts.
The minimum direct voting percentage over the verified period is an input;
10% is tested here. Market numerator/denominator and half-up percentage
rounding are modelled. Only exact whole-unit gain reductions are represented.
Unsupported classification/method/fractional amounts preserve arithmetic.
Loss scope: ordinary corporate realised share loss, no capital gain offsets,
included in profit, not already added back. No capital-loss carryforward or
mixed gain/loss allocation is computed. No rate is introduced.
-/
namespace AuGlobal.ShareTreatment
open TaxKernel TaxKernel.Global Lean

def gainFacts : List String :=
  ["auShareGainResidentCorporateSellerVerified", "auShareGainForeignIssuerVerified",
   "auShareGainVotingHistoryVerified", "auShareGainOrdinaryShareAndEventVerified",
   "auShareGainSingleUnmodifiedGainVerified", "auShareGainIncludedInProfit",
   "auShareGainNoPreviousReduction", "auShareGainMarketChoiceVerified",
   "auShareGainMarketEvidenceVerified", "auShareGainAssetClassificationVerified",
   "auShareGainNoSpecialAssetMethodsVerified"]
def lossFacts : List String :=
  ["auShareLossOrdinaryCorporateSellerVerified", "auShareLossOrdinaryRealisedCGTVerified",
   "auShareLossNoCapitalGainOffsetsVerified", "auShareLossIncludedInProfit",
   "auShareLossNotPreviouslyAddedBack"]
def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def active (g : CanonGlobal) : Bool := g.entity == .company && [2025, 2026].contains g.year
def verified (co : Json) (facts : List String) : Bool := facts.all (fun k => boolField co k false)
def marketPercent (co : Json) : Int :=
  let total := TaxKernel.K.«auShareGainTotalAssetMarketValue».int co 0
  let asset := TaxKernel.K.«auShareGainActiveAssetMarketValue».int co (-1)
  if total <= 0 || asset < 0 || asset > total then 0 else
  let rounded := (200 * asset + total) / (2 * total)
  if rounded < 10 then 0 else if rounded >= 90 then 100 else rounded
def gainReduction (g : CanonGlobal) : Int :=
  let co := companyJ g
  let gain := TaxKernel.K.«shareGain».int co 0
  let pct := marketPercent co
  if !active g || !verified co gainFacts || gain <= 0 ||
      TaxKernel.K.«auShareGainMinimumDirectVotingBp».int co (-1) < 1000 ||
      TaxKernel.K.«auShareGainMinimumDirectVotingBp».int co (-1) > 10000 ||
      (gain * pct) % 100 != 0 then 0 else gain * pct / 100
def lossAddBack (g : CanonGlobal) : Int :=
  if active g && verified (companyJ g) lossFacts then
    pos (-TaxKernel.K.«shareGain».int (companyJ g) 0) else 0
def adjust (g : CanonGlobal) : CanonGlobal :=
  let reduction := gainReduction g
  let add := lossAddBack g
  if reduction == 0 && add == 0 then g else
  let co0 := (companyJ g).setObjVal! TaxKernel.K.«profit».name (toJson (g.company.profit - reduction))
  let co := co0.setObjVal! TaxKernel.K.«addBacks».name (toJson (g.company.addBacks + add))
  let company := { g.company with
    profit := g.company.profit - reduction
    addBacks := g.company.addBacks + add }
  { g with company := company,
           raw := g.raw.setObjVal! TaxKernel.K.«company».name co }
def wrapFamily (f : Family) : Family :=
  { f with run := fun a g previous =>
      (f.run a (adjust g) previous).map fun c =>
        if c.oecd == .cit && c.isId AuGlobal.ChargeIds.IncomeTaxOnCompanies &&
            (gainReduction g > 0 || lossAddBack g > 0) then
          { c with statute := c.statute ++
            "; ITAA1997 ss768-505,768-510,768-515,768-520: verified ordinary foreign-share market-method gain reduction; ss102-5,102-10: verified ordinary share loss has no ordinary-income deduction; annual2024-25/2025-26" }
        else c }
def diagnostics (g : CanonGlobal) : List String :=
  let co := companyJ g
  if !active g || TaxKernel.K.«shareGain».int co 0 == 0 ||
      !((gainFacts ++ lossFacts).any (fun k => boolField co k false)) then [] else
  ["AU declared share treatment: only complete ordinary corporate/gain-loss/accounting classifications are used. Gain requires verified voting history and market election/assets, with exact whole-unit reduction. Book/default gain methods, special asset methods, capital-loss allocation/carryforward and incomplete facts require separate treatment."]
def wrap (m : GlobalModel) : GlobalModel :=
  { m with families := m.families.map wrapFamily,
           unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end AuGlobal.ShareTreatment
