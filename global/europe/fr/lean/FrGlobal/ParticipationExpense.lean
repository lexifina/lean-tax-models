import FrGlobal.CxeConcepts
import TaxKernel.Keys
import FrGlobal.ChargeIds

/-!
France, national corporate participation-disposal expense, 2025 and 2026.
CGI219 I a quinquies; official BOI-IS-BASE-20-20-10-20,3April2024 to present,
https://bofip.impots.gouv.fr/bofip/4948-PGP.html/identifiant=BOI-IS-BASE-20-20-10-20-20240403
SHA25641f86b4fa2fbea69c63567294ff139131e7ffdf3b417c8cdecde369541cf1b06.
65: "une plus-value nette à long terme";95: "montant brut des plus-values de
cession";115: "égale à 12 %", "exercices clos à compter du 31 décembre 2012".
127: gains100000/200000,loss200000 => net100000,gross300000,expense36000.
The current generated relief leaves12%of NET. For verified simple realised
ledgers with a positive net, this layer adds12%of(gross-positive minus net).
No generated file is edited. Existing supported relief must equal88%; its
ownership/day selector is a bridge to the existing model, not certification
of the legal title or calendar holding conditions. The latter are explicit
applicable-year input facts. BOI-IS-BASE-20-20-10-10 versions3May2017/22July2026
SHA25678c7fe0b1e0674fc81953fda3d7f1922f0b64751c3a8ffc52c4271d4b2fe4ab3/
7dd080009497f9b8f40c1836ab532317d5a78a9916031cf7bf867a88ba5bbceb;
Finance2026-103art15II applies its account amendment to exercises closed from
31December2025, so legal classification is never inferred from the year label.
All qualifying gains/losses must be included in profit and the annual ledger;
no prior adjustment, group, deferral, provision, fiduciary/partnership,
liquidation, internal transfer, excluded issuer, foreign tax or special regime.
This narrow layer does not classify those branches or alter pure net losses.
Only integral12%amounts are supported: this is a representation restriction,
not a statutory threshold or a newly asserted tax rounding rule.
Full original quotations, dates, exclusions and input dispositions are in
cover/SG1/FR_gross_fee_20261127_1744/OPERATIVE_CONDITIONS.md.
-/
namespace FrGlobal.ParticipationExpense
open TaxKernel TaxKernel.Global Lean

def yes : List String :=
  ["frParticipationExpenseCorporateTaxpayerVerified",
   "frParticipationExpenseTitlesAndAccountsVerified",
   "frParticipationExpenseCalendarHoldingVerified",
   "frParticipationExpenseApplicablePeriodVerified",
   "frParticipationExpenseCompleteRealisedLedgerVerified",
   "frParticipationExpenseNetIncludedInProfitVerified",
   "frParticipationExpenseNoPriorAdjustmentVerified"]

def no : List String :=
  ["participationPropertyRich", "frParticipationExpenseNonCooperative",
   "frParticipationExpensePortfolioManagementIssuer",
   "frParticipationExpenseTradingOrCollectiveInvestmentTitles",
   "frParticipationExpenseTelevisionControlDisposal",
   "frParticipationExpenseSpecialRegime", "frParticipationExpenseInternalTransfer",
   "frParticipationExpenseTaxGroup", "frParticipationExpenseLiquidation",
   "frParticipationExpenseDeferralOrProvisions",
   "frParticipationExpensePartnershipOrFiduciary",
   "frParticipationExpenseForeignTaxOrTreatyAdjustment"]

def companyJ (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def boolean (j : Json) (k : String) (expected : Bool) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b == expected
  | _ => false
def integer (j : Json) (k : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? k with
  | .error _ => missing
  | .ok (.num n) =>
    let denominator : Int := (10 : Int) ^ n.exponent
    if n.mantissa % denominator == 0 then some (n.mantissa / denominator) else none
  | _ => none
def currentRelief (g : CanonGlobal) : Bool :=
  let p := if g.year == 2025 then FrGlobal.CxeConcepts.params else FrGlobal.CxeConcepts.params26
  match p.gain with
  | some r => FrGlobal.CxeConcepts.propOk r (companyJ g) &&
      FrGlobal.CxeConcepts.partBp r (companyJ g) == 8800
  | none => false

def supplement (g : CanonGlobal) : Int :=
  let co := companyJ g
  let net := (integer co "shareGain" none).getD (-1)
  let gross := (integer co "frParticipationExpenseGrossPositiveGains" none).getD (-1)
  let day := (integer co "participationHeldDays" none).getD (-1)
  if g.entity != .company || ![2025,2026].contains g.year ||
      integer g.raw "year" none != some (Int.ofNat g.year) ||
      integer co "frParticipationExpenseTaxYear" none != some (Int.ofNat g.year) ||
      !yes.all (fun k => boolean co k true) || !no.all (fun k => boolean co k false) ||
      net <= 0 || gross <= net || day < 0 || net % 25 != 0 || gross % 25 != 0 ||
      integer co "profit" none != some g.company.profit ||
      integer co "addBacks" != some g.company.addBacks || !currentRelief g ||
      !["liquidationGain", "groupLossClaimed", "shippingProfit", "netTonnage",
        "ipRegimeIncome", "patronageRefunds", "dividendsReceived",
        "foreignDividendsReceived"].all (fun k => integer co k == some 0)
  then 0 else (gross - net) * 1200 / 10000

def adjust (g : CanonGlobal) : CanonGlobal :=
  let x := supplement g
  if x == 0 then g else
  let co := (companyJ g).setObjVal! TaxKernel.K.«addBacks».name (toJson (g.company.addBacks + x))
  { g with company := { g.company with addBacks := g.company.addBacks + x },
           raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def wrapFamily (f : Family) : Family :=
  { f with run := fun a g previous =>
      (f.run a (adjust g) previous).map fun c =>
        if supplement g > 0 && c.oecd == .cit && c.isId FrGlobal.ChargeIds.ImpotSurLesSocietes then
          { c with statute := c.statute ++
            "; CGI219Iaquinquies; BOI-IS-BASE-20-20-10-20(2024-04-03)65,95,115,125,127: positive annual net qualifying disposal gain,12%expense on gross positive gains, not net; verified applicable-year simple realised ledger/account/holding/profit/no prior adjustment, excluded branches absent; integral expense only" }
        else c }

def diagnostics (g : CanonGlobal) : List String :=
  let co := companyJ g
  if g.entity != .company || ![2025,2026].contains g.year ||
      (integer co "frParticipationExpenseGrossPositiveGains").getD 0 <= 0 then [] else
  if supplement g > 0 then
    ["FR participation expense:12%of verified gross positive realised gains when annual net is positive. Applicable-year title/account/calendar holding and full ledger are input facts; generated net relief corrected; excluded branches not assessed."]
  else
    ["FR participation expense: existing computation retained; gross/net ledger, applicable-year title/account/calendar holding/profit/no prior adjustment and explicit excluded-branch facts required. Only current88%net relief and integral12%amounts supported; no supplement when gross equals net or annual net is nonpositive."]

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with families := m.families.map wrapFamily,
           unsupported := fun a g => m.unsupported a g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end FrGlobal.ParticipationExpense
