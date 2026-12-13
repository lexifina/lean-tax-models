import AuGlobal.ShareTreatment
import TaxKernel.Global.LineGuard
import TaxKernel.Keys
import TaxKernel.KeyRead
import AuGlobal.ChargeIds

/-!
Australia, federal company share disposal: ITAA1997 ss104-10(5)(a),104-230(9)(a),
6-5 and6-15(1). A1: "A capital gain or capital loss you make is disregarded if:
(a) you acquired the asset before 20 September 1985". K6 does not happen where
some issuer shares "were listed for quotation in the official list of a stock
exchange in Australia or a foreign country at the time of the other event and
at all times in the period of 5 years before the time of the other event".
6-15(1): "If an amount is not ordinary income, and is
not statutory income, it is not assessable income". Ordinary income is separate.
Official originals/versions/hashes and every condition are recorded in
cover/SG1/AU_company_share_rate_20261127_2008. Both actual annual keys2025
(2024-25) and2026 (2025-26) are supported only for completed June30sales.
https://www.legislation.gov.au/C2004A05138/2025-06-30/2025-06-30/text/original/epub/OEBPS/document_3/document_3.html
https://www.legislation.gov.au/C2004A05138/2026-06-30/2026-06-30/text/original/epub/OEBPS/document_3/document_3.html
The corresponding volume1 originals provide6-5/6-15. Fiscal acquisition and
continuing status, capital character, complete event/listing history, absence
of other income/event treatment and accounting inclusion are explicit proofs,
not derived from current ownership or a raw purchase date. No acquisition,
ownership-reset, indirect-asset, revenue-character or tax-rate method is computed.
Only the verified fiscal gain already in profit is excluded. Other profits,
withholding, previous corporate/individual layers and future years are preserved.
-/
namespace AuGlobal.PreCGTCompanyShare
open Lean TaxKernel TaxKernel.Global

def integer (j : Json) (k : String) (missing : Option Int := some 0) : Option Int :=
  match j.getObjVal? k with
  | .error _ => missing
  | .ok (.num n) =>
    let den : Int := (10 : Int) ^ n.exponent
    if n.mantissa % den == 0 then some (n.mantissa / den) else none
  | _ => none

def verified (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool true) => true
  | _ => false

def matchingDate (j : Json) (date : String) : Bool :=
  match j.getObjVal? TaxKernel.K.«date».name with
  | .error _ => true
  | .ok (.str s) => s == date
  | _ => false

def matchingKind (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«entityKind».name with
  | .error _ => true
  | .ok (.str "company") => true
  | _ => false

def emptyField (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.arr a) => a.isEmpty
  | _ => false

def facts : List String :=
  ["residentOrdinaryCompanyVerified", "oneCompletedDirectShareSaleVerified",
   "eventA1OnlyVerified", "fiscalAcquisitionHistoryVerified",
   "preCGTStatusContinuingVerified", "issuerSomeSharesListedEntirePriorFiveYearsVerified",
   "noDemergerOrSpecialTimingVerified", "noOtherCapitalTaxEventVerified",
   "notOrdinaryOrOtherStatutoryIncomeVerified", "fiscalGainAlreadyInProfitVerified",
   "noPriorGainReductionVerified", "noCapitalLossOrOtherCapitalAdjustmentsVerified",
   "existingCompanyRateStatusVerified", "noExemptEntityOrSpecialRegimeVerified"]

def gain (g : CanonGlobal) : Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let t := co.getObjValD TaxKernel.K.«preCGTShareSale».name
  let y := (integer g.raw "year" none).getD 0
  let amount := (integer t "fiscalGain" none).getD 0
  let acquired := TaxKernel.K.«fiscalAcquisitionDate».str t
  let event := TaxKernel.K.«eventDate».str t
  let baseRate := g.company.flags.contains "baseRate"
  let otherRate := g.company.flags.contains "notBaseRate"
  if g.entity != .company || !g.companyOnly || (y != 2025 && y != 2026) || g.year != y ||
      !matchingKind g.raw || integer t "taxYear" none != some y ||
      event != toString y ++ "-06-30" || !validDate event || !matchingDate g.raw event ||
      !validDate acquired || !(acquired < "1985-09-20") ||
      TaxKernel.K.«instrument».str t != "ordinaryCompanyShare" ||
      amount <= 0 || integer co "shareGain" none != some amount ||
      (integer co "profit" none).getD (-1) < amount ||
      integer co "profit" none != some g.company.profit ||
      integer co "exemptIncome" != some g.company.exemptIncome ||
      g.company.exemptIncome < 0 || g.company.addBacks < 0 ||
      g.company.profit - g.company.exemptIncome < amount ||
      baseRate == otherRate ||
      g.company.flags.contains "exemptEntity" || TaxKernel.K.«exemptEntity».bool co ||
      AuGlobal.ShareTreatment.gainReduction g != 0 ||
      AuGlobal.ShareTreatment.lossAddBack g != 0 ||
      !g.disposals.isEmpty || !g.assets.isEmpty || !g.incomes.isEmpty ||
      !emptyField g.raw "disposals" || !emptyField g.raw "assets" ||
      !emptyField g.raw "incomes" ||
      !facts.all (verified t)
  then 0 else amount

def adjust (g : CanonGlobal) : CanonGlobal :=
  let amount := gain g
  if amount == 0 then g else
  let excluded := g.company.exemptIncome + amount
  let co := (g.raw.getObjValD TaxKernel.K.«company».name).setObjVal! TaxKernel.K.«exemptIncome».name (toJson excluded)
  { g with company := { g.company with exemptIncome := excluded },
           raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def wrapFamily (f : Family) : Family :=
  { f with run := fun args g previous =>
      (f.run args (adjust g) previous).map fun c =>
        if gain g > 0 && c.oecd == .cit && c.isId AuGlobal.ChargeIds.IncomeTaxOnCompanies then
          { c with statute := c.statute ++
              "; ITAA1997 ss104-10(5)(a),104-230(9)(a),6-5,6-15(1): verified continuing pre-CGT completed company share sale, issuer five-year listing, no ordinary/other statutory income; annual2024-25/2025-26" }
        else c }

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with families := m.families.map wrapFamily,
           unsupported := fun args g => m.unsupported args g ++
             (if gain g > 0 then
                ["AU company share sale: the verified continuing pre-CGT fiscal gain already in profit is excluded under ITAA1997ss104-10(5)(a),104-230(9)(a),6-15(1). Complete ordinary/other-income, acquisition/event/listing/accounting and existing rate-status facts are supplied. Ownership-status calculations, unlisted/non-continuous listing, other events, losses, ordinary-income character and tax rates require separate treatment; other profits remain taxed."]
              else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end AuGlobal.PreCGTCompanyShare
