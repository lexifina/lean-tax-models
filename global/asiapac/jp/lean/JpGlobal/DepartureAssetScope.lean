import JpGlobal.DepartureResidenceScope
import TaxKernel.Keys
import TaxKernel.KeyRead
import JpGlobal.FamilyIds
import JpGlobal.ChargeIds

/-!
Japan, national income tax, 2025 and 2026: a fully verified original restricted
employee-share portfolio outside the securities in Income Tax Act60-2(1).
Order170(1)(1): 「特定譲渡制限付株式又は承継譲渡制限付株式で、同項に規定する
譲渡についての制限が解除されていないもの」, with domestic-source income under
Act161(1)(12). Only original ordinary shares, actual work performed in Japan,
and both service-consideration requirements of Order84(1) are supported here.
Order84(2): 「譲渡についての制限がされており、かつ…期間…が設けられている」
and specified service/performance-based terms for corporate acquisition without
payment. Restrictions include pledging and other disposition under Order84(1).
Every condition is supplied as verified evidence for the complete portfolio;
an ordinary lock, citizenship or yearsResident alone does not establish it.
Act60-2(5): 「金額が一億円未満…については、適用しない」. All covered securities
are excluded and there are no other securities, anonymous partnership interests
or unsettled contracts, so the statutory aggregate is zero at either valuation
time. This layer computes no acquisition, option, successor or wage valuation.
Official articles, original words, URLs, version dates and raw hashes:
cover/SG1/JP_exit_asset_years_20261128_105820/SOURCE_CONDITIONS.md and its
NEW_SELECTED_ORIGINALS/EMPLOYEE_DEFINITION_ORIGINALS compressed extracts.
https://laws.e-gov.go.jp/law/340AC0000000033
https://laws.e-gov.go.jp/law/340CO0000000096
The new selected definitions match every held 2025/2026 revision; Act60-2(5)'s
previous completed nineteen-version check is carried, not repeated.
Both actual year modules are wrapped. Mixed, released, successor, option,
non-domestic-source, incomplete and malformed evidence leaves existing output.
-/
namespace JpGlobal.DepartureAssetScope
open Lean TaxKernel TaxKernel.Global
open JpGlobal.DepartureResidenceScope

def keys : List String :=
  ["actualResidentDepartureVerified", "completeDeparturePortfolioVerified",
   "noOtherSecuritiesOrAnonymousPartnershipInterestsVerified",
   "noUnsettledMarginOrWhenIssuedContractsVerified",
   "noUnsettledDerivativeContractsVerified",
   "noRelevantPriorDeferralOrPostDepartureAdjustmentsVerified",
   "allSharesOriginalNotSuccessorVerified", "serviceClaimExchangeVerified",
   "genuineServiceConsiderationVerified", "specifiedRestrictionPeriodVerified",
   "dispositionIncludingPledgeRestrictedVerified",
   "qualifyingCorporateFreeAcquisitionTermsVerified",
   "restrictionsUnreleasedAtDepartureVerified", "domesticPhysicalEmploymentSourceVerified"]

def residentFact (a : Json) : Bool :=
  match a.getObjVal? TaxKernel.K.«taxResident».name with
  | .error _ => true
  | .ok (.bool true) => true
  | _ => false

def event (g : CanonGlobal) : Option String :=
  let t := g.raw.getObjValD TaxKernel.K.«jpDepartureAssetExclusion».name
  let h := g.raw.getObjValD TaxKernel.K.«household».name
  let adults := TaxKernel.K.«adults».arr h
  let a := adults.getD 0 Json.null
  let y := (integer g.raw "year" none).getD 0
  let date := TaxKernel.K.«date».str t
  let assets := TaxKernel.K.«assets».arr g.raw
  if g.entity != .household || (y != 2025 && y != 2026) || g.year != y ||
      integer t "taxYear" none != some y || integer t "person" none != some 0 ||
      g.household.adults.length != 1 || adults.size != 1 ||
      !residentFact a || !validDate date || (date.take 4).toString != toString y ||
      TaxKernel.K.«departureDate».str a != date ||
      !matchingDate g.raw "date" date || !matchingPeriod h y date ||
      !matchingPeriod a y date || !matchingPeriod g.household.raw y date ||
      TaxKernel.K.«criterion».str t != "allOriginalSpecificRestrictedEmployeeShares" ||
      assets.isEmpty || assets.size != g.assets.length ||
      integer t "assetCount" none != some (Int.ofNat assets.size) ||
      !keys.all (verified t) ||
      !(g.assets.zipIdx.all fun (x, i) =>
        let r := assets.getD i Json.null
        x.person == 0 && integer r "person" none == some 0 &&
        (x.kind == .listedShares || x.kind == .unlistedShares) &&
        (TaxKernel.K.«kind».str r == "listedShares" || TaxKernel.K.«kind».str r == "unlistedShares") &&
        integer r "value" none == some x.value && decide (x.value > 0) &&
        ((integer r "cost" none).map (fun n => decide (n ≥ 0))).getD false &&
        matchingPeriod r y date)
  then none else some date

def wrapFamily (f : Family) : Family :=
  if f.id != some JpGlobal.FamilyIds.crossBorderAndTimeConceptsCxx then f else
  { f with run := fun args g p =>
      match event g with
      | none => f.run args g p
      | some date => (f.run args g p).filter (fun c =>
          !(c.isId JpGlobal.ChargeIds.DepartureTax && c.event == s!"departure {date}")) }

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map wrapFamily
    unsupported := fun args g => m.unsupported args g ++
      (if (event g).isSome then
        ["JP national deemed-departure charge omitted under IncomeTaxAct60-2(1),(5)/Order170(1)(1): complete original employee-share portfolio verified as specific service-consideration restricted shares, with prescribed corporate free-acquisition terms and unreleased disposition restrictions, generating domestic-source remuneration for actual work in Japan. No other qualifying securities, anonymous partnership interests, unsettled contracts or prior adjustments are included. Ordinary income, subsequent release valuation, mixed portfolios, options, successors, losses, credits, collection and return rounding are not computed by this layer."]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end JpGlobal.DepartureAssetScope
