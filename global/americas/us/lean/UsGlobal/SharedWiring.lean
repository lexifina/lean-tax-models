import UsGlobal.IncomeComponents
import UsGlobal.Shared.StatutoryOps
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.FamilyIds
import UsGlobal.ChargeIds

/-!
# United States: shared-interface readers (`UsGlobal.SharedWiring`)

1. `company.redemptionDistributions[]`: 26 U.S.C. §§ 311 (b) (1), 852 (a) (1), 852 (b) (2) (D), 852 (b) (6);
   Cal. R&TC §§ 24870, 24872. A regulated investment company meeting the § 852 (a) (1) 90 % dividend distribution
   requirement does not recognise § 311 (b) gain on appreciated property distributed in redemption of its stock upon
   the demand of a shareholder; non-demand distributions and ordinary corporations recognise § 311 (b) (1) gain.
2. `company.passThroughTaxElection`: Cal. R&TC §§ 19900, 19902, 19904 (2025) and §§ 19910, 19912, 19914 (2026);
   FTB Form 3804 (2025) instructions and Pass-Through Entity Elective Tax guidance. Computes the 9.3 % elective tax
   on consenting qualified taxpayers' qualified net income, enforcing the June 15 prepayment requirement in 2025
   (invalidating the election on shortfall) and allowing election in 2026 even on a June 15 shortfall.
3. `adult.passThroughTaxAllocation`: 26 U.S.C. § 164 (a) (3); IRS Notice 2020-75 § 3.02; Cal. R&TC § 17052.10 (2025)
   and § 17052.11 (2026); FTB Form 3804-CR (2025) instructions. Deducts the owner's share of specified income tax
   paid in the year from federal pass-through income (not California PIT) and applies the nonrefundable 9.3 %
   California PIT credit (with 0 credit on a 2025 June 15 shortfall and a 12.5 % shortfall credit reduction in 2026).
-/

namespace UsGlobal.SharedWiring
open Lean TaxKernel TaxKernel.Global SharedFacts StatutoryOps

def coJson (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def hhJson (g : CanonGlobal) : Json := g.household.raw

def roundNearest1000 (num : Int) : Int := (pos num + 500) / 1000

def june15Deadline (year : Nat) : String :=
  -- June 15, 2025 fell on Sunday (next business day June 16, 2025; FTB PTE payment table note)
  if year == 2025 then "2025-06-16" else toString year ++ "-06-15"

def requiredJune15Payment (priorYearTax : Int) : Int :=
  max 1000 ((pos priorYearTax + 1) / 2)

/-! ## 1. RIC / corporate property distributions in redemption of shares (§§ 311 (b), 852 (b) (6)) -/

def redemptionItemShape : Shape :=
  .object [
    ("eventId", .string []),
    ("distributionDate", .date),
    ("uponShareholderDemand", .boolean),
    ("sharesRedeemedValue", .integer (some 0) none),
    ("propertyFairMarketValue", .integer (some 0) none),
    ("propertyAdjustedBasis", .integer (some 0) none),
    ("gainIncludedInBookProfit", .boolean)
  ]
  ["eventId", "distributionDate", "uponShareholderDemand", "sharesRedeemedValue",
   "propertyFairMarketValue", "propertyAdjustedBasis", "gainIncludedInBookProfit"]
  [("propertyAdjustedBasis", "propertyFairMarketValue")]
  [] false

def redemptionProjection (g : CanonGlobal) : Except String (Option Int) := do
  let co := coJson g
  let js := co.getObjValD TaxKernel.K.«redemptionDistributions».name
  if js == .null || js == .arr #[] then return none
  if g.entity != .company then
    throw "redemptionDistributions requires a company/entity line"
  if fieldPresent co "inKindRedemptions" || fieldPresent co "redemptionGains" then
    throw "conflicting legacy inKindRedemptions/redemptionGains with redemptionDistributions"
  let v := validateRecord (.array redemptionItemShape 1 10000 (some "eventId")) js (Int.ofNat g.year)
    "company.redemptionDistributions"
  if !v.issues.isEmpty then
    throw (String.intercalate "; " (v.issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  let ek := TaxKernel.K.«entityKind».str g.raw
  let isRic := ek == "fund" || g.company.flags.contains "ric"
  let isOrdCorp := ek == "company"
  if !isRic && !isOrdCorp then
    throw "redemptionDistributions requires entityKind fund (RIC) or company (ordinary C corporation)"
  let items := (TaxKernel.K.«redemptionDistributions».arr co).toList
  if items.any (fun r => ((TaxKernel.K.«distributionDate».str r).splitOn "-").head! != toString g.year) then
    throw "distributionDate lies outside the line's tax year"
  if items.any (fun r => TaxKernel.K.«sharesRedeemedValue».int r != TaxKernel.K.«propertyFairMarketValue».int r) then
    throw "boot or unequal redemption consideration requires shareholder § 302/§ 301 boot decomposition"
  let gainOf (r : Json) : Int := pos (TaxKernel.K.«propertyFairMarketValue».int r - TaxKernel.K.«propertyAdjustedBasis».int r)
  let demandBookGain := items.foldl (fun acc r =>
    if TaxKernel.K.«uponShareholderDemand».bool r && TaxKernel.K.«gainIncludedInBookProfit».bool r then acc + gainOf r else acc) 0
  let nonDemandUnbooked := items.foldl (fun acc r =>
    if !TaxKernel.K.«uponShareholderDemand».bool r && !TaxKernel.K.«gainIncludedInBookProfit».bool r then acc + gainOf r else acc) 0
  let allUnbooked := items.foldl (fun acc r =>
    if !TaxKernel.K.«gainIncludedInBookProfit».bool r then acc + gainOf r else acc) 0
  if isRic then
    let ricProfit := g.company.profit - demandBookGain + nonDemandUnbooked
    let dpd := pos g.company.dividendsPaid + pos (TaxKernel.K.«liquidatingDistributions».int co)
    let distOk := (if fieldPresent co "distributionTestMet" then TaxKernel.K.«distributionTestMet».bool co else true)
      && 10 * dpd ≥ 9 * pos ricProfit
    if distOk then
      return some (nonDemandUnbooked - demandBookGain)
    else
      -- Subchapter M Part I inapplicable (§ 852 (a) (1)): § 311 (b) (1) applies to all appreciated distributions
      return some allUnbooked
  else
    return some allUnbooked

/-! ## 2. Elective pass-through entity tax (`company.passThroughTaxElection`, R&TC §§ 19900-19906 / 19910-19916) -/

def pteOwnerShape : Shape :=
  .object [
    ("ownerId", .string []),
    ("ownerKind", .string ["individual", "fiduciary", "estate", "trust", "smllcIndividual", "corporation"]),
    ("consent", .boolean),
    ("qualifiedNetIncome", .integer (some 0) none)
  ]
  ["ownerId", "ownerKind", "consent", "qualifiedNetIncome"]
  [] [] false

def pteElectionShape : Shape :=
  .object [
    ("jurisdiction", .string ["US-CA"]),
    ("taxYear", .integer (some 2021) (some 2030)),
    ("filedOnTimelyOriginalReturn", .boolean),
    ("combinedReportingGroup", .boolean),
    ("allOwnersEligibleClass", .boolean),
    ("priorYearElectiveTaxPaid", .integer (some 0) none),
    ("june15PaymentDate", .date),
    ("june15PaymentAmount", .integer (some 0) none),
    ("owners", .array pteOwnerShape 1 10000 (some "ownerId"))
  ]
  ["jurisdiction", "taxYear", "filedOnTimelyOriginalReturn", "combinedReportingGroup", "allOwnersEligibleClass",
   "priorYearElectiveTaxPaid", "june15PaymentDate", "june15PaymentAmount", "owners"]
  [] [] false

structure PteEntityResult where
  consentingQni : Int
  electiveTax : Int
  statute : String
  deriving Repr

def pteEntityEval (g : CanonGlobal) : Except String (Option PteEntityResult) := do
  let co := coJson g
  let js := co.getObjValD TaxKernel.K.«passThroughTaxElection».name
  if js == .null then return none
  if g.entity != .company then
    throw "passThroughTaxElection requires a company/entity line"
  if fieldPresent co "ptetElected" || fieldPresent co "ptetQualifiedShareBp" then
    throw "conflicting legacy ptetElected/ptetQualifiedShareBp with passThroughTaxElection"
  let v := validateRecord pteElectionShape js (Int.ofNat g.year) "company.passThroughTaxElection"
  if !v.issues.isEmpty then
    throw (String.intercalate "; " (v.issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
  if !(UsGlobal.CorpX.isS g || UsGlobal.CorpX.isPass g) then
    throw "passThroughTaxElection requires a qualifying partnership, LLC taxed as partnership, or S corporation (not a publicly traded partnership)"
  -- Cal. R&TC § 19900 (b) (2025) / § 19910 (2026); FTB PTE guidance (updated 04/23/2026): a qualified entity
  -- "does not include: Publicly traded partnerships", also where § 7704 (c) keeps it a partnership.
  if UsGlobal.CorpX.cb g "publiclyTraded" then return none
  if TaxKernel.K.«taxYear».int js != Int.ofNat g.year then
    throw "passThroughTaxElection.taxYear must match the line's year"
  let jDate := TaxKernel.K.«june15PaymentDate».str js
  if ((jDate.splitOn "-").head! != toString g.year) then
    throw "june15PaymentDate must lie within the election tax year"
  let owners := (TaxKernel.K.«owners».arr js).toList
  let totalOwnerQni := owners.foldl (fun acc o => acc + TaxKernel.K.«qualifiedNetIncome».int o) 0
  if totalOwnerQni > pos g.company.profit then
    throw "sum of owners' qualifiedNetIncome exceeds entity profit"
  let consentingQni := owners.foldl (fun acc o =>
    let okKind := TaxKernel.K.«ownerKind».str o != "corporation"
    if TaxKernel.K.«consent».bool o && okKind then acc + TaxKernel.K.«qualifiedNetIncome».int o else acc) 0
  let reqJune := requiredJune15Payment (TaxKernel.K.«priorYearElectiveTaxPaid».int js)
  let timelyPaid := if decide (jDate ≤ june15Deadline g.year) then TaxKernel.K.«june15PaymentAmount».int js else 0
  let validBase := TaxKernel.K.«filedOnTimelyOriginalReturn».bool js && !TaxKernel.K.«combinedReportingGroup».bool js
    && TaxKernel.K.«allOwnersEligibleClass».bool js
  let valid := validBase && (if g.year ≤ 2025 then timelyPaid ≥ reqJune else true)
  let tax := if valid && consentingQni > 0 then roundNearest1000 (93 * consentingQni) else 0
  let st := if g.year ≤ 2025 then
      "Cal. R&TC §§ 19900 (a)-(b) (9.3 % of consenting qualified taxpayers' QNI), 19902, 19904 (June 15 prepayment required for 2025 election); FTB Form 3804"
    else
      "Cal. R&TC §§ 19910, 19912, 19914 (9.3 % of consenting qualified taxpayers' QNI; 2026-2030 election valid despite June 15 shortfall); FTB PTE guidance"
  return some { consentingQni := consentingQni, electiveTax := tax, statute := st }

/-! ## 3. Owner federal deduction & California PTE credit (`adult.passThroughTaxAllocation`) -/

def pteAllocShape : Shape :=
  .object [
    ("jurisdiction", .string ["US-CA"]),
    ("taxYear", .integer (some 2021) (some 2030)),
    ("entityKind", .string ["sCorp", "partnership", "limitedPartnership", "llp", "llc"]),
    ("ownerKind", .string ["individual", "fiduciary", "estate", "trust", "smllcIndividual"]),
    ("filedOnTimelyOriginalReturn", .boolean),
    ("combinedReportingGroup", .boolean),
    ("allOwnersEligibleClass", .boolean),
    ("consent", .boolean),
    ("qualifiedNetIncomeShare", .integer (some 0) none),
    ("entityConsentingQniTotal", .integer (some 0) none),
    ("priorYearElectiveTaxPaid", .integer (some 0) none),
    ("june15PaymentDate", .date),
    ("june15PaymentAmount", .integer (some 0) none),
    ("entityTaxPaidInYearShare", .integer (some 0) none)
  ]
  ["jurisdiction", "taxYear", "entityKind", "ownerKind", "filedOnTimelyOriginalReturn",
   "combinedReportingGroup", "allOwnersEligibleClass", "consent", "qualifiedNetIncomeShare",
   "entityConsentingQniTotal", "priorYearElectiveTaxPaid", "june15PaymentDate",
   "june15PaymentAmount", "entityTaxPaidInYearShare"]
  [("qualifiedNetIncomeShare", "entityConsentingQniTotal"),
   ("entityTaxPaidInYearShare", "qualifiedNetIncomeShare")]
  [] false

structure OwnerPteAdjust where
  adultIdx : Nat
  fedDeduction : Int
  caCreditAllowed : Int
  deriving Repr

def reduceAdultPassThrough (a : Json) (ded : Int) : Json :=
  if ded ≤ 0 then a else
  -- Notice 2020-75 s. 3.02 (2): the entity that pays the tax «is allowed a deduction for the Specified Income Tax
  -- Payment in computing its taxable income»: an S corporation's payment lowers the shareholder's S corporation
  -- share only (3 Dec 2026); other entity kinds keep the order below.
  let fields := if TaxKernel.K.«entityKind».str (a.getObjValD TaxKernel.K.«passThroughTaxAllocation».name) == "sCorp" then ["sCorpShare"]
    else ["partnershipShare", "sCorpShare", "guaranteedPayments", "selfEmployment"]
  (fields.foldl (fun (cur, left) k =>
    if left ≤ 0 then (cur, 0) else
    let held := pos (intField cur k)
    let cut := min left held
    if cut == 0 then (cur, left)
    else (cur.setObjVal! k (toJson (intField cur k - cut)), left - cut)) (a, ded)).1

def ownerPteEval (g : CanonGlobal) : Except String (Option (List OwnerPteAdjust)) := do
  if g.entity == .company then return none
  let adults := (TaxKernel.K.«adults».arr (hhJson g)).toList
  if !(adults.any (fun a => fieldPresent a "passThroughTaxAllocation")) then return none
  let mut out : List OwnerPteAdjust := []
  for (a, idx) in adults.zipIdx do
    let js := a.getObjValD TaxKernel.K.«passThroughTaxAllocation».name
    if js != .null then
      if fieldPresent a "ptetCredit" then
        throw s!"adult[{idx}]: conflicting legacy ptetCredit with passThroughTaxAllocation"
      let v := validateRecord pteAllocShape js (Int.ofNat g.year) s!"household.adults[{idx}].passThroughTaxAllocation"
      if !v.issues.isEmpty then
        throw (String.intercalate "; " (v.issues.map fun i => i.kind ++ " " ++ i.path ++ ": " ++ i.message))
      if TaxKernel.K.«taxYear».int js != Int.ofNat g.year then
        throw s!"adult[{idx}]: passThroughTaxAllocation.taxYear must match the line's year"
      let jDate := TaxKernel.K.«june15PaymentDate».str js
      if ((jDate.splitOn "-").head! != toString g.year) then
        throw s!"adult[{idx}]: june15PaymentDate must lie within the tax year"
      let ptInc := pos (TaxKernel.K.«partnershipShare».int a) + pos (TaxKernel.K.«sCorpShare».int a)
        + pos (TaxKernel.K.«guaranteedPayments».int a) + pos (TaxKernel.K.«selfEmployment».int a)
      let qni := TaxKernel.K.«qualifiedNetIncomeShare».int js
      if qni > ptInc then
        throw s!"adult[{idx}]: qualifiedNetIncomeShare exceeds the owner's pass-through income"
      let paidShare := TaxKernel.K.«entityTaxPaidInYearShare».int js
      let reqJune := requiredJune15Payment (TaxKernel.K.«priorYearElectiveTaxPaid».int js)
      let timelyPaid := if decide (jDate ≤ june15Deadline g.year) then TaxKernel.K.«june15PaymentAmount».int js else 0
      let validBase := TaxKernel.K.«filedOnTimelyOriginalReturn».bool js && !TaxKernel.K.«combinedReportingGroup».bool js
        && TaxKernel.K.«allOwnersEligibleClass».bool js && TaxKernel.K.«consent».bool js
      let valid := validBase && (if g.year ≤ 2025 then timelyPaid ≥ reqJune else true)
      let baseCr := if valid && qni > 0 then roundNearest1000 (93 * qni) else 0
      let totQni := TaxKernel.K.«entityConsentingQniTotal».int js
      let cr :=
        if !valid || baseCr == 0 then 0
        else if g.year ≥ 2026 && timelyPaid < reqJune && totQni > 0 then
          let shortfall := reqJune - timelyPaid
          let ownerShortfall := shortfall * qni / totQni
          let reduction := roundNearest1000 (125 * ownerShortfall)
          pos (baseCr - reduction)
        else baseCr
      out := out ++ [{ adultIdx := idx, fedDeduction := paidShare, caCreditAllowed := cr }]
  return some out

def applyFedOwnerDeductions (g : CanonGlobal) (adjs : List OwnerPteAdjust) : CanonGlobal :=
  let h := hhJson g
  let adults := (TaxKernel.K.«adults».arr h).toList
  let adults' := adults.zipIdx.map fun (a, i) =>
    match adjs.find? (·.adultIdx == i) with
    | some adj => reduceAdultPassThrough a adj.fedDeduction
    | none => a
  let h' := h.setObjVal! TaxKernel.K.«adults».name (Json.arr adults'.toArray)
  match parseCanon h' with
  | .ok c => { g with household := c, raw := if fieldPresent g.raw "household" then g.raw.setObjVal! TaxKernel.K.«household».name h' else h' }
  | .error _ => g

/-! ## Wrapping the dated model -/

def withCompanyProfitDelta (g : CanonGlobal) (delta : Int) : CanonGlobal :=
  if delta == 0 then g else
  let co := (coJson g).setObjVal! TaxKernel.K.«profit».name (toJson (g.company.profit + delta))
  { g with
    company := { g.company with profit := g.company.profit + delta },
    raw := g.raw.setObjVal! TaxKernel.K.«company».name co }

def isStatePitCharge (c : Charge) : Bool :=
  c.oecd == .pit && (c.level == .state || c.isId (UsGlobal.ChargeIds.statePit .CA) || c.isId UsGlobal.ChargeIds.caPitNonresident)

def wrapModel (m : GlobalModel) : GlobalModel :=
  let fedPitWrapped := fun args (c : Canon) => m.pit args c
  let m1 : GlobalModel :=
    { m with
      pit := fun args c =>
        -- when invoked via computeGlobal on a household with passThroughTaxAllocation, m.route gFed already reduced c
        fedPitWrapped args c,
      route := fun g =>
        match ownerPteEval g with
        | .ok (some adjs) => m.route (applyFedOwnerDeductions g adjs)
        | _ => m.route g,
      families := m.families.map (fun f =>
        { f with run := fun args g prev =>
            -- check company errors first
            match redemptionProjection g, pteEntityEval g, ownerPteEval g with
            | .error _, _, _ => []
            | _, .error _, _ => []
            | _, _, .error _ => []
            | .ok redOpt, .ok pteOpt, .ok ownOpt =>
              let gCo := match redOpt with | some d => withCompanyProfitDelta g d | none => g
              let gRun :=
                match ownOpt with
                | some adjs =>
                  -- federal capital stacking sees reduced federal pass-through income; state families see unreduced CA income
                  if f.id == some UsGlobal.FamilyIds.capitalGains || f.id == some AmerCommon.capitalStackId then applyFedOwnerDeductions gCo adjs else gCo
                | none => gCo
              let baseCharges := f.run args gRun prev
              let extraPte :=
                if f.id == some UsGlobal.FamilyIds.caFranchise then
                  match pteOpt with
                  | some r =>
                    if r.electiveTax > 0 then
                      [charge .cit "California elective tax on pass-through entities" r.consentingQni id
                        (fun _ => r.electiveTax) (level := .state) (statute := r.statute)]
                    else []
                  | none => []
                else []
              baseCharges ++ extraPte }) ++ [
        { name := "1100 California pass-through entity elective tax credit",
          covers := [],
          run := fun _ g prev =>
            match ownerPteEval g with
            | .ok (some adjs) =>
              let totCr := adjs.foldl (fun n x => n + x.caCreditAllowed) 0
              if totCr ≤ 0 then [] else
              let stateDue := prev.foldl (fun n c => if isStatePitCharge c then n + c.due else n) 0
              let used := min totCr (pos stateDue)
              if used ≤ 0 then [] else
              let st := if g.year ≤ 2025 then
                  "Cal. R&TC § 17052.10 (nonrefundable 9.3 % credit for consenting owner's QNI; 5-year carryover); 26 U.S.C. § 164 (a) (3), IRS Notice 2020-75 § 3.02"
                else
                  "Cal. R&TC § 17052.11 (nonrefundable 9.3 % credit less 12.5 % of pro-rata June 15 prepayment shortfall; 5-year carryover); 26 U.S.C. § 164 (a) (3), IRS Notice 2020-75 § 3.02"
              [flatCharge .pit "California pass-through entity elective tax credit" (-used) (level := .state) (statute := st)]
            | _ => [] }
      ],
      unsupported := fun args g =>
        let base := m.unsupported args g
        let e1 := match redemptionProjection g with
          | .error msg => ["1200 redemption distribution facts not modelled (grade C): " ++ msg]
          | .ok _ => []
        let e2 := match pteEntityEval g with
          | .error msg => ["1200 pass-through tax election facts not modelled (grade C): " ++ msg]
          | .ok _ => []
        let e3 := match ownerPteEval g with
          | .error msg => ["1100 pass-through tax allocation facts not modelled (grade C): " ++ msg]
          | .ok _ => []
        base ++ e1 ++ e2 ++ e3 }
  m1

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }

end UsGlobal.SharedWiring
