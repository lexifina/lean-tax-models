import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Pennsylvania personal income tax, tax years 2025 and 2026

Tax Reform Code of 1971 (Act of Mar. 4, 1971, P.L. 6, No. 2), Article III, as consolidated by the Pennsylvania General
Assembly (record of 2026-11-10). Called from `UsGlobal.States.statePit` for household `usState` "PA" (residents) and,
for any other `usState`, from the state family when `paSourceIncome` is given (nonresidents).

§ 302 (a), (b): 3.07 % on each dollar of the eight classes of § 303 (a); no standard deduction or exemptions exist in the
article. Each class is its own base: a net loss in a class is not set against another class, and on a joint return each
spouse's class is computed apart (one spouse's business loss does not reduce the other's profit). No loss is carried to
another year. Household inputs (per adult in `adults[]`, else on the household for the first adult):
| key | provision |
|---|---|
| `wages`, `electiveDeferrals` (401(k)/403(b) deferrals left out of the wages given), `unreimbursedEmployeeExpenses` | § 303 (a) (1) (i), (ii) (B), (E) (compensation; deferrals are compensation); 61 Pa. Code ch. 101 not used |
| `pension` | § 301 (d) (iii) (retirement benefits after retirement age are not compensation): left out at age 60 or over, compensation below |
| `selfEmployment`, `federalBonusDepreciation`, `paDepreciation` | § 303 (a) (2), (a.2) (net profits; the federal bonus depreciation is added back and the straight-line amount deducted) |
| `capitalGains` | § 303 (a) (3) (net gains less net losses, no rate preference) |
| `rentalIncome` | § 303 (a) (4) |
| `dividends` | § 303 (a) (5) |
| `interest`, `usObligationInterest` | § 303 (a) (6) (obligations free from state tax are out) |
| `gamblingWinnings`, `lotteryWinnings`, `gamblingLosses` | § 303 (a) (7) (cash Pennsylvania Lottery prizes included) |
| `estateTrustIncome` | § 303 (a) (8) |
| `pa529Contribution`, `pa529Beneficiaries` | § 303 (a.7) (1) (deduction to the IRC § 2503 (b) amount, $19,000 for 2025 and 2026, per beneficiary) |
| `hsaContribution` | § 303 (a.6) (IRC § 223 applies: contributions not taxed) |
| `studentLoanInterest` | § 303 (a.11) (to $2,500, from 2025) |
| `otherStateTaxPaid`, `otherStateIncome` | § 314 (credit at most the PA tax on the income taxed by the other state) |
| `paSourceIncome` (nonresident) | § 302 (b) |
Social Security benefits are in no class (no key read). Tax forgiveness: § 304 (d) on poverty income (§ 301 (o.2)).
-/

namespace UsGlobal.PaPit
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw

def hasObjKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def rateBp : Int := 307

def adultsRaw (g : CanonGlobal) : List Json :=
  match (hr g).getObjValD TaxKernel.K.«adults».name with | .arr a => a.toList | _ => []

/-- A per-adult key, falling back to the household key for the first adult. -/
def akey (g : CanonGlobal) (i : Nat) (k : String) : Int :=
  let a := ((adultsRaw g).drop i).headD Json.null
  if i == 0 then intField a k (intField (hr g) k) else intField a k

/-- The eight § 303 (a) classes, each floored at nil: compensation and net profits per adult, the rest for the household. -/
def classes (g : CanonGlobal) : List Int :=
  let hh := g.household
  let inc (p : IncomeKind → Bool) : Int := isum ((g.incomes.filter (fun i => p i.kind)).map (·.amount))
  let comp : Int := isum (hh.adults.zipIdx.map fun (a, i) =>
    pos (a.wages + pos (akey g i "electiveDeferrals") + (if a.age ≥ 60 then 0 else a.pension + pos (akey g i "iraDistributions"))
      - pos (akey g i "unreimbursedEmployeeExpenses") - pos (akey g i "hsaContributions")))
    + pos (inc (fun k => k == IncomeKind.wages))
  let h := hr g
  -- 72 P.S. § 7303(a)(2), (a.2) and 72 P.S. §§ 216, 217 (Act 45 of 2025, eff. tax years > 2024):
  -- PA PIT does not incorporate IRC § 174/174A (allows current deduction for ordinary/necessary R&E expenses);
  -- IRC § 168(n) QPP bonus depreciation is disallowed and added back; IRC § 163(j) has no effect in PA PIT.
  let extraProfit : Int :=
    if g.year ≥ 2025 && (hasObjKey h "businessNetProfits" || hasObjKey h "qualifiedProductionProperty") then
      pos (TaxKernel.K.«businessNetProfits».int h - pos (TaxKernel.K.«researchExpenditures».int h)
        + pos (TaxKernel.K.«qualifiedProductionProperty».int h) - pos (TaxKernel.K.«paQppDepreciation».int h))
    else 0
  let profit : Int := isum (hh.adults.zipIdx.map fun (a, i) =>
    pos (a.selfEmployment + pos (akey g i "federalBonusDepreciation") - pos (akey g i "paDepreciation")))
    + pos (inc (fun k => k == IncomeKind.selfEmployment || k == IncomeKind.services))
    + extraProfit
  -- 72 P.S. § 7303(a)(3)(vii) (principal residence sale gain exclusion when ownership & use requirements are met):
  let homeGain : Int :=
    if g.year ≥ 2025 && hasObjKey h "homeSaleGain" && !TaxKernel.K.«principalResidence».bool h then
      pos (TaxKernel.K.«homeSaleGain».int h)
    else 0
  let gains : Int := pos (hh.capitalGains + homeGain)
  let rents : Int := pos (hh.rentalIncome + inc (fun k => k == IncomeKind.rent || k == IncomeKind.royalty))
  let divs : Int := pos (hh.dividends + inc (fun k => k == IncomeKind.dividend))
  let intr : Int := pos (hh.interest - pos (TaxKernel.K.«usObligationInterest».int (hr g)) + inc (fun k => k == IncomeKind.interest))
  let gamb : Int := pos (TaxKernel.K.«gamblingWinnings».int h + TaxKernel.K.«lotteryWinnings».int h - pos (TaxKernel.K.«gamblingLosses».int h))
  let trust : Int := pos (TaxKernel.K.«estateTrustIncome».int h)
  [comp, profit, gains, rents, divs, intr, gamb, trust]

/-- § 304 (d): share of the tax forgiven, in per cent. -/
def forgivenPct (married : Bool) (nDep : Int) (poverty : Int) : Int :=
  let lim := (if married then 13000 else 6500) + 9500 * nDep
  if poverty ≤ lim then 100 else
  let steps := (poverty - lim + 249) / 250
  if steps ≥ 10 then 0 else 100 - 10 * steps

/-- Pennsylvania Property Tax/Rent Rebate Program (53 P.S. §§ 6926.1303, 6926.1304(a)(2), 6926.704(d),
Taxpayer Relief Act as amended by Act 7 of 2023; 2025 claim-year CPI-indexed schedule from PA DOR 2025
PA-1000 Instruction Booklet pp. 2-3, 13 & REV-1900, also applied for 2026 as latest published schedule).
Triggers for year >= 2025 when `propertyTaxPaid` or `rentPaid` is given for a PA resident:
- Eligibility (§ 6926.1304(a)(2)): age >= 65 (claimant or spouse), widow/widower age >= 50, or permanently disabled age >= 18.
- Eligibility income (§ 6926.1303): excludes 50% of Social Security (`socialSecurity` / `socialSecurityBenefits`),
  SSI (`ssi`), SSP (`ssp`), and Railroad Retirement Tier 1 (`railroadRetirementTier1`); includes wages, net self-employment,
  pensions/annuities/IRA/RR Tier 2, interest (including tax-exempt), dividends, net capital gains, net rent, gambling, other income.
- 2025-2026 standard schedule: $0-$8,550 -> $1,000; $8,551-$16,040 -> $770; $16,041-$19,240 -> $460; $19,241-$48,110 -> $380; >$48,110 -> $0.
  Capped at `propertyTaxPaid + 20% of rentPaid`.
- Supplemental homeowner rebate (§§ 6926.1304(a)(2), 6926.704(d); PA-1000 p. 13): +50% of base rebate for homeowners
  with eligibility income <= $32,070 in Philadelphia, Pittsburgh, or Scranton, or statewide paying > 15% of eligibility income
  in property taxes; total rebate capped at qualifying tax/rent paid.
Not modelled: partial-year ownership/residency schedules A-G, nursing home / co-op special rules, deceased claimant prorations. -/
def paPropertyRebateCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let hh := g.household
  let y := g.year
  let hasKey (j : Json) (k : String) : Bool :=
    match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
  let a0 := (adultsRaw g).headD Json.null
  let nonres : Bool := (h.getObjValD TaxKernel.K.«resident».name) == Json.bool false || TaxKernel.K.«nonresident».bool h
    || (a0.getObjValD TaxKernel.K.«resident».name) == Json.bool false || (a0.getObjValD TaxKernel.K.«taxResident».name) == Json.bool false
  if y < 2025 || nonres || (!hasKey h TaxKernel.K.«propertyTaxPaid».name && !hasKey h TaxKernel.K.«rentPaid».name) then [] else
  let propTax : Int := pos (TaxKernel.K.«propertyTaxPaid».int h)
  let rentPaid : Int := pos (TaxKernel.K.«rentPaid».int h)
  let qualAmt : Int := propTax + divR .down (rentPaid * 20) 100
  let maxAge : Int :=
    if hh.adults.isEmpty then pos (TaxKernel.K.«age».int h)
    else hh.adults.foldl (fun acc a => max acc a.age) (pos (TaxKernel.K.«age».int h))
  let isWidow : Bool :=
    TaxKernel.K.«widow».bool h || TaxKernel.K.«widower».bool h
    || (adultsRaw g).any (fun a => TaxKernel.K.«widow».bool a || TaxKernel.K.«widower».bool a)
  let isDisabled : Bool :=
    TaxKernel.K.«disabled».bool h || TaxKernel.K.«permanentlyDisabled».bool h
    || (adultsRaw g).any (fun a => TaxKernel.K.«disabled».bool a || TaxKernel.K.«permanentlyDisabled».bool a)
  let eligible : Bool := maxAge ≥ 65 || (isWidow && maxAge ≥ 50) || (isDisabled && maxAge ≥ 18)
  let inc (p : IncomeKind → Bool) : Int := isum ((g.incomes.filter (fun i => p i.kind)).map (·.amount))
  let ssTotal : Int :=
    if hh.adults.isEmpty then
      pos (TaxKernel.K.«socialSecurity».int h) + pos (TaxKernel.K.«socialSecurityBenefits».int h)
        + pos (TaxKernel.K.«ssi».int h) + pos (TaxKernel.K.«ssp».int h) + pos (TaxKernel.K.«railroadRetirementTier1».int h)
    else
      isum (hh.adults.zipIdx.map fun (_, i) =>
        let ssA := max (pos (akey g i "socialSecurity")) (pos (akey g i "socialSecurityBenefits"))
        ssA + pos (akey g i "ssi") + pos (akey g i "ssp") + pos (akey g i "railroadRetirementTier1"))
  let wagesAll : Int :=
    max (pos (TaxKernel.K.«wages».int h)) (isum (hh.adults.map (fun a => pos a.wages)))
    + pos (inc (fun k => k == IncomeKind.wages))
  let seAll : Int :=
    pos ((if hh.adults.isEmpty then TaxKernel.K.«selfEmployment».int h
          else isum (hh.adults.map (·.selfEmployment)))
         + inc (fun k => k == IncomeKind.selfEmployment || k == IncomeKind.services))
  let pensionAll : Int :=
    if hh.adults.isEmpty then
      pos (TaxKernel.K.«pension».int h) + pos (TaxKernel.K.«iraDistributions».int h) + pos (TaxKernel.K.«railroadRetirementTier2».int h)
    else
      isum (hh.adults.zipIdx.map fun (a, i) =>
        pos a.pension + pos (akey g i "iraDistributions") + pos (akey g i "railroadRetirementTier2"))
  let otherInc : Int :=
    pos (hh.interest + inc (fun k => k == IncomeKind.interest))
    + pos (hh.dividends + inc (fun k => k == IncomeKind.dividend))
    + pos hh.capitalGains
    + pos (hh.rentalIncome + inc (fun k => k == IncomeKind.rent || k == IncomeKind.royalty))
    + pos (TaxKernel.K.«gamblingWinnings».int h + TaxKernel.K.«lotteryWinnings».int h - pos (TaxKernel.K.«gamblingLosses».int h))
    + pos (TaxKernel.K.«estateTrustIncome».int h)
    + pos (TaxKernel.K.«alimonyReceived».int h)
    + pos (TaxKernel.K.«unemployment».int h)
    + pos (TaxKernel.K.«otherIncome».int h)
  let eligInc : Int :=
    if hasKey h TaxKernel.K.«eligibilityIncome».name then pos (TaxKernel.K.«eligibilityIncome».int h)
    else if hasKey h TaxKernel.K.«householdIncome».name then pos (TaxKernel.K.«householdIncome».int h)
    else divR .down ssTotal 2 + wagesAll + seAll + pensionAll + otherInc
  let maxReb : Int :=
    if eligInc ≤ 8550 then 1000
    else if eligInc ≤ 16040 then 770
    else if eligInc ≤ 19240 then 460
    else if eligInc ≤ 48110 then 380
    else 0
  let baseRebate : Int := if eligible && maxReb > 0 then min maxReb qualAmt else 0
  let cityNorm : String :=
    (if TaxKernel.K.«city».str h != "" then TaxKernel.K.«city».str h
     else if TaxKernel.K.«municipality».str h != "" then TaxKernel.K.«municipality».str h
     else TaxKernel.K.«localJurisdiction».str h).toLower.trimAscii.toString
  let isSuppCity : Bool := cityNorm == "philadelphia" || cityNorm == "pittsburgh" || cityNorm == "scranton"
  let suppQual : Bool :=
    eligible && propTax > 0 && baseRebate > 0 && eligInc ≤ 32070
    && (isSuppCity || propTax * 100 > eligInc * 15)
  let suppRebate : Int := if suppQual then divR .down (baseRebate * 50) 100 else 0
  let totalRebate : Int := min qualAmt (baseRebate + suppRebate)
  [charge .propertyRecurrent "Pennsylvania property tax/rent rebate" qualAmt id (fun _ => 0)
    (credit := totalRebate) (refundable := true) (level := .state)
    (statute := s!"53 P.S. §§ 6926.1303, 6926.1304(a)(2), 6926.704(d) (PA-1000 2025/2026 PTRR: eligible={eligible}, eligInc={eligInc} incl. 50% of SS/SSI/RR1 {ssTotal}, maxReb={maxReb}, base={baseRebate}, supp={suppRebate}, total={totalRebate})")]

def charges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let hh := g.household
  let y := g.year
  let cls := classes g
  let income := isum cls
  -- § 303 (a.7) (1), (a.11): deductions that may not take taxable income below nil
  let ded529 := min (pos (TaxKernel.K.«pa529Contribution».int h)) (19000 * max 1 (TaxKernel.K.«pa529Beneficiaries».int h 1))
  let dedSl := if y ≥ 2025 then min 2500 (pos (TaxKernel.K.«studentLoanInterest».int h)) else 0
  -- § 302 (b): a nonresident on the classes from Pennsylvania sources: `paSourceIncome` when given, otherwise the
  -- compensation and net profits classes (input assumption: the work is done in Pennsylvania)
  let a0 := (adultsRaw g).headD Json.null
  let nonres : Bool := (h.getObjValD TaxKernel.K.«resident».name) == Json.bool false || TaxKernel.K.«nonresident».bool h
    || (a0.getObjValD TaxKernel.K.«resident».name) == Json.bool false || (a0.getObjValD TaxKernel.K.«taxResident».name) == Json.bool false
  let paSrc : Int := match h.getObjVal? TaxKernel.K.«paSourceIncome».name with
    | .ok (.num _) => pos (TaxKernel.K.«paSourceIncome».int h)
    | _ => cls.headD 0 + (cls.drop 1).headD 0
  let taxable := if nonres then pos (min paSrc income - ded529 - dedSl) else pos (income - ded529 - dedSl)
  let tax := divR .down (taxable * rateBp) BP
  -- § 314 (residents only)
  let osInc := min (pos (TaxKernel.K.«otherStateIncome».int h taxable)) taxable
  let osCr : Int := if taxable ≤ 0 || nonres then 0 else min (pos (TaxKernel.K.«otherStateTaxPaid».int h)) (divR .down (tax * osInc) taxable)
  -- § 304 (d): poverty income (§ 301 (o.2)) includes income from obligations free from tax; retirement benefits excluded
  let married : Bool := hh.married && TaxKernel.K.«filingStatus».str h != "MFS"
  let poverty := income + pos (TaxKernel.K.«usObligationInterest».int h)
  let pct := forgivenPct married (hh.children.length : Int) poverty
  let forgiven := divR .down ((tax - osCr) * pct) 100
  -- 72 P.S. § 7304.2 (Child and Dependent Care Enhancement Tax Credit; PA-40 Schedule DC / Act 45 of 2025):
  -- 100% of federal IRC § 21 credit calculated using 2022 IRC percentages (35% at AGI <= $15,000, -1% per $2,000
  -- down to 20% above $43,000), qualifying expenses capped at $3,000 (1 dependent) or $6,000 (2+ dependents),
  -- max credit $1,050 / $2,100, 100% refundable.
  let cdccCharges : List Charge :=
    if y ≥ 2025 && !nonres && hasObjKey h "childCareExpenses" then
      let deps : Int := max (hh.children.length : Int) (pos (TaxKernel.K.«dependents».int h))
      let expCap : Int := if deps ≥ 2 then 6000 else if deps == 1 then 3000 else 0
      let qualExp : Int := min expCap (pos (TaxKernel.K.«childCareExpenses».int h))
      let agi : Int := if hasObjKey h "federalAgi" then pos (TaxKernel.K.«federalAgi».int h) else income
      let steps : Int := if agi ≤ 15000 then 0 else (agi - 15000 + 1999) / 2000
      let cdccPct : Int := max 20 (35 - steps)
      let cdcc : Int := divR .down (qualExp * cdccPct) 100
      [charge .pit "Pennsylvania personal income tax (Child and Dependent Care Enhancement Credit)" qualExp id (fun _ => 0)
        (credit := cdcc) (refundable := true) (level := .state)
        (statute := s!"72 P.S. § 7304.2 (PA-40 Schedule DC; 2022 IRC § 21 percentages, {cdccPct}% of ${qualExp} capped at ${expCap} for {deps} dependent(s), 100% refundable)")]
    else []
  -- 72 P.S. Art. XVI-W.1 (Working Pennsylvanians Tax Credit, Act 45 of 2025, eff. tax years 2025-2026):
  -- Refundable state EITC equal to 10% of the federal Earned Income Tax Credit.
  let wptcCharges : List Charge :=
    if y ≥ 2025 && !nonres && hasObjKey h "federalEitc" then
      let fedEitc : Int := pos (TaxKernel.K.«federalEitc».int h)
      let wptc : Int := divR .down (fedEitc * 10) 100
      [charge .pit "Pennsylvania personal income tax (Working Pennsylvanians Tax Credit)" fedEitc id (fun _ => 0)
        (credit := wptc) (refundable := true) (level := .state)
        (statute := s!"72 P.S. Art. XVI-W.1 (Act 45 of 2025 Working Pennsylvanians Tax Credit: 10% of federal EITC ${fedEitc}, refundable)")]
    else []
  [charge .pit "Pennsylvania personal income tax" taxable id (fun _ => tax) (credit := min tax (osCr + forgiven)) (level := .state)
    (statute := s!"Tax Reform Code of 1971 § 302 (a) (3.07 % on each dollar), § 303 (a) (1)-(8) classes [{cls}] each floored at nil (no cross-class or spousal loss offset, no carryover), (a.2) (no federal bonus depreciation), (a.6), (a.7) (529 to $19,000 per beneficiary), (a.11), § 301 (d) (retirement benefits and Social Security outside compensation), § 304 (d) (tax forgiveness {pct} %), § 314 (resident credit){if nonres then ", § 302 (b) (nonresident: Pennsylvania-source classes)" else ""}")]
  ++ cdccCharges ++ wptcCharges ++ paPropertyRebateCharges g

/-- § 302 (b): a nonresident pays 3.07 % on the classes of income from Pennsylvania sources (`paSourceIncome`). -/
def nonresCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if TaxKernel.K.«usState».str h == "PA" then [] else
  let baseNonres : List Charge :=
    match h.getObjVal? TaxKernel.K.«paSourceIncome».name with
    | .ok (.num _) =>
      let src := pos (TaxKernel.K.«paSourceIncome».int h)
      [charge .pit "Pennsylvania personal income tax (nonresident)" src id (fun b => divR .down (b * rateBp) BP) (level := .state)
        (statute := "Tax Reform Code of 1971 § 302 (b): 3.07 % on each dollar of the § 303 classes received from sources within the Commonwealth (reciprocal agreements on compensation are not applied)")]
    | _ => []
  -- 72 P.S. § 7324(a) (Tax Reform Code of 1971 § 324(a)): mandatory 3.07% withholding by partnerships and
  -- PA S corporations on PA-source income allocable to nonresidents.
  let pteWithholding : List Charge :=
    if g.year ≥ 2025 && (hasObjKey h "paPartnershipIncome" || hasObjKey h "paSCorpIncome" || hasObjKey h "paPteIncome") then
      let pteInc : Int := pos (TaxKernel.K.«paPartnershipIncome».int h) + pos (TaxKernel.K.«paSCorpIncome».int h) + pos (TaxKernel.K.«paPteIncome».int h)
      [charge .pit "Pennsylvania nonresident pass-through entity withholding" pteInc id (fun b => divR .down (b * rateBp) BP) (level := .state)
        (statute := "72 P.S. § 7324(a) (Tax Reform Code of 1971 § 324(a)): mandatory 3.07% withholding by partnerships and PA S corporations on nonresident PA-source income")]
    else []
  baseNonres ++ pteWithholding

/-- Corporate net income tax (Tax Reform Code of 1971 Article IV) for a company line with `stateCit.state` "PA":
§ 401 (3) 1. (a) federal taxable income `income`; (q) the IRC § 168 (k) deduction `federalBonusDepreciation` added back,
(r) the additional deduction `paDepreciation` allowed; (t) intangible expenses paid to affiliates added back (from 2015;
before: `addBackRulesBefore2015`); 2. (a) (1) (v) apportioned by the sales factor alone (`paSales` / `totalSales`);
4. (c) (1) (VIII), (IX) and § 401.1 (a), (b) net loss deduction: losses from years before 2025 (`nolCarryforward`) up to
40 % of taxable income; from 2026 losses from 2025 on (`nolCarryforward2025`) up to 50 % less the share already
deducted; § 402 (b) rate 7.99 % (2025), 7.49 % (2026). -/
def cnitCharges (g : CanonGlobal) (sc : Json) : List Charge :=
  -- 72 P.S. § 7401(3)1.(t) (Tax Reform Code of 1971 § 401(3)1.(t), added by Act 52 of 2013 § 15, eff. after 2014):
  -- (t)(1) disallows deductions for intangible expenses/costs or interest expenses/costs paid, accrued or incurred
  -- directly or indirectly with an affiliated entity, with credit for affiliate tax paid capped at PA tax on the addback;
  -- (t)(2) exception where transaction did not have tax avoidance as principal purpose and was at arm's length;
  -- (t)(3) exception for affiliate domiciled in a foreign nation with a comprehensive US income tax treaty;
  -- (t)(4) conduit exception where affiliate directly or indirectly paid an unrelated person.
  let y := g.year
  let hasKey (k : String) : Bool :=
    match sc.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
  let inc := if hasKey "income" then TaxKernel.K.«income».int sc else TaxKernel.K.«corporateIncome».int sc
  let intangible : Int := pos (TaxKernel.K.«intangibleExpensesToAffiliates».int sc) + pos (TaxKernel.K.«affiliateIntangibleExpense».int sc)
  let interest : Int := pos (TaxKernel.K.«interestExpensesToAffiliates».int sc) + pos (TaxKernel.K.«affiliateInterestExpense».int sc)
  let treatyEx : Bool := TaxKernel.K.«treatyException».bool sc
  let ppEx : Bool := TaxKernel.K.«principalPurposeException».bool sc || (TaxKernel.K.«nonTaxBusinessPurpose».bool sc && TaxKernel.K.«armsLength».bool sc)
  let conduitEx : Bool := TaxKernel.K.«conduitException».bool sc
  let conduitPaid : Int := pos (TaxKernel.K.«conduitPayment».int sc)
  let add : Int :=
    if TaxKernel.K.«addBackRulesBefore2015».bool sc || treatyEx || ppEx || conduitEx then 0
    else pos (intangible + interest - conduitPaid)
  let dep : Int := pos (TaxKernel.K.«federalBonusDepreciation».int sc) - pos (TaxKernel.K.«paDepreciation».int sc)
  -- 72 P.S. §§ 216, 217 (Act 45 of 2025, eff. tax years beginning after Dec 31, 2024):
  -- CNIT decouples from OBBBA: add back federal domestic/foreign R&E expensing under IRC § 174A/174 and deduct
  -- 20% per taxable year (5-year amortization); add back IRC § 168(n) QPP expensing; apply IRC § 163(j) as in effect Dec 31, 2024.
  let reTotal : Int := pos (TaxKernel.K.«domesticResearchExpensing».int sc) + pos (TaxKernel.K.«foreignResearchExpensing».int sc)
  let reDed : Int := if hasKey "paResearchAmortization" then pos (TaxKernel.K.«paResearchAmortization».int sc) else divR .down (reTotal * 20) 100
  let reAdd : Int := pos (reTotal - reDed)
  let qppAdd : Int := pos (TaxKernel.K.«qualifiedProductionProperty».int sc) - pos (TaxKernel.K.«paQppDepreciation».int sc)
  let s163jAdd : Int := pos (TaxKernel.K.«sec163jObbbaAdjustment».int sc)
  let act45Add : Int := if y ≥ 2025 then reAdd + qppAdd + s163jAdd else 0
  let ti1 : Int := inc + add + dep + act45Add
  let total := TaxKernel.K.«totalSales».int sc
  let hasPaSales : Bool := match sc.getObjVal? TaxKernel.K.«paSales».name with | .ok (.num _) => true | _ => false
  let ti2 : Int := if total > 0 && hasPaSales
    then divR .down (ti1 * min total (pos (TaxKernel.K.«paSales».int sc))) total else ti1
  -- 72 P.S. §§ 7401(3)2.(a)(18), 7402(c); PA DOR Corporation Tax Bulletin 2019-04:
  -- Separate-company filing (no combined reporting); $500,000 PA-source gross receipts bright-line economic nexus threshold.
  let noNexus : Bool := y ≥ 2025 && hasKey "paGrossReceipts"
    && (sc.getObjValD TaxKernel.K.«physicalPresence».name == Json.bool false)
    && pos (TaxKernel.K.«paGrossReceipts».int sc) < 500000
  let base0 := if noNexus then 0 else pos ti2
  let d1 : Int := min (pos (TaxKernel.K.«nolCarryforward».int sc)) (divR .down (base0 * 40) 100)
  let d2 : Int := if y ≥ 2026 then min (pos (TaxKernel.K.«nolCarryforward2025».int sc)) (pos (divR .down (base0 * 50) 100 - d1)) else 0
  let base := pos (base0 - d1 - d2)
  let r : Int := if y ≥ 2026 then 749 else 799
  let appAdd : Int := if total > 0 && hasPaSales
    then divR .down (add * min total (pos (TaxKernel.K.«paSales».int sc))) total else add
  let affTax : Int := max (pos (TaxKernel.K.«affiliateTaxPaid».int sc)) (pos (TaxKernel.K.«affiliateTaxBeforeCredits».int sc))
  let appAffTax : Int := if hasKey "affiliateApportionmentBp"
    then divR .down (affTax * pos (TaxKernel.K.«affiliateApportionmentBp».int sc)) BP else affTax
  let affCredit : Int := if add > 0 && affTax > 0 then min appAffTax (divR .down (appAdd * r) BP) else 0
  [charge .cit "State corporate income tax (PA)" base id (fun b => pos (divR .down (b * r) BP - affCredit)) (level := .state)
    (statute := s!"Tax Reform Code of 1971 § 401 (3) 1. (q), (r) (bonus depreciation added back), (t) (72 P.S. § 7401(3)1.(t) affiliate intangible/interest addback {add}, conduit/treaty/principal-purpose exceptions, affiliate tax credit {affCredit}), 2. (a) (1) (v) (sales factor only), 4. (c) (1) and § 401.1 (net loss deduction {d1 + d2}: 40 % for pre-2025 losses, 50 % in 2026 with post-2024 losses), § 402 (b) ({r} bp)")]

/-- Inheritance tax (Tax Reform Code of 1971 Article XXI): § 2106 (tax on every transfer at the § 2116 rates), § 2116 (a)
(1) 4.5 % to grandparents, parents, lineal descendants and a child's spouse, (1.1) (ii) nil to a husband or wife, (1.2) nil
from a child aged 21 or younger to a parent, (1.3) 12 % to a sibling, (1.4) nil to a child aged 21 or younger from a parent,
(2) 15 % to all others; (b) (1) on the value less the Part VI deductions (§ 2127: administration, family exemption,
funeral, gravestone and similar expenses, input `deductions`); § 2142: 5 % discount on tax paid within three months.
transfers[] with `kind` "inheritance" and `region` "PA" (or the household `usState` "PA"): `value`, `relation` (spouse,
child, grandchild, lineal, parent, grandparent, childSpouse, sibling, other), `heirAge`, `decedentAge`, `deductions`,
`paidWithinMonths`. Exemptions of § 2111 (life insurance, charities, farms, small businesses, service deaths) and
gifts within a year of death (§ 2107 (c) (3)) are not modelled. -/
def inheritanceCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let ts : List Json := match g.raw.getObjValD TaxKernel.K.«transfers».name with | .arr a => a.toList | _ => []
  let transferCharges : List Charge :=
    ts.zipIdx.filterMap fun (t, i) =>
      if TaxKernel.K.«kind».str t != "inheritance" || !(TaxKernel.K.«region».str t == "PA" || (TaxKernel.K.«region».str t == "" && TaxKernel.K.«usState».str h == "PA")) then none else
      let rel := TaxKernel.K.«relation».str t
      let young (k : String) : Bool := match t.getObjVal? k with | .ok (.num _) => intField t k ≤ 21 | _ => false
      let rate : Int :=
        if rel == "spouse" then 0
        else if rel == "parent" && young "decedentAge" then 0
        else if rel == "child" && young "heirAge" then 0
        else if (["child", "grandchild", "lineal", "parent", "grandparent", "childSpouse"] : List String).contains rel then 450
        else if rel == "sibling" then 1200
        else 1500
      let base := pos (TaxKernel.K.«value».int t - pos (TaxKernel.K.«deductions».int t))
      let tax := divR .down (base * rate) BP
      let disc : Int := match t.getObjVal? TaxKernel.K.«paidWithinMonths».name with
        | .ok (.num _) => if TaxKernel.K.«paidWithinMonths».int t ≤ 3 then divR .down (tax * 5) 100 else 0
        | _ => 0
      some (charge .estate "Pennsylvania inheritance tax" base id (fun _ => tax) (credit := disc) (event := s!"transfer {i + 1}") (level := .state)
        (statute := s!"Tax Reform Code of 1971 §§ 2106, 2116 (a) ({rel}: {rate} bp), (b) (1), 2127 (deductions), 2142 (5 % discount within three months)"))
  -- 72 P.S. § 9107(c)(3) (Tax Reform Code of 1971 § 2107(c)(3), PA DOR REV-584):
  -- Transfers made within one year of death are included in the decedent's taxable estate to the extent
  -- exceeding $3,000 per donee per calendar year, taxed at § 2116(a) rates.
  let giftCharges : List Charge :=
    if g.year ≥ 2025 && TaxKernel.K.«usState».str h == "PA" && hasObjKey h "giftWithinOneYearOfDeath" then
      let gross : Int := pos (TaxKernel.K.«giftWithinOneYearOfDeath».int h)
      let donees : Int := max 1 (TaxKernel.K.«doneeCount».int h 1)
      let base : Int := pos (gross - 3000 * donees)
      let rel : String := if TaxKernel.K.«doneeRelation».str h != "" then TaxKernel.K.«doneeRelation».str h else TaxKernel.K.«relation».str h
      let rate : Int :=
        if rel == "spouse" then 0
        else if (["child", "grandchild", "lineal", "parent", "grandparent", "childSpouse"] : List String).contains rel then 450
        else if rel == "sibling" then 1200
        else 1500
      let tax : Int := divR .down (base * rate) BP
      [charge .estate "Pennsylvania inheritance tax (gift within one year of death)" base id (fun _ => tax) (level := .state)
        (statute := s!"72 P.S. § 9107(c)(3) (REV-584: transfers within 1 year of death less $3,000 per donee; {rel}: {rate} bp)")]
    else []
  transferCharges ++ giftCharges

end UsGlobal.PaPit
