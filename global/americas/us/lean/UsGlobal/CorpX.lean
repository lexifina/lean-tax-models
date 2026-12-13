import UsGlobal.Corporate
import Compare.Extra
import TaxKernel.Keys
import UsGlobal.FamilyIds

/-!
# United States: company lines with an entity kind or optional company inputs (both years)

A company line without `"entityKind"`, without the flags below and without any of `companyKeys` is computed by the
1200 families exactly as before (`special = false`). Otherwise the federal tax (26 U.S.C. § 11, 21 %) and the
California franchise tax (R&TC § 23151) are computed here, on the same `CorpRegime`s, from an adjusted company.

Entity kinds (`"entityKind"`, or `company.flags`):
* `sCorp`: no federal income tax (§ 1363 (a)) except the built-in gains tax (§ 1374, `recognizedBuiltInGain`) and the
  § 4979A excise on prohibited allocations of an S corporation ESOP (§ 409 (p), `prohibitedAllocation`, 50 %);
  California 1.5 % of net income, minimum $800 (R&TC § 23802 (b) (1), (c)).
* `partnership`, `limitedPartnership`, `llp`, `llc`: no federal income tax (§ 701); California $800 annual tax
  (R&TC §§ 17935, 17941, 17948) and, for an LLC, the fee on total income (R&TC § 17942).
* `icDisc` (flag): not subject to the federal income tax (§ 991).
* `reit` (kind or flag) and `fund` / `ric` (flag): dividends paid deduction (§§ 857 (b) (2) (B), 852 (b) (2) (D),
  561, 562 (b) (1) (B) liquidating distributions) when at least 90 % of the investment company or REIT taxable income
  is distributed (§§ 852 (a) (1), 857 (a) (1)); excise of 4 % on the undistributed part of 85 % (REIT, § 4981) or
  98 % (RIC, § 4982) of it; § 852 (b) (6): no gain on property distributed in redemption of shares on demand
  (`redemptionGains`, `inKindRedemptions`).
* `captive` (kind or flag `section831b`): an electing small insurer with premiums up to $2,850,000 (2025, Rev. Proc.
  2024-40) / $2,900,000 (2026, Rev. Proc. 2025-32 § 4.36) meeting the diversification requirements is taxed only on
  taxable investment income (§ 831 (b)).
Adjustments (company record): LIFO (§§ 472, 472 (c) conformity), § 83 (h) option deductions and the § 162 (m) limit,
life insurance (§§ 101 (a), 101 (j), 264 (a) (4), (e), 7702 (g)), § 419, § 197, § 280F / § 179 / § 168 (k)
vehicles, § 404 (k) ESOP dividends, § 994 commission limits, § 245A dividends from foreign corporations, subpart F
(§ 951), GILTI / net CFC tested income (§§ 951A, 250, 960, 78) and FDII / FDDEI (§ 250), the § 3134 retention
credit, California apportionment (R&TC §§ 25110, 25120, 25128, 25128.7, 25135) and the elective tax of R&TC § 19900.
-/

namespace UsGlobal.CorpX
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def coJ (g : CanonGlobal) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | _ => Json.null

def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := Compare.Extra.gi (coJ g) k d
def cb (g : CanonGlobal) (k : String) (d : Bool := false) : Bool := Compare.Extra.gb (coJ g) k d
def cs (g : CanonGlobal) (k : String) : String := Compare.Extra.gs (coJ g) k
def kind (g : CanonGlobal) : String := Compare.Extra.gs g.raw "entityKind"
def hasFlag (g : CanonGlobal) (f : String) : Bool := g.company.flags.contains f

/-- `"law": "pre-YYYY"`: rules changed in YYYY or later applied as before (Compare.Extra.preLaw). -/
def pre (g : CanonGlobal) (c : Nat) : Bool := Compare.Extra.preLaw (Compare.Extra.lawYear g.raw) c

def companyKeys : List String :=
  ["inventoryMethod", "lifoReserveStart", "lifoReserveEnd", "lifoInFinancialStatements", "optionExerciseSpread",
   "stockCompBookExpense", "coveredEmployeeCompensation", "coveredEmployees", "grandfatheredPerformancePay",
   "policyCashValueIncrease", "deathBenefitsReceived", "employerOwnedNoticeConsent", "premiumsPaidOnPolicy",
   "policyLoanInterest", "policyLoanBalance", "keyPersons", "welfareFundContribution", "welfareFundQualifiedCost",
   "amortizableIntangiblesCost", "section197MonthsInYear", "vehicleCost", "vehicleGvwrLbs", "vehicleBusinessUseBp",
   "vehicleAcquired", "esopDividends", "discCommissionPaid", "qualifiedExportReceipts", "discCombinedTaxableIncome",
   "exportPromotionExpenses", "liquidatingDistributions", "distributionTestMet", "redemptionGains",
   "inKindRedemptions", "premiumsWritten", "investmentIncome", "diversificationMet", "recognizedBuiltInGain",
   "prohibitedAllocation", "cfcDividends", "section956Amount", "cfcSubpartFIncome", "cfcSubpartFTaxes",
   "cfcTestedIncome", "cfcTestedForeignTaxes", "cfcQbai", "deductionEligibleIncome",
   "foreignDerivedDeductionEligibleIncome", "fdiiQbai", "ercQualifiedWages", "ercEmployees", "ercEligible",
   "ercClaimFiled", "salesEverywhere", "salesCalifornia", "salesThrowback", "treasuryReceipts",
   "qualifiedBusinessActivity", "propertyCalifornia", "propertyEverywhere", "payrollCalifornia", "payrollEverywhere",
   "unitaryForeignIncome", "unitaryForeignSales", "watersEdgeElection", "pl86272SolicitationOnly",
   "independentContractorSolicitationCA", "partnershipCaSalesShare", "partnershipCaPropertyShare",
   "partnershipCaPayrollShare", "agriculturalGrossReceiptsPct", "qualifiedActivityGrossReceiptsPct",
   "serviceBenefitInCA", "foreignAffiliateIncome", "ptetElected", "ptetQualifiedShareBp",
   "publiclyTraded", "qualifyingIncomeBp", "taxExemptUseLeaseDeductions", "taxExemptUseLeaseIncome",
   "accruedNotEconomicallyPerformed", "spinoffBuiltInGain", "planAcquisitionBp", "investmentAssetsBp",
   "liquidationFromSubsidiary80", "premiumsToForeignInsurers", "reinsurancePremiumsToForeign",
   "unrelatedBusinessTaxableIncome", "performanceBasedCompensation", "cfcLoansShortTerm", "liquidationFromReitOrRic",
   "possessionSourceIncome", "apportionmentElection", "alternativeFuelMixtureGallons", "offHighwayGasolineGallons",
   "offHighwayDieselGallons", "spiritsProofGallons", "flavorProofGallons", "wineProofGallons", "wineGallons",
   "spiritsTotalProofGallons", "fastPayPreferredDividends", "trustOrdinaryIncome", "trustPreferentialIncome",
   "distributionDeduction", "simpleTrust", "grantorTrust", "charitableRemainderTrust"]

def passKinds : List String := ["partnership", "limitedPartnership", "llp", "llc"]

def isS (g : CanonGlobal) : Bool := kind g == "sCorp" || hasFlag g "sCorp"
/-- § 7704 (a), (c): a publicly traded partnership is a corporation unless 90 % or more of its gross income is
qualifying income (interest, dividends, real property rents, gains and income from minerals and natural resources). -/
def ptpCorporation (g : CanonGlobal) : Bool := cb g "publiclyTraded" && ci g "qualifyingIncomeBp" 10000 < 9000

def isPass (g : CanonGlobal) : Bool := passKinds.contains (kind g) && !ptpCorporation g
def isExemptOrg (g : CanonGlobal) : Bool := kind g == "taxExempt"
def isDisc (g : CanonGlobal) : Bool := kind g == "icDisc" || hasFlag g "icDisc"
def isReit (g : CanonGlobal) : Bool := kind g == "reit" || hasFlag g "reit"
def isRic (g : CanonGlobal) : Bool := kind g == "fund" || hasFlag g "ric"
def isCaptive (g : CanonGlobal) : Bool := kind g == "captive" || hasFlag g "section831b"
/-- 26 U.S.C. §§ 641, 664(c), 671, 676(a); Cal. R&TC § 17731: trust lines (grantorTrust / charitableRemainderTrust as entityKind, flag, or bool). -/
def isGrantorTrust (g : CanonGlobal) : Bool :=
  kind g == "grantorTrust" || hasFlag g "grantorTrust" || cb g "grantorTrust" || Compare.Extra.gb g.raw "grantorTrust"

def isCrt (g : CanonGlobal) : Bool :=
  kind g == "charitableRemainderTrust" || hasFlag g "charitableRemainderTrust" || cb g "charitableRemainderTrust" || Compare.Extra.gb g.raw "charitableRemainderTrust"

def isTrust (g : CanonGlobal) : Bool :=
  kind g == "trust" || isGrantorTrust g || isCrt g
    || Compare.Extra.hasAny (coJ g) ["trustOrdinaryIncome", "trustPreferentialIncome", "simpleTrust"]

def special (g : CanonGlobal) : Bool :=
  g.entity == .company &&
    (isS g || passKinds.contains (kind g) || isDisc g || isReit g || isRic g || isCaptive g || isExemptOrg g
      || Compare.Extra.hasAny (coJ g) companyKeys || Compare.Extra.lawYear g.raw != 0 || isTrust g)

/-! ## Adjustments to the federal base (positive: a deduction) -/

def lifoAdj (g : CanonGlobal) : Int :=
  if cs g "inventoryMethod" == "lifo" && cb g "lifoInFinancialStatements" true then
    ci g "lifoReserveEnd" - ci g "lifoReserveStart" else 0

/-- § 162 (m) (1), (4): remuneration of a covered employee above $1,000,000 is not deductible; remuneration under a
written binding contract in effect on 2 November 2017 keeps the old performance-based exception (Pub. L. 115-97
§ 13601 (e) (2)). -/
def m162 (g : CanonGlobal) : Int :=
  pos (ci g "coveredEmployeeCompensation" - ci g "grandfatheredPerformancePay"
    - (if pre g 2018 then pos (ci g "performanceBasedCompensation") else 0) - 1000000 * ci g "coveredEmployees")

def optionsAdj (g : CanonGlobal) : Int := ci g "optionExerciseSpread" - ci g "stockCompBookExpense" - m162 g

def insuranceAdj (g : CanonGlobal) : Int :=
  let db := pos (ci g "deathBenefitsReceived")
  let excl := if cb g "employerOwnedNoticeConsent" true || pre g 2006 then db else min db (pos (ci g "premiumsPaidOnPolicy"))
  let bal := pos (ci g "policyLoanBalance")
  let allowed := 50000 * min 20 (pos (ci g "keyPersons"))
  let disallowed := if bal > allowed && bal > 0 && !pre g 1996 then pos (ci g "policyLoanInterest") * (bal - allowed) / bal else 0
  pos (ci g "policyCashValueIncrease") + excl - disallowed

def welfareAdj (g : CanonGlobal) : Int :=
  if pre g 1984 then 0 else - pos (ci g "welfareFundContribution" - ci g "welfareFundQualifiedCost")

def amortAdj (g : CanonGlobal) : Int :=
  pos (ci g "amortizableIntangiblesCost") * min 12 (ci g "section197MonthsInYear" 12) / 180

/-- § 168 (k) (as amended by Pub. L. 119-21 § 70301: 100 % for property acquired after 19 January 2025; 40 % before
in 2025), § 280F (a) (1) first-year limit for a passenger automobile ($20,200 with bonus, Rev. Proc. 2025-16; applied
in 2026 too), § 280F (d) (5) (A): a vehicle rated above 6,000 pounds gross vehicle weight is not a passenger
automobile; § 280F (b): business use of 50 % or less: straight line over 5 years, half-year convention (10 %). -/
def vehicleAdj (g : CanonGlobal) : Int :=
  let c := pos (ci g "vehicleCost")
  if c == 0 then 0 else
  let use := min 10000 (pos (ci g "vehicleBusinessUseBp" 10000))
  let basis := c * use / 10000
  if use ≤ 5000 then basis / 10 else
  let acq := cs g "vehicleAcquired"
  let bonusPct : Int := if acq == "" || decide ("2025-01-19" < acq) then 100 else 40
  let dep := basis * bonusPct / 100 + (basis - basis * bonusPct / 100) / 5
  if ci g "vehicleGvwrLbs" > 6000 then dep else min dep (20200 * use / 10000)

/-- § 994 (a): the commission an exporter may pay an IC-DISC is the greater of 4 % of qualified export receipts or
50 % of combined taxable income, plus 10 % of export promotion expenses; any excess is not deductible. -/
def discAdj (g : CanonGlobal) : Int :=
  let paid := pos (ci g "discCommissionPaid")
  if paid == 0 then 0 else
  let epe := pos (ci g "exportPromotionExpenses") / 10
  let allowed := max (4 * pos (ci g "qualifiedExportReceipts") / 100) (pos (ci g "discCombinedTaxableIncome") / 2) + epe
  0 - pos (paid - allowed)

def ricAdj (g : CanonGlobal) : Int := if isRic g && cb g "inKindRedemptions" then pos (ci g "redemptionGains") else 0

/-- § 470 (a): losses from tax-exempt use property leased to a tax-exempt entity are deductible only against income
from that lease; § 461 (h): no deduction before economic performance; § 355 (e), (g): gain on the stock of a
controlled corporation distributed as part of a plan by which 50 % or more of either corporation is acquired, or by a
corporation two thirds of whose assets are investment assets, is recognised (profit is given without it); 26 U.S.C.
§§ 332 (a) ("No gain or loss shall be recognized on the receipt by a corporation of property distributed in complete
liquidation of another corporation"), 63 (a), 11 (b): nonrecognition adds zero gain and grants no deduction against
independently stated operating profit (`liquidationFromSubsidiary80`). -/
def otherAdj (g : CanonGlobal) : Int :=
  let spin := pos (ci g "spinoffBuiltInGain")
  let spinTaxed := if ci g "planAcquisitionBp" ≥ 5000 || 3 * ci g "investmentAssetsBp" ≥ 20000 then spin else 0
  0 - (if pre g 2004 then 0 else pos (ci g "taxExemptUseLeaseDeductions" - ci g "taxExemptUseLeaseIncome"))
    - (if pre g 1984 then 0 else pos (ci g "accruedNotEconomicallyPerformed")) - spinTaxed
    + (if pre g 1998 then pos (ci g "liquidationFromReitOrRic") else 0)
    + (if pre g 1996 then pos (ci g "possessionSourceIncome") else 0)

/-- Deductions and exclusions of the federal base that do not depend on the year. -/
def adjustments (g : CanonGlobal) : Int :=
  lifoAdj g + optionsAdj g + insuranceAdj g + welfareAdj g + amortAdj g + vehicleAdj g + pos (ci g "esopDividends")
    + discAdj g + ricAdj g + (if pre g 2018 then 0 else pos (ci g "cfcDividends")) + otherAdj g

/-! ## International: subpart F, GILTI / net CFC tested income, FDII / FDDEI -/

structure Intl where
  inclusion : Int := 0
  deduction : Int := 0
  credit : Int := 0
  deriving Repr, Inhabited

/-- § 951 (a) subpart F income with the § 78 gross-up and the § 960 (a) credit; § 951A and § 250 (a) (1) (B): 2025:
tested income less 10 % of QBAI, deduction 50 %, credit 80 % of the inclusion share of tested foreign income taxes;
2026 (Pub. L. 119-21 §§ 70311, 70312, 70321, 70322): no QBAI reduction, deduction 40 %, credit 90 %. § 250 (a) (1) (A):
2025: deemed intangible income (DEI less 10 % of QBAI) × FDDEI / DEI, deduction 37.5 %; 2026: FDDEI, deduction
33.34 %. The § 904 limitation is applied per category without expense allocation. -/
def intl (year : Nat) (g : CanonGlobal) : Intl :=
  if pre g 2018 then
    -- before Pub. L. 115-97: no § 951A or § 250; § 956 investments in US property included (short-term loans outside
    -- it, Notice 88-108); subpart F with the § 960 credit as now
    let f := pos (ci g "cfcSubpartFIncome")
    let tf := pos (ci g "cfcSubpartFTaxes")
    let i956 := pos (ci g "section956Amount" - ci g "cfcLoansShortTerm")
    { inclusion := f + tf + i956, deduction := 0, credit := min tf (35 * (f + tf) / 100) }
  else
  let y26 := year ≥ 2026
  let f := pos (ci g "cfcSubpartFIncome")
  let tf := pos (ci g "cfcSubpartFTaxes")
  let creditF := min tf (21 * (f + tf) / 100)
  let ti := pos (ci g "cfcTestedIncome")
  let tt := pos (ci g "cfcTestedForeignTaxes")
  let gilti := if y26 then ti else pos (ti - pos (ci g "cfcQbai") / 10)
  let gu := if ti == 0 then 0 else tt * gilti / ti
  let dedPct : Int := if y26 then 40 else 50
  let crPct : Int := if y26 then 90 else 80
  let dei := pos (ci g "deductionEligibleIncome")
  let fd := pos (ci g "foreignDerivedDeductionEligibleIncome")
  -- 26 U.S.C. § 250 (b) (1)-(3) (as amended by Pub. L. 119-21 §§ 70321-70323): FDDEI is a subset of DEI in all years
  let fdii0 := if y26 then min fd dei
    else if dei == 0 then 0 else pos (dei - pos (ci g "fdiiQbai") / 10) * min fd dei / dei
  -- 26 U.S.C. § 250 (a) (2) (A)-(B): when FDII/FDDEI + GILTI/NCTI exceeds taxable income before § 250, reduce proportionally
  let hasCo := g.entity == .company
  let tiBefore250 := pos (g.company.profit - adjustments g + f + tf + gilti + gu - g.company.exemptIncome)
  let sum250 := fdii0 + gilti
  let (fdii, giltiLim) := if hasCo && sum250 > tiBefore250 && sum250 > 0 then
      let ex := sum250 - tiBefore250
      let rFd := ex * fdii0 / sum250
      (pos (fdii0 - rFd), pos (gilti - (ex - rFd)))
    else (fdii0, gilti)
  let gDed := (giltiLim + gu) * dedPct / 100
  let creditG := min (gu * crPct / 100) (21 * (giltiLim + gu - gDed) / 100)
  let fDed := if y26 then fdii * 3334 / 10000 else fdii * 375 / 1000
  { inclusion := f + tf + gilti + gu, deduction := gDed + fDed, credit := creditF + creditG }

/-! ## The federal charge -/

def premiumLimit (year : Nat) : Int := if year ≥ 2026 then 2900000 else 2850000

/-- § 11 (b) (1) before Pub. L. 115-97: 15 % to $50,000, 25 % to $75,000, 34 % above, plus 5 % of the excess over
$100,000 (at most $11,750) and 3 % of the excess over $15,000,000 (at most $100,000). -/
def tax2017 (ti : Int) : Int :=
  let t := pos ti
  let base := 15 * min t 50000 / 100 + 25 * (min t 75000 - min t 50000) / 100 + 34 * pos (t - 75000) / 100
  base + min 11750 (5 * pos (t - 100000) / 100) + min 100000 (3 * pos (t - 15000000) / 100)

/-- Excise credits and payments on fuel and spirits:
* § 6426 (e): alternative fuel mixture credit of $0.50 a gallon, for sales and uses before 1 January 2025
  (§ 6426 (e) (3)): only with `law` pre-2025;
* § 6421 (a), § 6427 (l): gasoline (18.3 cents of the 18.4) and diesel (24.3 cents of the 24.4) used off-highway in a
  trade or business are refunded;
* § 5001 (a) (1), (c): $13.50 per proof gallon, $2.70 on the first 100,000 and $13.34 on the next 22,130,000 proof
  gallons of a producer; § 5010 (a): credit of $13.50 per proof gallon of flavours content (at most 2.5 % of the
  product's proof gallons) and of wine content less the wine tax ($1.07 a wine gallon, § 5041 (b) (1)). -/
def fuelCharges (g : CanonGlobal) : List Charge :=
  let alt := if pre g 2025 then pos (ci g "alternativeFuelMixtureGallons") / 2 else 0
  let fuel := (183 * pos (ci g "offHighwayGasolineGallons") + 243 * pos (ci g "offHighwayDieselGallons")) / 1000
  let pg := pos (ci g "spiritsProofGallons")
  let spirits := if pg == 0 then [] else
    let tier := 270 * min pg 100000 + 1334 * (min pg 22230000 - min pg 100000) + 1350 * pos (pg - 22230000)
    let total := pos (ci g "spiritsTotalProofGallons" pg)
    let flav := min (pos (ci g "flavorProofGallons")) (total * 25 / 1000)
    let wine := pos (1350 * pos (ci g "wineProofGallons") - 107 * pos (ci g "wineGallons"))
    [charge .excise "Federal excise on distilled spirits (§§ 5001, 5010)" pg id (fun _ => tier / 100)
      ((1350 * flav + wine) / 100) (statute := "26 U.S.C. §§ 5001 (a) (1), (c), 5010 (a), 5041 (b) (1)")]
  (if alt + fuel == 0 then [] else
    [flatCharge .excise "Fuel excise credits and refunds (§§ 6426, 6421, 6427)" (0 - alt - fuel)
      (statute := "26 U.S.C. §§ 6426 (e) (expired after 31 December 2024), 6421 (a), 6427 (l), 4081")]) ++ spirits

/-- Trusts (§§ 641, 642 (b), 651, 661, 1 (e), 1 (h), 1411 (a) (2)): taxable income after the distribution deduction
and the exemption ($300 for a trust that must distribute all its income, $100 otherwise), taxed on the § 1 (e) schedule
(2025: 10 % to $3,150, 24 % to $11,450, 35 % to $15,650, 37 %; 2026: $3,300, $11,700, $16,000, Rev. Proc. 2024-40,
2025-32) with net capital gain and qualified dividends at 0 % to $3,250 / $3,300 and 15 % to $15,900 / $16,250, 20 %
above; § 1411: 3.8 % of the lesser of undistributed net investment income and the excess over the start of the top
bracket. A grantor trust (§§ 671-677) and a charitable remainder trust (§ 664 (c)) owe nothing. -/
def trustTax (year : Nat) (ordinary pref : Int) : Int :=
  let y26 := year ≥ 2026
  let (e1, e2, e3) : Int × Int × Int := if y26 then (3300, 11700, 16000) else (3150, 11450, 15650)
  let (z, f) : Int × Int := if y26 then (3300, 16250) else (3250, 15900)
  let sched (x : Int) : Int :=
    let x := pos x
    (10 * min x e1 + 24 * (min x e2 - min x e1) + 35 * (min x e3 - min x e2) + 37 * pos (x - e3)) / 100
  let o := pos ordinary
  let p := pos pref
  let t := o + p
  let at0 := pos (min t z - o)
  let at15 := pos (min t f - max o z)
  let at20 := p - min p (at0 + at15)
  min (sched o + (15 * at15 + 20 * at20) / 100) (sched t) + 38 * min (p + o) (pos (t - e3)) / 1000

def trustCharges (g : CanonGlobal) : List Charge :=
  -- 26 U.S.C. §§ 671, 676(a) (grantor trust) and § 664(c) (CRT): no entity-level income tax
  if isGrantorTrust g || isCrt g then [] else
  let ord0 := ci g "trustOrdinaryIncome"
  let pref0 := pos (ci g "trustPreferentialIncome")
  let dist := pos (ci g "distributionDeduction")
  let ex : Int := if cb g "simpleTrust" then 300 else 100
  let ti := pos (ord0 + pref0 - dist - ex)
  let pref := min pref0 ti
  [charge .pit "Federal income tax on trusts (§ 641)" (ord0 + pref0) (fun _ => ti) (fun _ => trustTax g.year (ti - pref) pref)
    (statute := "26 U.S.C. §§ 641, 642 (b), 651, 661, 1 (e), 1 (h), 1411 (a) (2); Rev. Proc. 2024-40, 2025-32")]

def statuteFed : String :=
  "26 U.S.C. § 11 (b) (21 %), §§ 1363 (a), 1374, 701, 991, 852, 857, 561, 562 (b), 4981, 4982, 831 (b), 472, 83 (h), 162 (m), 101, 264, 419, 197, 280F, 168 (k), 404 (k), 994, 245A, 951, 951A, 250, 960, 78, 4979A"

/-- the distribution test of § 857 (a) (1) (REIT) and § 852 (a) (1) (investment company) as `fedCharges` applies it:
dividends paid of at least 90 % of the taxable income before the dividends paid deduction -/
def fedDistOk (g : CanonGlobal) : Bool :=
  let c := g.company
  let ix := intl g.year g
  let c1 : Company := { c with profit := c.profit - adjustments g + ix.inclusion - ix.deduction }
  let c2 : Company :=
    if isCaptive g && cb g "diversificationMet" true && pos (ci g "premiumsWritten") ≤ premiumLimit g.year then
      { c1 with profit := ci g "investmentIncome", addBacks := 0, exemptIncome := 0, dividendsReceived := 0 }
    else c1
  let r0 := Corporate.regimeFor g.year c (coJ g)
  let c2cf := Corporate.applyCarryforward163j g.year c2 (coJ g)
  let ti := r0.taxableProfit c2cf
  let dpd := pos c.dividendsPaid + pos (ci g "liquidatingDistributions")
    - (if pre g 1997 then 0 else min (pos c.dividendsPaid) (pos (ci g "fastPayPreferredDividends")))
  cb g "distributionTestMet" true && 10 * dpd ≥ 9 * ti

/-- Cal. R&TC § 23101 (b) (2)-(4), (c) (1): factor-presence amounts as revised annually by the Franchise Tax Board
("exceed the lesser of five hundred thousand dollars ($500,000) or 25 percent ..."; "fifty thousand dollars ($50,000)";
"The Franchise Tax Board shall annually revise the amounts"). Source: FTB "Doing business in California" table
(ftb.ca.gov/file/business/doing-business-in-california.html, updated 11/07/2025) and FTB 2025 Form 100 booklet
("exceed the lesser of $757,070 or 25 percent of the taxpayer's total sales"). Returns (sales, property, payroll).
2026: the FTB had not published the revised amounts when read; the 2025 amounts are carried (logged as unread for 2026). -/
def caFactorPresence (y : Nat) : Int × Int × Int :=
  if y ≥ 2025 then (757070, 75707, 75707)
  else if y == 2024 then (735019, 73502, 73502)
  else if y == 2023 then (711538, 71154, 71154)
  else if y == 2022 then (690144, 69015, 69015)
  else if y == 2021 then (637252, 63726, 63726)
  else if y == 2020 then (610395, 61040, 61040)
  else if y == 2019 then (601967, 60197, 60197)
  else if y == 2018 then (583867, 58387, 58387)
  else if y == 2017 then (561951, 56195, 56195)
  else if y == 2016 then (547711, 54771, 54771)
  else if y == 2015 then (536446, 53644, 53644)
  else (529562, 52956, 52956)

/-- § 23101 (b) (2)-(4): "exceed the lesser of [amount] or 25 percent of the taxpayer's total [sales/property/
compensation]"; without a stated total only the amount applies. -/
def caFactorExceeds (inCa total amount : Int) : Bool :=
  let lim := if total > 0 then min amount (total / 4) else amount
  inCa > 0 && inCa > lim

/-- Cal. R&TC §§ 23101 (a)-(b), 23151 (a): California franchise tax applies to a corporation doing business in California.
Conditions: (a) "actively engaging in any transaction for the purpose of financial gain or profit" in California: input
flag `caActivelyEngaged`; (b) (1) organized or commercially domiciled in California: stated California region;
(b) (2) sales (California sales plus sales thrown back), (b) (3) real and tangible property, (b) (4) compensation, each
over the year's amount or 25 % of the total: modelled; a water's-edge or PTET election presupposes a California return. -/
def hasCaNexus (g : CanonGlobal) : Bool :=
  let (sA, pA, wA) := caFactorPresence g.year
  Corporate.inCalifornia g.company
    || cb g "caActivelyEngaged"
    -- § 23101 (d): "The sales, property, and payroll of the taxpayer include the taxpayer's pro rata or distributive
    -- share of pass-through entities" (partnership or S corporation); § 25136 (a) (1): service sales are in this state
    -- "to the extent the purchaser of the service received the benefit of the services in this state" (2025, 2026)
    || caFactorExceeds (pos (ci g "salesCalifornia") + pos (ci g "salesThrowback") + pos (ci g "serviceBenefitInCA")
         + pos (ci g "partnershipCaSalesShare")) (pos (ci g "salesEverywhere")) sA
    || caFactorExceeds (pos (ci g "propertyCalifornia") + pos (ci g "partnershipCaPropertyShare")) (pos (ci g "propertyEverywhere")) pA
    || caFactorExceeds (pos (ci g "payrollCalifornia") + pos (ci g "partnershipCaPayrollShare")) (pos (ci g "payrollEverywhere")) wA
    || cb g "watersEdgeElection" || cb g "ptetElected"

/-- R&TC §§ 25120, 25128 (a), (b), 25128.7, 25135, 25110: the California share of the business income: single sales
factor (sales in California, plus sales thrown back, § 25135 (a) (2) (B), over sales everywhere without treasury
receipts, § 25120 (f) (2)); a qualified business activity uses property, payroll and double-weighted sales
(§ 25128 (a), (b)); a worldwide combined report adds the foreign unitary affiliates' income and sales, a water's-edge
election (§ 25110) leaves them out. Without California factors the whole profit is Californian; without
`salesEverywhere` the denominator is the company's stated turnover (§ 25120 (f) (1): "all gross receipts"). -/
def caShare (g : CanonGlobal) (income : Int) : Int :=
  let se0 := if pos (ci g "salesEverywhere") > 0 then pos (ci g "salesEverywhere") else pos g.company.turnover
  if se0 == 0 || !Compare.Extra.hasAny (coJ g) ["salesCalifornia", "salesThrowback", "propertyCalifornia", "payrollCalifornia", "serviceBenefitInCA"] then
    income
  else
  -- Cal. R&TC § 25120 (f) (1): "Sales" means all gross receipts of the taxpayer (at least stated turnover and California sales)
  let caS := pos (ci g "salesCalifornia") + pos (ci g "salesThrowback") + pos (ci g "serviceBenefitInCA")
  let se := max se0 (max (pos g.company.turnover) caS)
  let we := cb g "watersEdgeElection"
  -- `foreignAffiliateIncome` read as the foreign unitary affiliates' income when `unitaryForeignIncome` is not stated
  let ufi := if Compare.Extra.hasAny (coJ g) ["unitaryForeignIncome"] then ci g "unitaryForeignIncome" else ci g "foreignAffiliateIncome"
  let inc := income + (if we then 0 else ufi)
  let denom := pos (se - (if pre g 2011 then 0 else pos (ci g "treasuryReceipts")) + (if we then 0 else pos (ci g "unitaryForeignSales")))
  -- each factor's numerator is part of its denominator (§§ 25129, 25132, 25134): no factor above 100 %
  let num := min caS denom
  if denom == 0 then 0 else
  -- § 25128 (b): "more than 50 percent of its 'gross business receipts' from conducting one or more qualified business
  -- activities" (agricultural, extractive, savings and loan, banking, (c)): "the property factor plus the payroll factor
  -- plus the sales factor, and the denominator of which is three" (all years, 2025 and 2026 included)
  let qba := cb g "qualifiedBusinessActivity" || ci g "agriculturalGrossReceiptsPct" > 50
    || ci g "qualifiedActivityGrossReceiptsPct" > 50
  if qba then
    let pe := pos (ci g "propertyEverywhere")
    let pa := pos (ci g "payrollEverywhere")
    let fp := if pe == 0 then 0 else 1000000 * min (pos (ci g "propertyCalifornia")) pe / pe
    let fw := if pa == 0 then 0 else 1000000 * min (pos (ci g "payrollCalifornia")) pa / pa
    let fs := 1000000 * num / denom
    inc * ((fp + fw + fs) / 3) / 1000000
  else if cs g "apportionmentElection" == "threeFactor" && pre g 2013 then
    let pe := pos (ci g "propertyEverywhere")
    let pa := pos (ci g "payrollEverywhere")
    let fp := if pe == 0 then 0 else 1000000 * min (pos (ci g "propertyCalifornia")) pe / pe
    let fw := if pa == 0 then 0 else 1000000 * min (pos (ci g "payrollCalifornia")) pa / pa
    let fs := 1000000 * num / denom
    inc * ((fp + fw + 2 * fs) / 4) / 1000000
  else inc * num / denom

def fedCharges (g : CanonGlobal) : List Charge :=
  let c := g.company
  let r := Corporate.regimeFor g.year c (coJ g)
  let base := Corporate.wht.charges c
  let big := if isS g then
      [charge .cit "Built-in gains tax (§ 1374)" (pos (ci g "recognizedBuiltInGain")) id (fun b => 21 * b / 100)
        (statute := "26 U.S.C. § 1374 (b) (1): the highest § 11 (b) rate (21 %) on the net recognized built-in gain")]
    else []
  let excise4979 := if pos (ci g "prohibitedAllocation") > 0 && !pre g 2005 then
      [charge .cit "Excise on prohibited allocations (§ 4979A)" (pos (ci g "prohibitedAllocation")) id (fun b => b / 2)
        (statute := "26 U.S.C. §§ 409 (p), 4979A (a): 50 % of the prohibited allocation")]
    else []
  let e4371 := if pos (ci g "premiumsToForeignInsurers") + pos (ci g "reinsurancePremiumsToForeign") > 0 then
      [flatCharge .incomeOther "Excise on insurance premiums paid to foreign insurers (§ 4371)"
        (4 * pos (ci g "premiumsToForeignInsurers") / 100 + pos (ci g "reinsurancePremiumsToForeign") / 100)
        (statute := "26 U.S.C. § 4371 (1): 4 cents on each dollar of casualty insurance premium, (3): 1 cent for reinsurance")]
    else []
  if isTrust g then trustCharges g ++ base else
  if isExemptOrg g then
    [charge .cit "Tax on unrelated business taxable income (§ 511)" (pos (ci g "unrelatedBusinessTaxableIncome")) id
      (fun b => 21 * pos (b - 1000) / 100) (statute := "26 U.S.C. §§ 511 (a) (1), 512 (b) (12) ($1,000 specific deduction), 514")] ++ base else
  if isS g || isPass g || isDisc g then big ++ excise4979 ++ e4371 ++ fuelCharges g ++ base else
  let ix := intl g.year g
  let adj := adjustments g
  -- 26 U.S.C. § 164(a)(3): deduct modeled California franchise tax paid or accrued when Corporate.inCalifornia holds
  let caDed := match (coJ g).getObjVal? TaxKernel.K.«federalDividendStateTax».name with
    | .ok _ => if Corporate.inCalifornia c then ci g "federalDividendStateTax" else 0
    | _ => if Corporate.inCalifornia c then
        let dpdCa := if (isReit g || isRic g) && fedDistOk g then
            pos c.dividendsPaid + pos (ci g "liquidatingDistributions") else 0
        let cCa : Company := { c with profit := caShare g (c.profit - lifoAdj g - optionsAdj g - insuranceAdj g
          - welfareAdj g - amortAdj g - ricAdj g - otherAdj g - dpdCa) }
        (Corporate.caRegime cCa).citTax cCa
      else 0
  let c1 : Company := { c with profit := c.profit - adj + ix.inclusion - ix.deduction - caDed }
  let c2a : Company :=
    if isCaptive g && cb g "diversificationMet" true && pos (ci g "premiumsWritten") ≤ premiumLimit g.year then
      { c1 with profit := ci g "investmentIncome", addBacks := 0, exemptIncome := 0, dividendsReceived := 0 }
    else c1
  let c2 := Corporate.applyCarryforward163j g.year c2a (coJ g)
  let ti := r.taxableProfit c2
  -- Treas. Reg. § 1.7701 (l)-3 (1997): dividends on fast-pay stock are recharacterised as payments on financing
  -- instruments of the benefited shareholders: here left out of the dividends paid deduction
  let dpd := pos c.dividendsPaid + pos (ci g "liquidatingDistributions")
    - (if pre g 1997 then 0 else min (pos c.dividendsPaid) (pos (ci g "fastPayPreferredDividends")))
  let distOk := cb g "distributionTestMet" true && 10 * dpd ≥ 9 * ti
  let reitLike := isReit g || isRic g
  let c3 : Company := if reitLike && distOk then { c2 with exemptIncome := c2.exemptIncome + min dpd ti } else c2
  let excise := if reitLike && distOk then
      let req := ti * (if isReit g then 85 else 98) / 100
      [charge .cit (if isReit g then "Excise on undistributed REIT income (§ 4981)" else "Excise on undistributed RIC income (§ 4982)")
        (pos (req - dpd)) id (fun b => 4 * b / 100) (statute := "26 U.S.C. §§ 4981 (a), 4982 (a): 4 % of the excess of the required distribution over the distributed amount")]
    else []
  let cit := if pre g 2018 then
      charge .cit "Federal corporate income tax (§ 11 (b) before 2018)" (r.beforeLosses c3) (fun _ => r.taxableProfit c3)
        (fun b => tax2017 b) ix.credit (statute := "26 U.S.C. § 11 (b) (1) as in force for 2017 (law key)")
    else r.citCharge c3 statuteFed ix.credit
  let fuel := fuelCharges g
  [cit] ++ excise ++ e4371 ++ fuel ++ base

/-! ## California -/

/-- R&TC § 17942 (a): LLC fee by total income from all sources derived from or attributable to the state. -/
def llcFee (income : Int) : Int :=
  if income < 250000 then 0 else if income < 500000 then 900 else if income < 1000000 then 2500
  else if income < 5000000 then 6000 else 11790

def statuteCa : String :=
  "Cal. R&TC §§ 23151 (f) (2), 23153, 23802 (b) (1), (c), 17935, 17941, 17942, 17948, 19900 (elective tax 9.3 %), 25110, 25120, 25128, 25128.7, 25135, 24416.24"

def caCharges (g : CanonGlobal) : List Charge :=
  let c := g.company
  let ptet := if cb g "ptetElected" && (isS g || isPass g) then
      [charge .cit "California elective tax on pass-through entities (R&TC § 19900)"
        (pos c.profit * min 10000 (pos (ci g "ptetQualifiedShareBp" 10000)) / 10000) id (fun b => 93 * b / 1000)
        (level := .state) (statute := "Cal. R&TC § 19900 (b): 9.3 % of the qualified net income (taxable years 2021-2030)")]
    else []
  if isCaptive g || isExemptOrg g || isTrust g then [] else
  if isS g then
    [charge .cit "California S corporation franchise tax" (caShare g c.profit) id
      (fun b => max 800 (15 * pos b / 1000)) (level := .state) (statute := statuteCa)] ++ ptet
  else if isPass g then
    [flatCharge .cit "California annual tax and LLC fee" (800 + (if kind g == "llc" then llcFee (pos c.turnover) else 0))
      (level := .state) (statute := statuteCa)] ++ ptet
  else if !hasCaNexus g then []
  -- 15 U.S.C. § 381 (a): no net income tax where the only business activity in the state is "the solicitation of
  -- orders ... for sales of tangible personal property ... filled by shipment or delivery from a point outside the
  -- State"; (c): sales or solicitation by independent contractors do not count; (b) (1): not for "any corporation which
  -- is incorporated under the laws of such State". Inputs: `pl86272SolicitationOnly`,
  -- `independentContractorSolicitationCA`, `incorporatedState`, stated California region. R&TC § 23153 (a), (b) (3),
  -- (d) (1): "Every corporation that is doing business in this state" pays "a minimum franchise tax of eight hundred
  -- dollars ($800)" (a franchise tax, not a net income tax). 2025, 2026. Not modelled: § 23153 (f) first-year exemption.
  else if (cb g "pl86272SolicitationOnly" || cb g "independentContractorSolicitationCA")
      && !Corporate.inCalifornia c && cs g "incorporatedState" != "CA" then
    [flatCharge .cit "California corporation franchise tax (minimum tax, R&TC § 23153)" 800 (level := .state)
      (statute := "15 U.S.C. § 381 (a)-(c); Cal. R&TC § 23153 (a), (b) (3), (d) (1)")]
  else
    -- Cal. R&TC § 23151 (a) (corporation doing business within California); R&TC §§ 24870-24872: the deduction is given to a REIT or regulated investment company qualified under the IRC,
    -- i.e. meeting the federal distribution test (§§ 857 (a) (1), 852 (a) (1))
    let dpdCa := if (isReit g || isRic g) && fedDistOk g then
        pos c.dividendsPaid + pos (ci g "liquidatingDistributions") else 0
    let c1 : Company := { c with profit := caShare g (c.profit - lifoAdj g - optionsAdj g - insuranceAdj g
      - welfareAdj g - amortAdj g - ricAdj g - otherAdj g - dpdCa) }
    [(Corporate.caRegime c1).citCharge c1 statuteCa]

/-! ## § 3134 employee retention credit (refundable), Pub. L. 119-21 § 70605 -/

/-- 70 % of up to $10,000 of qualified wages per employee for a quarter of 2021 (§ 3134 (a), (b) (1) (A)) for an
eligible employer (§ 3134 (c) (2): a suspension of operations or gross receipts below 80 % of the 2019 quarter); no
credit for a claim for the third or fourth quarter of 2021 filed after 31 January 2024 (Pub. L. 119-21 § 70605 (d)).
Booked as a negative employer charge when claimed. -/
def ercCharges (g : CanonGlobal) : List Charge :=
  let w := pos (ci g "ercQualifiedWages")
  if w == 0 then [] else
  let filed := cs g "ercClaimFiled"
  let barred := filed != "" && decide ("2024-01-31" < filed)
  let cr := if cb g "ercEligible" && !barred then 7 * min w (10000 * pos (ci g "ercEmployees" 1)) / 10 else 0
  [flatCharge .sscEmployer "Employee retention credit (§ 3134), refunded" (- cr) (bearer := .entity)
    (statute := "26 U.S.C. § 3134 (a), (b), (c) (2); Pub. L. 119-21 § 70605")]

def citF : Family :=
  { name := "1200 Federal corporate income tax", covers := [.cit, .incomeOther],
    run := fun args g x => if special g then fedCharges g ++ ercCharges g else Corporate.citF.run args g x }

/-- California insurance gross premiums tax, levied in lieu of corporate income/franchise tax (2025-2026).
Sources (fetched from CDTFA Tax on Insurers Law):
* Cal. Const. Art. XIII § 28(b)-(d): annual tax on insurers doing business in California; non-title basis is
  "gross premiums, less return premiums, received in such year by such insurer upon its business done in this
  state, other than premiums received for reinsurance and for ocean marine insurance"; title basis is "all income
  upon business done in this state, except: (1) Interest and dividends. (2) Rents from real property. (3) Profits
  from the sale or other disposition of investments. (4) Income from investments"; rate is "2.35 percent".
* Cal. Const. Art. XIII § 28(f) & Cal. R&TC § 12204(a): "The tax imposed on insurers by this chapter is in lieu
  of all other taxes and licenses, state, county, and municipal, upon those insurers and their property, except:
  (1) Taxes upon their real estate... (3) The tax on ocean marine insurance..."
* Cal. R&TC § 12202: general rate 2.35%; reduced rate 0.50% ("1969 and each year thereafter") on gross premiums
  from policies/contracts issued in connection with pension or profit-sharing plans qualified under IRC § 401(a),
  403(b), 404, 408(b), or 501(a).
* Cal. R&TC § 12221: gross premiums less return premiums basis.
* Cal. Const. Art. XIII § 28(g) & Cal. R&TC § 12101: ocean marine insurance tax at 5% of California-apportioned
  U.S. underwriting profit (by CA-to-US ocean marine gross premiums ratio).
Inputs (under `company.caInsurancePremiumsTax` or top-level `caInsurancePremiumsTax`):
  `grossPremiums`, `returnPremiums`, `qualifiedPensionPremiums`, `titleInsurerIncome`,
  `oceanMarineUnderwritingProfit`, `oceanMarineCaPremiums`, `oceanMarineUsPremiums`.
Not modelled: retaliatory tax (Art. XIII § 28(f)(3)), attorney-in-fact non-principal income (§ 12204(a)(5)),
principal-office/CDFI credits. Guarded to tax years 2025-2026; absent input leaves `caF` unchanged. -/
def caInsurancePremiumsObj (g : CanonGlobal) : Option Json :=
  match (coJ g).getObjVal? TaxKernel.K.«caInsurancePremiumsTax».name with
  | .ok (.obj m) => some (.obj m)
  | _ =>
    match g.raw.getObjVal? TaxKernel.K.«caInsurancePremiumsTax».name with
    | .ok (.obj m) => some (.obj m)
    | _ => none

def caInsurancePremiumsCharges (g : CanonGlobal) : Option (List Charge) :=
  if g.year != 2025 && g.year != 2026 then none else
  match caInsurancePremiumsObj g with
  | none => none
  | some o =>
    let gi := Compare.Extra.gi
    let netGen := pos (pos (gi o "grossPremiums") - pos (gi o "returnPremiums"))
    let qualPen := pos (gi o "qualifiedPensionPremiums")
    let titleInc := pos (gi o "titleInsurerIncome")
    let omProfit := pos (gi o "oceanMarineUnderwritingProfit")
    let omCa := pos (gi o "oceanMarineCaPremiums")
    let omUs := pos (gi o "oceanMarineUsPremiums")
    let omBase := if omProfit > 0 then (if omUs > 0 then omProfit * omCa / omUs else omProfit) else 0
    let cGen := if netGen > 0 || (qualPen == 0 && titleInc == 0 && omBase == 0) then
        [charge .excise "California insurance gross premiums tax (2.35%)" netGen id
          (fun b => b * 235 / 10000) (level := .state)
          (statute := s!"Cal. Const. Art. XIII § 28(b)-(d), (f); Cal. R&TC §§ 12202, 12204, 12221; {g.year}")]
      else []
    let cPen := if qualPen > 0 then
        [charge .excise "California insurance gross premiums tax — qualified pension/profit-sharing plans (0.50%)" qualPen id
          (fun b => b * 50 / 10000) (level := .state)
          (statute := s!"Cal. Const. Art. XIII § 28; Cal. R&TC § 12202 (0.50% qualified pension/profit-sharing plans); {g.year}")]
      else []
    let cTitle := if titleInc > 0 then
        [charge .excise "California insurance title insurer tax (2.35%)" titleInc id
          (fun b => b * 235 / 10000) (level := .state)
          (statute := s!"Cal. Const. Art. XIII § 28(c)-(d), (f); Cal. R&TC §§ 12202, 12204; {g.year}")]
      else []
    let cOm := if omBase > 0 then
        [charge .excise "California ocean marine insurance tax (5%)" omBase id
          (fun b => b * 5 / 100) (level := .state)
          (statute := s!"Cal. Const. Art. XIII § 28(g); Cal. R&TC § 12101; {g.year}")]
      else []
    some (cGen ++ cPen ++ cTitle ++ cOm)

def caF : Family :=
  { name := "1200 California corporation franchise tax", id := some UsGlobal.FamilyIds.caFranchise, covers := [.cit, .incomeOther],
    run := fun args g x =>
      match caInsurancePremiumsCharges g with
      | some cs => cs
      | none => if special g then caCharges g else Corporate.caF.run args g x }

/-- A state income tax the household states it owes (`stateIncomeTaxPaid`, before credits; the model computes no state
PIT other than through this input), less the state credits for elective pass-through entity taxes paid on the
owners' shares (`ptetCredit`, e.g. Cal. R&TC § 17052.10): booked as a state charge; the federal return deducts it
under the § 164 (b) (6) limit. -/
def stateF : Family :=
  { name := "1100 state income tax (as given)", covers := [],
    run := fun _ g _ =>
      if g.entity == .company then [] else
      let paid := Compare.Extra.gi g.household.raw "stateIncomeTaxPaid"
      if paid == 0 then [] else
      let cr := ((match g.household.raw.getObjVal? TaxKernel.K.«adults».name with
        | .ok (.arr a) => a.toList
        | _ => []).map fun j => Compare.Extra.gi j "ptetCredit").foldl (· + ·) 0
      [charge .pit "State income tax (as given, less elective-tax credits)" paid id (fun b => pos (b - cr))
        (level := .state) (statute := "state income tax as stated on the line; credit for the elective tax of a pass-through entity (Cal. R&TC § 17052.10)")] }

/-- 26 U.S.C. § 59A (BEAT) and § 55 (CAMT), model level: both are minimum taxes measured against the regular tax, read
here from the federal income tax charge already booked for the line (`prev`, "Federal corporate income tax"; credits
are not modelled, so the regular tax liability is that charge).
* § 59A (e) (1): an applicable taxpayer has average annual gross receipts of at least $500,000,000 for the 3 taxable
  years ending with the preceding year (`beatGrossReceiptsAverage`) and a base erosion percentage of at least 3 %
  (2 % for a bank or registered securities dealer, flag `bank`) (`baseErosionPercentageBp`). § 59A (b) (1): the base
  erosion minimum tax amount is the excess of 10 % (taxable years beginning in 2025) / 10.5 % (after 31 December 2025,
  Pub. L. 119-21 § 70323) of modified taxable income over the regular tax liability; banks one point more (§ 59A (b)
  (3)). § 59A (c) (1): modified taxable income = taxable income (the line's profit) plus the base erosion tax benefits
  (`baseErosionTaxBenefits`).
* § 59 (k) (1): an applicable corporation has average annual adjusted financial statement income above $1,000,000,000
  for a 3-taxable-year period ending with a prior taxable year (`afsiAverage`). § 55 (a), (b) (2): the tax is the
  excess of 15 % of the year's adjusted financial statement income (`afsi`, § 56A) less the CAMT foreign tax credit
  (`camtForeignTaxCredit`) over the regular tax plus the BEAT. Not modelled: the § 53 (e) credit carryforward, the
  financial statement net operating loss (§ 56A (d)) and the $100,000,000 test for foreign-parented groups. -/
def minTaxF : Family :=
  { name := "1200 BEAT (§ 59A) and corporate alternative minimum tax (§ 55)", covers := [.cit],
    run := fun _ g prev =>
      if g.entity != .company || !(g.year == 2025 || g.year == 2026) || isS g || isReit g || isRic g then [] else
      let regular := isum ((prev.filter fun c => c.oecd == .cit && c.isId AmerCommon.corpCitId && c.level == .central).map (·.due))
      let bank := hasFlag g "bank"
      let beatApplies := ci g "beatGrossReceiptsAverage" ≥ 500000000 && ci g "baseErosionPercentageBp" ≥ (if bank then 200 else 300)
      let beatBp : Int := (if g.year == 2025 then 1000 else 1050) + (if bank then 100 else 0)
      let mti := pos (g.company.profit + pos (ci g "baseErosionTaxBenefits"))
      let beat := if beatApplies then pos (beatBp * mti / 10000 - regular) else 0
      let camtApplies := ci g "afsiAverage" > 1000000000
      let tmt := pos (15 * pos (ci g "afsi") / 100 - pos (ci g "camtForeignTaxCredit"))
      let camt := if camtApplies then pos (tmt - (regular + beat)) else 0
      -- 26 U.S.C. § 541: "a personal holding company tax equal to 20 percent of the undistributed personal holding
      -- company income". § 542 (a): at least 60 percent of adjusted ordinary gross income is personal holding company
      -- income (`personalHoldingIncome` against `adjustedOrdinaryGrossIncome`, else turnover, else the profit) and more
      -- than 50 percent in value of the stock is owned by not more than 5 individuals in the last half of the year
      -- (`closelyHeld`). § 545 (a), (b) (1): taxable income less the federal income tax accrued and the dividends paid
      -- deduction (`dividendsPaid`); the other § 545 (b) adjustments and the § 542 (c) exceptions other than banks are
      -- not tested.
      let phcIncome := pos (ci g "personalHoldingIncome")
      let aogi := if ci g "adjustedOrdinaryGrossIncome" > 0 then ci g "adjustedOrdinaryGrossIncome" else if g.company.turnover > 0 then g.company.turnover else pos g.company.profit
      let phcApplies := cb g "closelyHeld" && !bank && phcIncome > 0 && 100 * phcIncome ≥ 60 * aogi
      let upi := pos (pos g.company.profit - regular - pos (ci g "dividendsPaid"))
      (if phcApplies then [flatCharge .cit "Personal holding company tax (§ 541)" (20 * upi / 100) (base := upi)
          (statute := "26 U.S.C. § 541 (20 percent of the undistributed personal holding company income), § 542 (a) (1)-(2), § 543 (a), § 545 (a), (b) (1), § 561")] else []) ++
      (if beatApplies then [flatCharge .cit "Base erosion and anti-abuse tax (§ 59A)" beat (base := mti)
          (statute := s!"26 U.S.C. § 59A (a), (b) (1) ({beatBp / 100}.{beatBp % 100} % of modified taxable income less the regular tax liability; Pub. L. 119-21 § 70323), (c) (1), (e) (1) (average gross receipts of $500,000,000 and a base erosion percentage of {if bank then 2 else 3} %)")] else [])
      ++ (if camtApplies then [flatCharge .cit "Corporate alternative minimum tax (§ 55)" camt (base := pos (ci g "afsi"))
          (statute := "26 U.S.C. § 55 (a), (b) (2) (A) (15 % of adjusted financial statement income less the CAMT foreign tax credit, over the regular tax plus the BEAT), § 56A, § 59 (k) (1) (average annual AFSI above $1,000,000,000)")] else []) }

def families : List Family := [citF, minTaxF, caF, stateF]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if !special g then []
  else if isReit g || Compare.Extra.lawYear g.raw != 0 then
    ["entity kinds and company inputs: REIT/RIC qualification tests taken as met unless distributionTestMet is false; § 250 (a) (2) taxable income limit and § 904 expense allocation not applied; § 280F limits of 2025 used for 2026; California follows the federal base for LIFO, options, insurance, § 419 and § 197 but not for depreciation, GILTI or FDII; IC-DISC: California tax as a corporation; captive and tax-exempt organisation: no California tax computed; REIT/RIC: California dividends paid deduction as federal (R&TC §§ 24870-24872); § 59A not modelled"]
  else
    when (isRic g && !Compare.Extra.hasAny (coJ g) ["distributionTestMet", "redemptionDistributions"])
      "RIC: Subchapter M asset/income qualification tests taken as met unless distributionTestMet is false"
    ++ when (pos (ci g "cfcSubpartFTaxes") + pos (ci g "cfcTestedForeignTaxes") > 0)
      "§ 904 foreign tax credit limitation: expense allocation not applied"
    ++ when (pos (ci g "vehicleCost") > 0 && g.year ≥ 2026)
      "§ 280F passenger automobile limits: 2025 Rev. Proc. 2025-16 dollar limits used for 2026"
    ++ when (isCaptive g || isExemptOrg g)
      "captive insurer / tax-exempt organisation: California tax not computed"
    ++ when (isDisc g)
      "IC-DISC: California franchise tax computed as an ordinary corporation"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard llcFee 600000 == 2500
#guard (intl 2025 { id := "x", household := { id := "x" }, raw := Json.mkObj [("company", Json.mkObj [("cfcTestedIncome", Json.num 1000000), ("cfcQbai", Json.num 2000000)])] }).inclusion == 800000
#guard (intl 2026 { id := "x", household := { id := "x" }, raw := Json.mkObj [("company", Json.mkObj [("cfcTestedIncome", Json.num 1000000), ("cfcQbai", Json.num 2000000)])] }).deduction == 400000

end UsGlobal.CorpX
