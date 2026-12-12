import Lean.Data.Json
import TaxKernel.Keys

/-!
# Optional household and adult inputs of the United States return (read by both years' adapters)

Every field defaults to the value that leaves the return unchanged: a line without these keys gives the same
return as before. The provisions here are the ones the adapter applies before it fills the Form 1040 `Household`
(statutory limits on amounts the Form 1040 model takes as given). Year parameters: 2025 (Rev. Proc. 2024-40,
Notice 2024-80, Rev. Proc. 2024-25) and 2026 (Rev. Proc. 2025-32, Notice 2025-67, Rev. Proc. 2025-19).
-/

namespace Compare.Extra
open Lean

def numInt (n : JsonNumber) : Int :=
  let d : Int := (10 : Int) ^ n.exponent
  (2 * n.mantissa + d) / (2 * d)

def gi (j : Json) (k : String) (dflt : Int := 0) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => numInt n
  | _ => dflt

def gb (j : Json) (k : String) (dflt : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => dflt

def gs (j : Json) (k : String) (dflt : String := "") : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | _ => dflt

def pos (x : Int) : Int := max 0 x

/-- `"law": "pre-YYYY"` on the line: the rules changed in year YYYY or later are applied as before the change
(each rule that reads it names its change year `c`: it switches when YYYY ≤ c). -/
def lawYear (j : Json) : Nat :=
  let s := gs j "law"
  if s.startsWith "pre-" then ((s.drop 4).toString.toNat?).getD 0 else
  -- concept `lawAsOf` (CXX): the law of that date; rules changed in a later year apply as before the change
  let d := gs j "lawAsOf"
  if d.length < 10 then 0 else (((d.take 4).toString.toNat?).map (· + 1)).getD 0

def preLaw (law c : Nat) : Bool := law != 0 && law ≤ c

/-- Inputs read on an adult (`adults[]`). -/
structure AdultX where
  tips : Int := 0
  overtimePremium : Int := 0
  socialSecurity : Int := 0
  iraDistributions : Int := 0
  deferrals401k : Int := 0
  deferrals457b : Int := 0
  employerPlanContributions : Int := 0
  employerPlanExcessCorrectedInTrust : Bool := false
  employerPlanVestedNonexempt : Bool := false
  afterTaxPlanContributions : Int := 0
  activePlanParticipant : Bool := false
  hsaContributions : Int := 0
  hsaSalaryReduction : Int := 0
  hsaFamilyCoverage : Bool := false
  hsaNonMedicalDistributions : Int := 0
  rothIraContribution : Int := 0
  nondeductibleIraContribution : Int := 0
  rothConversion : Int := 0
  iraBasis : Int := 0
  iraYearEndBalance : Int := 0
  rothQualifiedDistributions : Int := 0
  minister : Bool := false
  ministerStatusKnown : Bool := false
  -- IRC 3121(b)(8)(A): only service "in the exercise of his ministry" is excluded.
  -- This amount is the covered nonministerial portion of the existing total `wages`.
  nonministerWages : Int := 0
  -- IRC 1402(a)(8): housing "provided after the individual retires" is outside SECA.
  ministerHousingAfterRetirement : Bool := false
  ministerHousingAllowance : Int := 0
  -- IRC 107(1), 1402(a)(8): furnished parsonage value enters ministerial SECA, not gross income.
  ministerParsonageValue : Int := 0
  housingFairRentalValue : Int := -1
  housingCostsPaid : Int := -1
  partnershipShare : Int := 0
  limitedPartner : Bool := false
  guaranteedPayments : Int := 0
  sCorpShare : Int := 0
  materialParticipation : Bool := true
  lumpSumEmployerStockValue : Int := 0
  lumpSumEmployerStockBasis : Int := 0
  employerStockSoldSameYear : Bool := false
  realEstateProfessional : Bool := false
  restrictedStockVestedValue : Int := 0
  restrictedStockPaid : Int := 0
  section83bElectedEarlier : Bool := false
  section83bGrantValue : Int := 0
  deferredCompNonqualifiedEntity : Int := 0
  puertoRicoSourceIncome : Int := 0
  bonaFidePuertoRicoResident : Bool := false
  /-- § 933 (1): the Puerto Rico-source income is pay for services as an employee of the United States -/
  usGovernmentEmployee : Bool := false
  inheritedIraBalance : Int := 0
  inheritedIraDistribution : Int := 0
  eligibleDesignatedBeneficiary : Bool := false
  beneficiaryLifeExpectancy : Int := 0
  yearsSinceDeath : Int := 0
  ownerDiedAfterRequiredBeginningDate : Bool := false
  optionSpreadRelatedTransfer : Int := 0
  treatyExemptPension : Int := 0
  ssiCategorical : Bool := false
  medicareEnrolled : Bool := false
  ptetCredit : Int := 0
  deriving Repr, Inhabited

-- IRS Rev.Proc.2021-30 section6.06(2): "account balance ... is reduced by the Excess Allocation".
-- This flag certifies a completed eligible pure-employer correction inside the qualified trust,
-- with no participant distribution; employee-source allocations require different treatment.
def employerPlanCorrectionInTrust (x : AdultX) : Bool :=
  x.employerPlanExcessCorrectedInTrust && x.deferrals401k ≤ 0 && x.deferrals457b ≤ 0
    && x.afterTaxPlanContributions ≤ 0

def parseAdultX (j : Json) : AdultX :=
  { tips := gi j "tips", overtimePremium := gi j "overtimePremium", socialSecurity := gi j "socialSecurity",
    iraDistributions := gi j "iraDistributions", deferrals401k := gi j "deferrals401k",
    deferrals457b := gi j "deferrals457b", employerPlanContributions := gi j "employerPlanContributions" (gi j "employerPensionContribution"),  -- §402(b)(1),415(c)(1)(B): canonical alias
    employerPlanExcessCorrectedInTrust := gb j "employerPlanExcessCorrectedInTrust",
    employerPlanVestedNonexempt := gb j "employerPlanVestedNonexempt",
    afterTaxPlanContributions := gi j "afterTaxPlanContributions",
    activePlanParticipant := gb j "activePlanParticipant",
    hsaContributions := gi j "hsaContributions", hsaSalaryReduction := gi j "hsaSalaryReduction",
    hsaFamilyCoverage := gb j "hsaFamilyCoverage", hsaNonMedicalDistributions := gi j "hsaNonMedicalDistributions",
    rothIraContribution := gi j "rothIraContribution", nondeductibleIraContribution := gi j "nondeductibleIraContribution",
    rothConversion := gi j "rothConversion", iraBasis := gi j "iraBasis", iraYearEndBalance := gi j "iraYearEndBalance",
    rothQualifiedDistributions := gi j "rothQualifiedDistributions",
    -- 26 U.S.C. §§ 107(2), 1402(a)(8),(c)(4), 3121(a),(b)(8)(A): clergy status requires explicit `minister` flag
    minister := gb j "minister",
    -- IRC 107(2), 1402(a)(8): eligibility requires a declared clergy status.
    ministerStatusKnown := (match j.getObjVal? TaxKernel.K.«minister».name with | .ok (.bool _) => true | _ => false),
    nonministerWages := gi j "nonministerWages",
    ministerHousingAfterRetirement := gb j "ministerHousingAfterRetirement",
    ministerHousingAllowance := gi j "ministerHousingAllowance",
    ministerParsonageValue := gi j "ministerParsonageValue",
    housingFairRentalValue := gi j "housingFairRentalValue" (-1), housingCostsPaid := gi j "housingCostsPaid" (-1),
    partnershipShare := gi j "partnershipShare", limitedPartner := gb j "limitedPartner",
    guaranteedPayments := gi j "guaranteedPayments", sCorpShare := gi j "sCorpShare",
    materialParticipation := gb j "materialParticipation" true,
    lumpSumEmployerStockValue := gi j "lumpSumEmployerStockValue",
    lumpSumEmployerStockBasis := gi j "lumpSumEmployerStockBasis",
    employerStockSoldSameYear := gb j "employerStockSoldSameYear",
    realEstateProfessional := gb j "realEstateProfessional",
    restrictedStockVestedValue := gi j "restrictedStockVestedValue", restrictedStockPaid := gi j "restrictedStockPaid",
    section83bElectedEarlier := gb j "section83bElectedEarlier", section83bGrantValue := gi j "section83bGrantValue",
    deferredCompNonqualifiedEntity := gi j "deferredCompNonqualifiedEntity",
    puertoRicoSourceIncome := gi j "puertoRicoSourceIncome", bonaFidePuertoRicoResident := gb j "bonaFidePuertoRicoResident",
    usGovernmentEmployee := gb j "usGovernmentEmployee",
    inheritedIraBalance := gi j "inheritedIraBalance", inheritedIraDistribution := gi j "inheritedIraDistribution",
    eligibleDesignatedBeneficiary := gb j "eligibleDesignatedBeneficiary",
    beneficiaryLifeExpectancy := gi j "beneficiaryLifeExpectancy", yearsSinceDeath := gi j "yearsSinceDeath",
    ownerDiedAfterRequiredBeginningDate := gb j "ownerDiedAfterRequiredBeginningDate",
    optionSpreadRelatedTransfer := gi j "optionSpreadRelatedTransfer",
    treatyExemptPension := gi j "treatyExemptPension", ssiCategorical := gb j "ssiCategorical",
    medicareEnrolled := gb j "medicareEnrolled", ptetCredit := gi j "ptetCredit" }

/-- Inputs read on the household (amounts are household totals; two unmarried adults split them equally). -/
structure HouseX where
  taxExemptInterest : Int := 0
  bondPrivateBusinessUseBp : Int := 0
  bondPrivateSecurityBp : Int := 0
  bondQualifiedPrivateActivity : Bool := false
  shortTermGains : Int := 0
  unrecaptured1250Gain : Int := 0
  stateLocalTaxesPaid : Int := 0
  mortgageInterest : Int := 0
  mortgageDebt : Int := 0
  mortgageDebtPre2018 : Int := 0
  secondResidenceInterest : Int := 0
  secondResidenceDebt : Int := 0
  secondResidenceFacilities : Bool := true
  medicalExpenses : Int := 0
  childCareExpenses : Int := 0
  studentLoanInterest : Int := 0
  educatorExpenses : Int := 0
  carLoanInterest : Int := 0
  unemployment : Int := 0
  marketplacePremium : Int := 0
  benchmarkPremium : Int := 0
  residenceRentalIncome : Int := 0
  -- 26 U.S.C. §§ 61(a)(5), 280A(g): -1 when rental days not stated (taxable unless 0 <= days < 15)
  residenceRentalDays : Int := -1
  rentalNet : Int := 0
  rentalActiveParticipation : Bool := true
  rentalMaterialParticipation : Bool := false
  -- IRC199A(c)(1),(d)(1): explicit qualified-business status, separate from section469 passive status.
  rentalQbiEligible : Option Bool := none
  rentalAverageStayDays : Int := -1
  insuranceContractIncome : Int := 0
  -- IRC 72(e)(5)(A)(ii), (E)(ii): net amount received above investment on complete surrender
  -- of the owner's non-MEC life policy; excludes returned premiums and death benefits (2025/2026).
  insuranceSurrenderGain : Int := 0
  annuityIncome : Int := 0
  -- 26 U.S.C. §§ 61(a)(4),(9),(10), 72(a),(e)(2)(B)(i),(5)(A)(ii), 7702(g)(1): realized contract income taxable unless § 7702 life policy flag set
  contractMeets7702 : Bool := false
  investorControl : Bool := false
  activityGrossIncome : Int := 0
  activityExpenses : Int := 0
  activityProfitYears : Int := 0
  activityHorses : Bool := false
  activityProfitMotive : Bool := false
  -- 26 U.S.C. §§ 1402(a), 183(c)-(d): distinguish missing purpose from an explicit factual classification.
  activityProfitMotiveKnown : Bool := false
  oilGasGross : Int := 0
  oilGasCosts : Int := 0
  oilGasIdc : Int := 0
  oilGasCostDepletion : Int := 0
  oilGasWorkingInterest : Bool := false
  investmentInterestPaid : Int := 0
  conservationEasementValue : Int := 0
  easementViaPartnership : Bool := false
  easementPartnershipBasis : Int := 0
  athleticSeatingPayment : Int := 0
  charitableWithStateCredit : Int := 0
  stateCreditBp : Int := 0
  ownQualifiedTuition : Int := 0
  -- 26 U.S.C. §§ 61(a)(10), 402(a), 408(d)(1): household-level retirement distributions included in federal gross income
  retirementIncome : Int := 0
  stateIncomeTaxPaid : Int := 0
  ssiCountableResources : Int := 0
  medicaidCoverage : Bool := false
  medicaidValue : Int := 0
  medicareMagiTwoYearsBack : Int := 0
  crtContributedValue : Int := 0
  crtAnnuity : Int := 0
  crtTermYears : Int := 0
  crtRateBp : Int := 0
  law : Nat := 0
  tuition : List Int := []
  /-- whether the line gives any of these keys (for the notes only) -/
  used : Bool := false
  deriving Repr, Inhabited

def adultKeys : List String :=
  ["tips", "overtimePremium", "socialSecurity", "iraDistributions", "deferrals401k", "deferrals457b",
   "employerPlanContributions", "employerPlanExcessCorrectedInTrust", "afterTaxPlanContributions", "activePlanParticipant", "hsaContributions",
   "hsaSalaryReduction", "hsaFamilyCoverage", "hsaNonMedicalDistributions", "rothIraContribution",
   "nondeductibleIraContribution", "rothConversion", "iraBasis", "iraYearEndBalance", "rothQualifiedDistributions",
   "minister", "nonministerWages", "ministerHousingAfterRetirement", "ministerHousingAllowance", "ministerParsonageValue", "housingFairRentalValue", "housingCostsPaid", "partnershipShare",
   "limitedPartner", "guaranteedPayments", "sCorpShare", "materialParticipation", "lumpSumEmployerStockValue",
   "lumpSumEmployerStockBasis", "employerStockSoldSameYear", "realEstateProfessional", "restrictedStockVestedValue",
   "restrictedStockPaid", "section83bElectedEarlier", "section83bGrantValue", "deferredCompNonqualifiedEntity",
   "puertoRicoSourceIncome", "bonaFidePuertoRicoResident", "usGovernmentEmployee", "inheritedIraBalance", "inheritedIraDistribution",
   "eligibleDesignatedBeneficiary", "beneficiaryLifeExpectancy", "yearsSinceDeath",
   "ownerDiedAfterRequiredBeginningDate", "optionSpreadRelatedTransfer", "treatyExemptPension", "ssiCategorical",
   "medicareEnrolled", "ptetCredit"]

def houseKeys : List String :=
  ["taxExemptInterest", "bondPrivateBusinessUseBp", "bondPrivateSecurityBp", "bondQualifiedPrivateActivity",
   "shortTermGains", "unrecaptured1250Gain", "stateLocalTaxesPaid", "mortgageInterest", "mortgageDebt",
   "mortgageDebtPre2018", "secondResidenceInterest", "secondResidenceDebt", "secondResidenceFacilities",
   "medicalExpenses", "childCareExpenses", "studentLoanInterest", "educatorExpenses", "carLoanInterest",
   "unemployment", "marketplacePremium", "benchmarkPremium", "residenceRentalIncome", "residenceRentalDays",
   "rentalNet", "rentalActiveParticipation", "rentalMaterialParticipation", "rentalQbiEligible", "rentalAverageStayDays",
   "insuranceContractIncome", "insuranceSurrenderGain", "annuityIncome", "nonqualifiedAnnuityIncome", "contractEarnings", "contractMeets7702", "investorControl", "activityGrossIncome", "activityExpenses",
   "activityProfitYears", "activityHorses", "activityProfitMotive", "oilGasGross", "oilGasCosts", "oilGasIdc",
   "oilGasCostDepletion", "oilGasWorkingInterest", "investmentInterestPaid", "conservationEasementValue",
   "easementViaPartnership", "easementPartnershipBasis", "athleticSeatingPayment", "charitableWithStateCredit",
   "stateCreditBp", "ownQualifiedTuition", "law", "ssiCountableResources", "medicaidCoverage", "medicaidValue",
   "medicareMagiTwoYearsBack", "crtContributedValue", "crtAnnuity", "crtTermYears", "crtRateBp", "stateIncomeTaxPaid",
   "retirementIncome"]

def hasAny (j : Json) (ks : List String) : Bool := ks.any fun k => (j.getObjVal? k).toOption.isSome

def parseHouseX (j : Json) : HouseX :=
  let kids : List Json := match j.getObjVal? TaxKernel.K.«children».name with
    | .ok (.arr a) => a.toList
    | _ => []
  let adults : List Json := match j.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr a) => a.toList
    | _ => []
  { taxExemptInterest := gi j "taxExemptInterest", bondPrivateBusinessUseBp := gi j "bondPrivateBusinessUseBp",
    bondPrivateSecurityBp := gi j "bondPrivateSecurityBp",
    bondQualifiedPrivateActivity := gb j "bondQualifiedPrivateActivity",
    shortTermGains := gi j "shortTermGains", unrecaptured1250Gain := gi j "unrecaptured1250Gain",
    stateLocalTaxesPaid := gi j "stateLocalTaxesPaid", mortgageInterest := gi j "mortgageInterest",
    mortgageDebt := gi j "mortgageDebt", mortgageDebtPre2018 := gi j "mortgageDebtPre2018",
    secondResidenceInterest := gi j "secondResidenceInterest", secondResidenceDebt := gi j "secondResidenceDebt",
    secondResidenceFacilities := gb j "secondResidenceFacilities" true,
    medicalExpenses := gi j "medicalExpenses", childCareExpenses := gi j "childCareExpenses",
    studentLoanInterest := gi j "studentLoanInterest", educatorExpenses := gi j "educatorExpenses",
    carLoanInterest := gi j "carLoanInterest", unemployment := gi j "unemployment",
    marketplacePremium := gi j "marketplacePremium", benchmarkPremium := gi j "benchmarkPremium",
    residenceRentalIncome := gi j "residenceRentalIncome", residenceRentalDays := gi j "residenceRentalDays" (-1),
    rentalNet := gi j "rentalNet", rentalActiveParticipation := gb j "rentalActiveParticipation" true,
    rentalMaterialParticipation := gb j "rentalMaterialParticipation",
    rentalQbiEligible := (match j.getObjVal? TaxKernel.K.«rentalQbiEligible».name with
      | .ok (.bool b) => some b
      | _ => none),
    rentalAverageStayDays := gi j "rentalAverageStayDays" (-1),
    insuranceContractIncome := gi j "insuranceContractIncome",
    -- IRC 72(e)(5)(A)(ii), (E)(ii): already net of investment in the contract.
    insuranceSurrenderGain := gi j "insuranceSurrenderGain",
    annuityIncome := gi j "annuityIncome" (gi j "nonqualifiedAnnuityIncome" (gi j "contractEarnings")),
    -- 26 U.S.C. §§ 72(a),(e), 7702(g)(1): exempt inside build-up only when contractMeets7702 is explicitly true
    contractMeets7702 := gb j "contractMeets7702",
    investorControl := gb j "investorControl",
    activityGrossIncome := gi j "activityGrossIncome", activityExpenses := gi j "activityExpenses",
    activityProfitYears := gi j "activityProfitYears", activityHorses := gb j "activityHorses",
    activityProfitMotive := gb j "activityProfitMotive",
    activityProfitMotiveKnown := (match j.getObjVal? TaxKernel.K.«activityProfitMotive».name with
      | .ok (.bool _) => true
      | _ => false),
    oilGasGross := gi j "oilGasGross", oilGasCosts := gi j "oilGasCosts", oilGasIdc := gi j "oilGasIdc",
    oilGasCostDepletion := gi j "oilGasCostDepletion", oilGasWorkingInterest := gb j "oilGasWorkingInterest",
    investmentInterestPaid := gi j "investmentInterestPaid",
    conservationEasementValue := gi j "conservationEasementValue", easementViaPartnership := gb j "easementViaPartnership",
    easementPartnershipBasis := gi j "easementPartnershipBasis", athleticSeatingPayment := gi j "athleticSeatingPayment",
    charitableWithStateCredit := gi j "charitableWithStateCredit", stateCreditBp := gi j "stateCreditBp",
    ownQualifiedTuition := gi j "ownQualifiedTuition", retirementIncome := gi j "retirementIncome", law := lawYear j,
    ssiCountableResources := gi j "ssiCountableResources", stateIncomeTaxPaid := gi j "stateIncomeTaxPaid", medicaidCoverage := gb j "medicaidCoverage",
    medicaidValue := gi j "medicaidValue", medicareMagiTwoYearsBack := gi j "medicareMagiTwoYearsBack",
    crtContributedValue := gi j "crtContributedValue", crtAnnuity := gi j "crtAnnuity",
    crtTermYears := gi j "crtTermYears", crtRateBp := gi j "crtRateBp",
    tuition := (kids.map fun c => gi c "qualifiedTuition").filter (· > 0),
    used := hasAny j houseKeys || adults.any (hasAny · adultKeys) || kids.any (hasAny · ["qualifiedTuition"]) }

/-- Household amounts of one return when two unmarried adults split them (`f` = first or second half). -/
def HouseX.split (h : HouseX) (f : Int → Int) : HouseX :=
  { h with
    taxExemptInterest := f h.taxExemptInterest, shortTermGains := f h.shortTermGains,
    unrecaptured1250Gain := f h.unrecaptured1250Gain, stateLocalTaxesPaid := f h.stateLocalTaxesPaid,
    mortgageInterest := f h.mortgageInterest, mortgageDebt := f h.mortgageDebt,
    mortgageDebtPre2018 := f h.mortgageDebtPre2018, secondResidenceInterest := f h.secondResidenceInterest,
    secondResidenceDebt := f h.secondResidenceDebt, medicalExpenses := f h.medicalExpenses,
    childCareExpenses := f h.childCareExpenses, studentLoanInterest := f h.studentLoanInterest,
    educatorExpenses := f h.educatorExpenses, carLoanInterest := f h.carLoanInterest,
    unemployment := f h.unemployment, marketplacePremium := f h.marketplacePremium,
    benchmarkPremium := f h.benchmarkPremium, residenceRentalIncome := f h.residenceRentalIncome,
    rentalNet := f h.rentalNet, insuranceContractIncome := f h.insuranceContractIncome,
    insuranceSurrenderGain := f h.insuranceSurrenderGain, annuityIncome := f h.annuityIncome,
    activityGrossIncome := f h.activityGrossIncome, activityExpenses := f h.activityExpenses,
    oilGasGross := f h.oilGasGross, oilGasCosts := f h.oilGasCosts, oilGasIdc := f h.oilGasIdc,
    oilGasCostDepletion := f h.oilGasCostDepletion, investmentInterestPaid := f h.investmentInterestPaid,
    conservationEasementValue := f h.conservationEasementValue, easementPartnershipBasis := f h.easementPartnershipBasis,
    athleticSeatingPayment := f h.athleticSeatingPayment, charitableWithStateCredit := f h.charitableWithStateCredit,
    crtContributedValue := f h.crtContributedValue, crtAnnuity := f h.crtAnnuity,
    stateIncomeTaxPaid := f h.stateIncomeTaxPaid, retirementIncome := f h.retirementIncome }

/-! ## Year parameters -/

structure YP where
  /-- § 402(g)(1) and § 457(e)(15) -/
  deferral : Int
  /-- § 414(v)(2)(B)(i), age 50 or over -/
  catchUp : Int
  /-- § 414(v)(2)(E)(i), ages 60 to 63 -/
  catchUp6063 : Int
  /-- § 415(c)(1)(A) -/
  annualAdditions : Int
  /-- § 219(b)(5)(A), (B) -/
  iraLimit : Int
  iraCatchUp : Int
  /-- § 408A(c)(3)(B)(ii) applicable dollar amounts and phase-out width (§ 408A(c)(3)(A)(ii)) -/
  rothSingle : Int
  rothJoint : Int
  /-- § 223(b)(2)(A), (B); (b)(3) $1,000 at 55 -/
  hsaSelf : Int
  hsaFamily : Int
  deriving Repr

def yp (year : Nat) : YP :=
  if year == 2026 then
    { deferral := 24500, catchUp := 8000, catchUp6063 := 11250, annualAdditions := 72000, iraLimit := 7500,
      iraCatchUp := 1100, rothSingle := 153000, rothJoint := 242000, hsaSelf := 4400, hsaFamily := 8750 }
  else
    { deferral := 23500, catchUp := 7500, catchUp6063 := 11250, annualAdditions := 70000, iraLimit := 7000,
      iraCatchUp := 1000, rothSingle := 150000, rothJoint := 236000, hsaSelf := 4300, hsaFamily := 8550 }

/-! ## Elective deferrals: § 402(g), § 457(b)(2) and (e)(15), § 414(v), § 415(c) -/

/-- § 402(g)(1) with the § 414(v) catch-up: the age-60-to-63 amount replaces the age-50 one (§ 414(v)(2)(E)). -/
def deferralLimit (p : YP) (age : Nat) : Int :=
  p.deferral + (if 60 ≤ age ∧ age ≤ 63 then p.catchUp6063 else if 50 ≤ age then p.catchUp else 0)

/-- Deferrals excluded from gross income: § 402(g)(1) for 401(k)/403(b) deferrals; the § 457(b) plan's own limit
(§ 457(b)(2), (e)(15)), which § 457(c) no longer coordinates with § 402(g). -/
def excludedDeferrals (p : YP) (age : Nat) (x : AdultX) : Int :=
  min (pos x.deferrals401k) (deferralLimit p age) + min (pos x.deferrals457b) (deferralLimit p age)

/-- 26 U.S.C. §§ 402(a) ("amount actually distributed to any distributee"), 415(c)(1)-(2) ($70,000 in 2025,
$72,000 in 2026): excess employer contributions remain in an unallocated plan account without employee distribution
(and after-tax employee contributions are already in after-tax wages); only pre-tax elective deferrals returned as a
corrective distribution are includible in gross income. -/
def excessAnnualAdditions (p : YP) (x : AdultX) : Int :=
  let d401 := min (pos x.deferrals401k) p.deferral
  min d401 (pos (d401 + pos x.employerPlanContributions - p.annualAdditions))

/-! ## Health savings accounts: § 223 -/

def hsaLimit (p : YP) (age : Nat) (x : AdultX) : Int :=
  (if x.hsaFamilyCoverage then p.hsaFamily else p.hsaSelf) + (if 55 ≤ age then 1000 else 0)

/-- Salary-reduction contributions through a cafeteria plan, excluded from wages (§ 106(d), § 125) up to the limit. -/
def hsaExcludedSalary (p : YP) (age : Nat) (x : AdultX) : Int := min (pos x.hsaSalaryReduction) (hsaLimit p age x)

/-- § 223(a), (b): the deduction for the individual's own contributions, within what the salary reduction left. -/
def hsaDeductible (p : YP) (age : Nat) (x : AdultX) : Int :=
  min (pos x.hsaContributions) (pos (hsaLimit p age x - hsaExcludedSalary p age x))

/-- § 4973(g): contributions above the limit (excise 6 %). -/
def hsaExcess (p : YP) (age : Nat) (x : AdultX) : Int :=
  pos (pos x.hsaSalaryReduction + pos x.hsaContributions - hsaLimit p age x)

/-- § 223(f)(2), (4): distributions not used for qualified medical expenses are income, plus 20 % unless the account
beneficiary is 65 or over (disability and death not inputs). -/
def hsaAdditionalTax (age : Nat) (x : AdultX) : Int :=
  if 65 ≤ age then 0 else (20 * pos x.hsaNonMedicalDistributions + 50) / 100

/-! ## IRAs: § 219 (b) (5), § 408 (d) (2), (o), § 408A (c), (d) (3), § 4973 -/

def iraDollarLimit (p : YP) (age : Nat) : Int := p.iraLimit + (if 50 ≤ age then p.iraCatchUp else 0)

/-- § 408A(c)(3): the Roth limit reduced over a $10,000 range ($15,000 unmarried; $0 to $10,000 for a married
individual filing separately), rounded up to $10 with a $200 floor (§ 219(g)(2)(B), (C) as applied by Pub. 590-A
Worksheet 2-1). -/
def rothAllowed (p : YP) (joint mfs : Bool) (magi limit : Int) : Int :=
  let lo := if mfs then 0 else if joint then p.rothJoint else p.rothSingle
  let range : Int := if joint || mfs then 10000 else 15000
  if magi ≤ lo then limit
  else if magi ≥ lo + range then 0
  else
    let r := limit * (lo + range - magi) / range
    let r10 := (r + 9) / 10 * 10
    if r10 < 200 then 200 else min limit r10

/-- § 408(d)(2): the nontaxable part of a conversion is its share of the basis in all traditional IRAs (the basis
over the year-end value plus the amount converted, Form 8606 lines 6-13). -/
def conversionTaxable (x : AdultX) : Int :=
  let conv := pos x.rothConversion
  if conv = 0 then 0 else
  let basis := pos x.iraBasis + pos x.nondeductibleIraContribution
  let total := pos x.iraYearEndBalance + conv
  conv - min conv (if total = 0 then 0 else conv * basis / total)

/-! ## Ministers: § 107, § 1402 (a) (8), § 3121 (b) (8) -/

/-- § 107(2): the rental allowance is excluded to the extent used to provide a home and not above its fair rental
value (furnished, plus utilities). -/
-- IRC 3121(b)(8)(A), 1402(c)(4): covered wages of a minister are distinct from ministry pay.
-- Official 2024 Code, us_usc2024_3121.html SHA256 17bef9602497afdf4c0792de0d89c81f417fee1a71e292f4e7dbc76d380903ab.
def ministerCoveredWages (wages : Int) (x : AdultX) : Int :=
  min (pos wages) (pos x.nonministerWages)

-- IRC 1402(a)(8): active housing enters "without regard to section 107";
-- parsonage/allowance "provided after the individual retires" does not.
-- Official 2024 Code SHA256 557324ea7bd53515f953997ceaf912a1f161fe9d2daf8084315adc842a800275.
def ministerActiveHousing (x : AdultX) : Int :=
  if x.ministerHousingAfterRetirement then 0
  else pos x.ministerHousingAllowance + pos x.ministerParsonageValue

def ministerExcluded (x : AdultX) : Int :=
  if !x.minister then 0 else
  let a := pos x.ministerHousingAllowance
  let frv := if x.housingFairRentalValue < 0 then a else x.housingFairRentalValue
  let used := if x.housingCostsPaid < 0 then a else x.housingCostsPaid
  min a (min (pos frv) (pos used))

/-! ## Mortgage interest: § 163 (h) (3) (B), (F) -/

/-- § 163(h)(3)(F)(i)(II), (iii): acquisition indebtedness after 15 December 2017 is limited to $750,000 ($375,000
married filing separately); earlier debt keeps the $1,000,000 ($500,000) limit, which does not add to the later one
(Pub. 936 Table 1). A boat or vehicle counts as a residence only with sleeping, cooking and toilet facilities (Reg.
§ 1.163-10T(p)(3)(ii)); otherwise its interest is personal interest (§ 163(h)(1)). -/
def qualifiedResidenceInterest (h : HouseX) (mfs : Bool) : Int :=
  let second := if h.secondResidenceFacilities then pos h.secondResidenceInterest else 0
  let secondDebt := if h.secondResidenceFacilities then pos h.secondResidenceDebt else 0
  let interest := pos h.mortgageInterest + second
  let pre := pos h.mortgageDebtPre2018
  let post := pos h.mortgageDebt + secondDebt
  let total := pre + post
  if total = 0 then interest else
  let l1 : Int := if mfs then 500000 else 1000000
  let l2 : Int := if mfs then 375000 else 750000
  let lim6 := min pre l1
  let lim := min (max lim6 l2) (lim6 + post)
  if lim ≥ total then interest else interest * lim / total

/-! ## Bonds: § 103, § 141 -/

/-- § 141(a), (b)(1), (2): a bond is a private activity bond when more than 10 % of the proceeds are for private
business use and more than 10 % of the debt service is secured by or paid from private business property or
payments; § 103(b)(1): its interest is taxable unless it is a qualified bond (§ 141(e)). -/
def exemptInterest (h : HouseX) : Int :=
  let pab := h.bondPrivateBusinessUseBp > 1000 && h.bondPrivateSecurityBp > 1000
  if pab && !h.bondQualifiedPrivateActivity then 0 else pos h.taxExemptInterest

def bondInterestTaxable (h : HouseX) : Int := pos h.taxExemptInterest - exemptInterest h

/-! ## § 280A (g): a dwelling used as a residence and rented for less than 15 days -/

-- 26 U.S.C. §§ 61(a)(5), 280A(d)(1), (g): excluded only when actual rental days are stated and fewer than 15
def residenceRentTaxable (h : HouseX) : Int :=
  if 0 ≤ h.residenceRentalDays && h.residenceRentalDays < 15 then 0 else pos h.residenceRentalIncome

/-! ## § 7702 (g), § 817 (h): income on a life insurance contract -/

/-- Income credited to a contract that meets § 7702 (and, for a variable contract, the § 817(h) diversification
rules) is not taxed to the policyholder; a contract that fails is taxed on it (§ 7702(g)(1)), and a policyholder
who controls the investments is treated as their owner (investor control). -/
-- 26 U.S.C. §§ 7702(g)(1), 72(e)(2)(B)(i), 1411(c)(1)(A)(i): § 7702 life insurance inside build-up exempt; failed contracts and explicit nonqualified annuity earnings taxable
def insuranceIncomeTaxable (h : HouseX) : Int :=
  (if h.contractMeets7702 && !h.investorControl then 0 else h.insuranceContractIncome) + pos h.annuityIncome
    -- IRC 72(e)(5)(A)(ii), (E)(ii): "included in gross income, but only to the extent it exceeds
    -- the investment in the contract" on "complete surrender, redemption, or maturity".
    -- Official 2024 Code, us_usc2024_72.html SHA256 eec9d33e0296f7cce4ae0b344c7817593b118b29c63dc7561a5bfc76bdb5488b.
    + pos h.insuranceSurrenderGain

/-! ## § 183: activities not engaged in for profit -/

/-- § 183(d): presumed engaged in for profit with a profit in 3 or more of 5 consecutive years (2 of 7 for horses);
otherwise the facts (Reg. § 1.183-2(b)). -/
-- Official 2024 Code (held), § 183(c)-(d): "any activity other than one with respect to which
-- deductions are allowable ... under section 162 or ... section 212"; "unless the Secretary
-- establishes to the contrary". An explicit purpose flag is the supplied factual determination.
-- https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partVI-sec183.htm
-- Held: exchange/law/US/us_usc2024_183_adj31.html, SHA256
-- dee068fb535e00e0be64116a4f3ff24c79d626b95c961de6d9158134d6ffbfc0.
-- Shared classification for 2025 and 2026; no indexed amount changes.
def activityForProfit (h : HouseX) : Bool :=
  if h.activityProfitMotiveKnown then h.activityProfitMotive
  else h.activityProfitMotive || h.activityProfitYears ≥ (if h.activityHorses then 2 else 3)

/-- 26 U.S.C. § 1402(a): "gross income derived by an individual from any trade or business
carried on by such individual". Receipts alone do not establish that classification.
Official 2024 Code, exchange/law/US/us_usc2024_1402.html, SHA256
557324ea7bd53515f953997ceaf912a1f161fe9d2daf8084315adc842a800275;
https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap2-sec1402.htm. -/
def activityPurposeIncomplete (h : HouseX) : Bool :=
  (h.activityGrossIncome != 0 || h.activityExpenses != 0) &&
    !h.activityProfitMotiveKnown && !activityForProfit h

/-- For profit: the net result is business income (Schedule C, loss allowed). Not for profit: the gross income is
income and § 183(b) deductions are miscellaneous itemized deductions, disallowed by § 67(g). -/
def activityBusiness (h : HouseX) : Int := if activityForProfit h then h.activityGrossIncome - h.activityExpenses else 0
def activityOther (h : HouseX) : Int := if activityForProfit h then 0 else pos h.activityGrossIncome

/-! ## Oil and gas: § 263 (c), § 611, § 613, § 613A, § 469 (c) (3) -/

/-- § 263(c) election: intangible drilling costs expensed; § 613A(c): percentage depletion 15 % of gross income from
the property, at most the taxable income from the property (§ 613(a)), compared with cost depletion (the larger is
allowed, § 613(a)). The 65 %-of-taxable-income limit (§ 613A(d)(1)) and the 1,000-barrel depletable quantity are not
applied. -/
def oilGasNet (h : HouseX) : Int :=
  let before := h.oilGasGross - h.oilGasCosts - h.oilGasIdc
  let pct := min ((15 * pos h.oilGasGross + 50) / 100) (pos before)
  before - max pct (pos h.oilGasCostDepletion)

/-! ## § 469: passive activity losses from rental real estate -/

/-- Rental real estate is passive (§ 469(c)(2)) unless the taxpayer is a real estate professional who materially
participates (§ 469(c)(7)); a property with an average customer use of 7 days or less is not a rental activity
(Reg. § 1.469-1T(e)(3)(ii)(A)) and is nonpassive with material participation. -/
def rentalNonpassive (h : HouseX) (rep : Bool) : Bool :=
  h.rentalMaterialParticipation && (rep || (0 ≤ h.rentalAverageStayDays && h.rentalAverageStayDays ≤ 7))

/-- § 469(i): up to $25,000 of loss from rental real estate with active participation, reduced by 50 % of modified
AGI above $100,000 ($12,500 and $50,000 for a married individual filing separately and living apart; none if living
together, taken here). -/
def rentalAllowedLoss (h : HouseX) (rep mfs : Bool) (magi : Int) : Int :=
  let loss := pos (- h.rentalNet)
  if loss = 0 then 0
  else if rentalNonpassive h rep then loss
  else if !h.rentalActiveParticipation || mfs then 0
  else min loss (pos (25000 - pos (magi - 100000) / 2))

/-- The rental result on the return: income as it is, a loss as far as allowed. -/
def rentalOnReturn (h : HouseX) (rep mfs : Bool) (magi : Int) : Int :=
  if h.rentalNet ≥ 0 then h.rentalNet else - rentalAllowedLoss h rep mfs magi

/-! ## § 83: restricted property; § 457A; § 933 -/

/-- § 83 (a): property transferred in connection with services is income when it vests, at its value less the amount
paid; § 83 (b): an election in the year of transfer includes it then (at the value at grant), and nothing at vesting.
§ 457A (a): compensation deferred under a nonqualified entity plan is income when no longer at risk of forfeiture. -/
def section83Income (x : AdultX) (law : Nat := 0) : Int :=
  (if x.section83bElectedEarlier then 0 else pos (x.restrictedStockVestedValue - x.restrictedStockPaid))
    + pos (x.section83bGrantValue - (if x.section83bGrantValue > 0 then x.restrictedStockPaid else 0))
    + (if preLaw law 2009 then 0 else pos x.deferredCompNonqualifiedEntity)
    -- 26 CFR 1.83-7(a): when a related transferee exercises a nonqualified option (no
    -- readily ascertainable FMV at grant), §83(a) applies to the transfer of property
    -- pursuant to exercise; the spread is compensation to the service provider.
    -- The 2003-07-02 exception removes only the disposition trigger, not exercise.
    + pos x.optionSpreadRelatedTransfer  -- IRC §83(a); 26 CFR 1.83-7(a)

/-- § 933 (1): income from sources within Puerto Rico of a bona fide resident for the whole year is excluded,
"except amounts received for services performed as an employee of the United States or any agency thereof". -/
def puertoRicoIncluded (x : AdultX) : Int :=
  if x.bonaFidePuertoRicoResident && !x.usGovernmentEmployee then 0 else pos x.puertoRicoSourceIncome

/-! ## § 401 (a) (9) (H), § 4974: inherited IRAs -/

/-- Required minimum distribution from an inherited IRA: an eligible designated beneficiary (§ 401 (a) (9) (E) (ii))
over the life expectancy; any other designated beneficiary: the whole account by the end of the tenth year after the
death (§ 401 (a) (9) (H) (i)), with annual distributions over the life expectancy meanwhile when the owner died on or
after the required beginning date (Treas. Reg. § 1.401 (a) (9)-5 (d) (1) (ii)). -/
def inheritedRmd (x : AdultX) (law : Nat := 0) : Int :=
  let b := pos x.inheritedIraBalance
  let le := x.beneficiaryLifeExpectancy
  if b == 0 then 0
  else if x.eligibleDesignatedBeneficiary || preLaw law 2020 then (if le ≤ 0 then b else b / le)
  else if x.yearsSinceDeath ≥ 10 then b
  else if x.ownerDiedAfterRequiredBeginningDate then (if le ≤ 0 then b else b / le) else 0

/-- § 4974 (a): 25 % of the shortfall below the required distribution. -/
def rmdShortfall (x : AdultX) (law : Nat := 0) : Int := pos (inheritedRmd x law - pos x.inheritedIraDistribution)

/-! ## § 170 (h) (7), § 170 (l) -/

/-- § 170 (h) (7) (Pub. L. 117-328 § 605): a qualified conservation contribution by a partnership is not treated as
one if it exceeds 2.5 times the sum of the partners relevant basis; § 170 (l) (as amended by Pub. L. 115-97 § 11011):
no deduction for amounts paid for the right to buy tickets for athletic events (`athleticSeatingPayment`). -/
def easementDeduction (h : HouseX) : Int :=
  let v := pos h.conservationEasementValue
  let e := if h.easementViaPartnership && 2 * v > 5 * pos h.easementPartnershipBasis && !preLaw h.law 2022 then 0 else v
  -- § 170 (l) before Pub. L. 115-97: 80 % of the athletic seating payment treated as a charitable contribution
  let seat := if preLaw h.law 2018 then 8 * pos h.athleticSeatingPayment / 10 else 0
  -- Treas. Reg. § 1.170A-1 (h) (3) (T.D. 9864, 2019): the contribution is reduced by the state tax credit received
  let sc := pos h.charitableWithStateCredit
  let scDed := if preLaw h.law 2019 then sc else sc - sc * min 10000 (pos h.stateCreditBp) / 10000
  e + seat + scDed

/-! ## § 7520 factors (term certain), × 1,000,000 -/

/-- Present value of 1 due after `n` years at `rBp` (§ 7520 rate, basis points). -/
def discountFactor (rBp : Int) (n : Nat) : Int :=
  (List.range n).foldl (fun d _ => d * 10000 / (10000 + rBp)) 1000000

/-- Present value of 1 a year for `n` years, paid at the end of each year. -/
def annuityFactor (rBp : Int) (n : Nat) : Int :=
  ((List.range n).foldl (fun (acc : Int × Int) _ =>
    let d := acc.1 * 10000 / (10000 + rBp)
    (d, acc.2 + d)) ((1000000 : Int), (0 : Int))).2

/-- § 170 (f) (2) (A), § 664 (d) (1): the deduction for a charitable remainder annuity trust is the value of the
remainder: the property less the present value of the annuity (§ 7520, term certain). -/
def crtDeduction (h : HouseX) : Int :=
  if h.crtContributedValue ≤ 0 then 0 else
  pos (h.crtContributedValue - pos h.crtAnnuity * annuityFactor h.crtRateBp h.crtTermYears.toNat / 1000000)

/-- HHS poverty guidelines 2025 (90 FR 5917): $15,650 plus $5,500 per additional person. -/
def fpl2025 (n : Nat) : Int := 15650 + 5500 * ((n : Int) - 1)

/-- 42 U.S.C. § 1395r (i), § 1395w-113 (a) (7): monthly Part B and Part D income-related adjustments (cents) by
modified AGI two years earlier (CMS fact sheets 2025, 2026); joint thresholds twice the individual ones except the
top ($750,000). -/
def irmaaMonthly (year : Nat) (joint : Bool) (magi : Int) : Int :=
  let t : List Int := if year == 2026 then [109000, 137000, 171000, 205000] else [106000, 133000, 167000, 200000]
  let amt : List Int := if year == 2026 then [9570, 24040, 38500, 52960, 57800] else [8770, 22030, 35290, 48550, 52970]
  -- a joint return is compared with twice each threshold ("greater than"), not halved with integer division
  let k : Int := if joint then 2 else 1
  let top := if joint then magi ≥ 750000 else magi ≥ 500000
  if top then amt.getD 4 0
  else if magi > k * t.getD 3 0 then amt.getD 3 0 else if magi > k * t.getD 2 0 then amt.getD 2 0
  else if magi > k * t.getD 1 0 then amt.getD 1 0 else if magi > k * t.getD 0 0 then amt.getD 0 0 else 0

/-! ## Checks -/

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rothAllowed (yp 2025) false false 157500 7000 == 3500
#guard rothAllowed (yp 2025) false false 300000 7000 == 0
#guard rothAllowed (yp 2026) true false 100000 7500 == 7500
#guard conversionTaxable { rothConversion := 7000, nondeductibleIraContribution := 7000 } == 0
#guard conversionTaxable { rothConversion := 7000, nondeductibleIraContribution := 7000, iraYearEndBalance := 63000 } == 6300
#guard excludedDeferrals (yp 2025) 45 { deferrals401k := 30000, deferrals457b := 23500 } == 47000
#guard excludedDeferrals (yp 2026) 61 { deferrals401k := 40000 } == 35750
/-! ## § 402(b)(1), § 83(a), § 415(c)(1)(B), § 3121(a)(5)(A): vested employer contributions above § 415(c) in a nonexempt trust -/
-- Level: Federal | Years in force: 2025 and 2026
-- Held law: exchange/law/US/us_usc2024_415.html (USCODE-2024 Title 26, https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapD-partI-subpartB-sec415.htm, sha256=2e6417b4aa6fe0cf7df984d680939f2920c7fc18869045a0df323192043619b1):
--   26 U.S.C. § 415(c)(1): "contributions and other additions with respect to a participant exceed the limitation of this subsection if, when expressed as an annual addition (within the meaning of paragraph (2)) to the participant's account, such annual addition is greater than the lesser of (A) $40,000 [indexed: $70,000 for 2025 per IRS Notice 2024-80; $72,000 for 2026 per IRS Notice 2025-67], or (B) 100 percent of the participant's compensation."
-- Held law: exchange/law/US/us_usc2024_402.html (https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapD-partI-subpartA-sec402.htm, sha256=eaca514317173d22ff550175c117634828dc4cd7b92a0615d7abfc552f6b77c6):
--   26 U.S.C. § 402(b)(1): "Contributions to an employees' trust made by an employer during a taxable year of the employer which ends with or within a taxable year of the trust for which the trust is not exempt from tax under section 501(a) shall be included in the gross income of the employee in accordance with section 83 (relating to property transferred in connection with performance of services)".
-- Held law: exchange/law/US/us_usc2024_83.html (https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleA-chap1-subchapB-partII-sec83.htm, sha256=cecdf95d9db415339bb823e04e059c582b71211b19c5f92812b2d1fa85eb4cd6):
--   26 U.S.C. § 83(a): included in gross income in the first taxable year in which rights "are transferable or are not subject to a substantial risk of forfeiture".
-- Held law: exchange/law/US/us_usc2024_3121.html (https://www.govinfo.gov/content/pkg/USCODE-2024-title26/html/USCODE-2024-title26-subtitleC-chap21-subchapC-sec3121.htm, sha256=17bef9602497afdf4c0792de0d89c81f417fee1a71e292f4e7dbc76d380903ab):
--   26 U.S.C. § 3121(a)(5)(A): excludes only payments "from or to a trust described in section 401(a) which is exempt from tax under section 501(a)"; nonexempt vested employer contributions are FICA wages under § 3121(a).
-- Conditions: (1) § 415(c)(1)(A)-(B) dollar and 100%-of-compensation ceiling [modelled]; (2) § 415(c)(3) participant compensation [modelled from cash wages, tips, overtime, taxable housing, self-employment]; (3) nonexempt trust & substantially vested interest under § 402(b)(1)/§ 83(a) [input flag employerPlanVestedNonexempt]; (4) EPCRS in-trust correction [input flag employerPlanExcessCorrectedInTrust]; (5) § 402(b)(4) HCE vested-accrued-benefit inclusion and § 415(c)(3)(C) permanent-disability election [not modelled].
def comp415 (wages se : Int) (x : AdultX) : Int :=
  pos (wages + x.tips + x.overtimePremium
    + pos x.ministerHousingAllowance - ministerExcluded x)
  + pos (se + x.guaranteedPayments + (if x.limitedPartner then 0 else x.partnershipShare))

def employerPlanExcess415 (p : YP) (wages se : Int) (x : AdultX) : Int :=
  let limit415 := min p.annualAdditions (comp415 wages se x)
  let emp := pos x.employerPlanContributions
  let d401 := min (pos x.deferrals401k) p.deferral
  let totalExcess := pos (d401 + emp + pos x.afterTaxPlanContributions - limit415)
  let afterDeferralReturn := pos (totalExcess - excessAnnualAdditions p x)
  min emp afterDeferralReturn

def nonexemptEmployerPlan (p : YP) (wages se : Int) (x : AdultX) : Int :=
  if x.employerPlanVestedNonexempt && !employerPlanCorrectionInTrust x then
    employerPlanExcess415 p wages se x
  else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excessAnnualAdditions (yp 2025) { employerPlanContributions := 100000 } == 0
#guard excessAnnualAdditions (yp 2026) { employerPlanContributions := 100000 } == 0
#guard excessAnnualAdditions (yp 2025) { deferrals401k := 20000, employerPlanContributions := 60000 } == 10000
#guard hsaDeductible (yp 2025) 40 { hsaContributions := 9000, hsaFamilyCoverage := true } == 8550
#guard qualifiedResidenceInterest { mortgageInterest := 75000, mortgageDebt := 1500000 } false == 37500
#guard qualifiedResidenceInterest { mortgageInterest := 37500, mortgageDebt := 750000 } false == 37500
#guard qualifiedResidenceInterest { secondResidenceInterest := 20000, secondResidenceDebt := 400000, secondResidenceFacilities := false } false == 0
#guard rentalAllowedLoss { rentalNet := -40000 } false false 120000 == 15000
#guard rentalAllowedLoss { rentalNet := -40000, rentalMaterialParticipation := true } true false 500000 == 40000
#guard rentalAllowedLoss { rentalNet := -40000, rentalMaterialParticipation := true, rentalAverageStayDays := 4 } false false 500000 == 40000
#guard exemptInterest { taxExemptInterest := 1000, bondPrivateBusinessUseBp := 9000, bondPrivateSecurityBp := 0 } == 1000
#guard exemptInterest { taxExemptInterest := 1000, bondPrivateBusinessUseBp := 9000, bondPrivateSecurityBp := 9000 } == 0
#guard oilGasNet { oilGasGross := 100000, oilGasCosts := 20000, oilGasIdc := 50000 } == 15000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard nonexemptEmployerPlan (yp 2025) 0 0 { employerPlanContributions := 70000 } == 0
#guard nonexemptEmployerPlan (yp 2025) 0 0 { employerPlanContributions := 70000, employerPlanVestedNonexempt := true } == 70000
#guard nonexemptEmployerPlan (yp 2026) 0 0 { employerPlanContributions := 72000 } == 0
#guard nonexemptEmployerPlan (yp 2026) 0 0 { employerPlanContributions := 72000, employerPlanVestedNonexempt := true } == 72000
#guard nonexemptEmployerPlan (yp 2026) 100000 0 { employerPlanContributions := 50000, employerPlanVestedNonexempt := true } == 0
#guard nonexemptEmployerPlan (yp 2026) 40000 0 { employerPlanContributions := 60000, employerPlanVestedNonexempt := true } == 20000
#guard nonexemptEmployerPlan (yp 2025) 100000 0 { employerPlanContributions := 80000, employerPlanVestedNonexempt := true } == 10000
#guard nonexemptEmployerPlan (yp 2026) 0 0 { employerPlanContributions := 72000, employerPlanVestedNonexempt := true, employerPlanExcessCorrectedInTrust := true } == 0

end Compare.Extra
