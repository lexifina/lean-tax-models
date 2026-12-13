import CuGlobal.Pit
import CuGlobal.VehicleSales
import CuGlobal.CashPrizes
import CuGlobal.BankSavings
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Cuba: additional household income and personal disposals

Occasional resident motor-vehicle sales and cash prizes use Ley113arts41-45 through their scoped families.
Cuban-bank savings interest is excluded under Ley113art18(i) when its source facts are established.
Other additional personal income/disposals remain explicitly uncomputed: CuTax.out computes
wages and their employee contributions only, not amounts routed into unused capital fields.
Sources and scope: owners/CU/FIXES.md CU-12 through CU-15, CAPITAL_FOLLOWUP, SOURCES.json.
-/

namespace CuGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon CuGlobal

/-- Absent numeric facts use the canonical zero default; invalid or nonzero facts stay uncomputed. -/
def absentOrZero (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.num n) => n.mantissa == 0
  | _ => false

def absentOrFalse (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.bool false) => true
  | _ => false

def absentOrAllowed (j : Lean.Json) (k : String) (allowed : List String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.str s) => allowed.contains s
  | _ => false

/-- Absent or explicitly true boolean fact. -/
def absentOrTrue (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.bool true) => true
  | _ => false

def nonNegIntVal (j : Lean.Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .error _ => some 0
  | .ok (.num n) => if n.exponent == 0 && n.mantissa >= 0 then some n.mantissa else none
  | _ => none

def singleNonNegInt (objs : List Lean.Json) (k : String) : Option Int :=
  let present := objs.filter fun o => match o.getObjVal? k with | .error _ => false | _ => true
  if present.length > 1 then none
  else if objs.all (fun o => (nonNegIntVal o k).isSome) then
    some (objs.foldl (fun acc o => acc + (nonNegIntVal o k).getD 0) 0)
  else none

/-- Ley 113/2012 art. 26(2), as modified by Decreto-Ley 93/2024 art. único
(GOC-2024-445-O78, 19/08/2024; consolidated GOC-2026-ES1, 12/01/2026 pp. 7–8):
progressive annual scale for dividends/participations paid to resident partners
of Cuban private companies (MIPYMEs). -/
def divSchedule : Schedule := Schedule.ofList
  [(0, 300), (75000, 500), (150000, 1000), (250000, 1500), (350000, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem divSchedule_valid : TaxKernel.Schedule.wf divSchedule = true := by decide

def dividendRecipient (c : HouseholdLine) : Option Nat :=
  match c.raw.getObjVal? TaxKernel.K.«cuDividendRecipientAdult».name with
  | .error _ => if c.adults.length == 1 then some 0 else none
  | .ok (.num n) =>
    if n.exponent == 0 && n.mantissa == 1 && c.adults.length >= 1 then some 0
    else if n.exponent == 0 && n.mantissa == 2 && c.adults.length >= 2 then some 1
    else none
  | _ => none

def dividendScopeOk (objs : List Lean.Json) : Bool :=
  objs.all (fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuDividendPromptPayment" &&
    absentOrFalse j "foreign" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    absentOrAllowed j "sourceCountry" ["", "CU", "cu"] &&
    absentOrAllowed j "cuDividendPayer" ["", "privateMIPYME", "mipyme", "MIPYME", "domesticCompany", "company"] &&
    absentOrTrue j "payerResident") &&
  (singleNonNegInt objs "cuDividendSocialContributionPaid").isSome &&
  (singleNonNegInt objs "cuDividendWithheld").isSome

/-- Ley 113 art. 26(2) (DL 93/2024 art. único), DL 92/2024 art. 5(2)(b):
scope check for household scalar dividends. -/
def scalarDividendIssue (g : CanonGlobal) : Option String :=
  let c := g.household
  if g.entity != .household then some "not a household return"
  else if g.year != 2025 && g.year != 2026 then some "dividend scale year not established"
  else if c.dividends < 0 then some "negative dividend receipts"
  else if g.incomes.any (fun i => i.kind == .dividend && (i.amount != 0 || i.withheld != 0)) then
    some "scalar and typed dividend entries both present"
  else match dividendRecipient c with
  | none => some "dividend recipient not established"
  | some idx =>
    let adult := ((TaxKernel.K.«adults».arr c.raw)[idx]?).getD Lean.Json.null
    let objs := [g.raw, c.raw, adult]
    if !dividendScopeOk objs then
      some "dividend residence, payer, currency, deductions or payment facts outside domestic MIPYME scope"
    else none

/-- Ley 113 art. 26(2) (DL 93/2024 art. único): scope check for a typed dividend entry. -/
def typedDividendIssue (g : CanonGlobal) (i : Income) (j : Lean.Json) : Option String :=
  let c := g.household
  if g.entity != .household || i.kind != .dividend then some "not a household dividend entry"
  else if g.year != 2025 && g.year != 2026 then some "dividend scale year not established"
  else if c.dividends != 0 then some "scalar and typed dividend entries both present"
  else if i.foreign then some "foreign dividend outside domestic MIPYME scope"
  else if i.amount < 0 || i.withheld < 0 then some "negative dividend amount or withholding"
  else if (VehicleSales.wholeCount j "person" (some 0)).isNone || i.person >= c.adults.length then
    some "dividend recipient person index not established"
  else if !VehicleSales.validDate g j then some "dividend date outside income year"
  else
    let adult := ((TaxKernel.K.«adults».arr c.raw)[i.person]?).getD Lean.Json.null
    let objs := [g.raw, c.raw, adult, j]
    if !dividendScopeOk objs then
      some "dividend residence, payer, currency, deductions or payment facts outside domestic MIPYME scope"
    else none

def isHandledTypedDividend (g : CanonGlobal) (i : Income) (n : Nat) : Bool :=
  i.kind == .dividend && (typedDividendIssue g i (CashPrizes.rawIncome g n)).isNone

def dividendStatute (year : Int) : String :=
  "Ley113 arts17(d),20,22,26(2) (DL93/2024 art.unico, GOC-2024-445-O78); DL92/2024 art5(2)(b); " ++
  (if year == 2026 then "Ley181 (2026) art45" else "Ley174 (2025) art61") ++
  "; domestic company/MIPYME dividend scale on annual DJ, separate from monthly wage withholding (MFP Res.41/2023); whole-CUP floor convention"

def dividendCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  let c := g.household
  if c.dividends > 0 then
    match scalarDividendIssue g, dividendRecipient c with
    | none, some idx =>
      let adult := ((TaxKernel.K.«adults».arr c.raw)[idx]?).getD Lean.Json.null
      let objs := [g.raw, c.raw, adult]
      let cess := (singleNonNegInt objs "cuDividendSocialContributionPaid").getD 0
      let wh := (singleNonNegInt objs "cuDividendWithheld").getD 0
      [charge .pit "Impuesto sobre Ingresos Personales (dividendos)" c.dividends
        (fun x => pos (x - CuTax.minimoExento - cess))
        (fun b => pos (divSchedule.tax Rule.unitDown b - wh))
        (event := "year dividends")
        (statute := dividendStatute g.year)]
    | _, _ => []
  else if c.dividends == 0 then
    let indexed := g.incomes.zipIdx.filter (fun (i, _) => i.kind == .dividend)
    let persons := (List.range c.adults.length).filter fun p =>
      indexed.any (fun (i, _) => i.person == p && (i.amount != 0 || i.withheld != 0))
    persons.flatMap fun p =>
      let pItems := indexed.filter (fun (i, _) => i.person == p)
      if pItems.any (fun (i, n) => (typedDividendIssue g i (CashPrizes.rawIncome g n)).isSome) then []
      else
        let gross := pItems.foldl (fun acc (i, _) => acc + i.amount) 0
        if gross <= 0 then []
        else
          let adult := ((TaxKernel.K.«adults».arr c.raw)[p]?).getD Lean.Json.null
          let baseCess := (singleNonNegInt [g.raw, c.raw, adult] "cuDividendSocialContributionPaid").getD 0
          let itemCess := pItems.foldl (fun acc (_, n) => acc + (nonNegIntVal (CashPrizes.rawIncome g n) "cuDividendSocialContributionPaid").getD 0) 0
          let cess := baseCess + itemCess
          let wh := pItems.foldl (fun acc (i, _) => acc + i.withheld) 0
          [charge .pit "Impuesto sobre Ingresos Personales (dividendos)" gross
            (fun x => pos (x - CuTax.minimoExento - cess))
            (fun b => pos (divSchedule.tax Rule.unitDown b - wh))
            (event := "year dividends")
            (statute := dividendStatute g.year)]
  else []

def dividendUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .household || g.household.dividends == 0 then [] else
  match scalarDividendIssue g with
  | some why => [s!"1100 household dividends: {why}; personal-income liability not computed; zero is not an exemption"]
  | none =>
    ["1100 household dividends: separate global charge applies Ley 113 art.26(2) (DL 93/2024) scale assuming domestic MIPYME/company payer, omitted social-security deduction, withholding and early-payment relief are zero; legacy PIT line excludes this income"]

/-- Ley 113 art.18(i): aggregate personal interest from a Cuban bank savings account. -/
def householdSavingsInterest (c : HouseholdLine) : Bool :=
  let src := TaxKernel.K.«cuInterestSource».str c.raw
  let acct := TaxKernel.K.«cuAccountType».str c.raw
  c.interest > 0 &&
  ((src == "bankSavings" && ["", "savings", "bankSavings"].contains acct) ||
   (acct == "bankSavings" && absentOrAllowed c.raw "cuInterestSource" ["", "bankSavings"])) &&
  (TaxKernel.K.«cuBankCountry».str c.raw).toUpper == "CU" &&
  (TaxKernel.K.«sourceCountry».str c.raw "CU").toUpper == "CU" &&
  TaxKernel.K.«currency».str c.raw "CUP" == "CUP" &&
  absentOrZero c.raw "cuInterestWithheld" && absentOrZero c.raw "cuInterestForeignTaxPaid"

/-- Ley 113 art.18(f): social-security pension may be stated at household or adult level;
omitted cuPensionSource defaults to statutory social-security pension. -/
def pensionSourceSocial (c : HouseholdLine) : Bool :=
  let adultRaws := (TaxKernel.K.«adults».arr c.raw).toList
  absentOrAllowed c.raw "cuPensionSource" ["", "socialSecurity"] &&
  c.adults.zipIdx.all fun (a, n) =>
    a.pension == 0 ||
    absentOrAllowed ((adultRaws[n]?).getD Lean.Json.null) "cuPensionSource" ["", "socialSecurity"]

/-- Ley113 arts.16,17,19: a sole rental owner and a different own-account recipient. -/
def distinctTradeRental (g : CanonGlobal) : Bool :=
  let c := g.household
  let owner := match c.raw.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with
    | .ok (.num n) =>
      if n.exponent == 0 && n.mantissa == 1 then some (0 : Nat)
      else if n.exponent == 0 && n.mantissa == 2 then some (1 : Nat) else none
    | _ => none
  let a1 := c.adults.headD {}
  let a2 := (c.adults.drop 1).headD {}
  let allocation :=
    (owner == some 0 && a1.selfEmployment == 0 && a2.selfEmployment > 0) ||
    (owner == some 1 && a2.selfEmployment == 0 && a1.selfEmployment > 0)
  g.entity == .household && (g.year == 2025 || g.year == 2026) &&
  c.adults.length == 2 && allocation && c.rentalIncome > 0 &&
  c.adults.all (fun a => a.wages == 0 && a.pension == 0) &&
  c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 &&
  c.charitable == 0 && c.pensionContributions == 0 &&
  g.incomes.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty &&
  (([g.raw, c.raw] ++ (TaxKernel.K.«adults».arr c.raw).toList).all fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuRentalPromptPayment" &&
    absentOrFalse j "cuSelfEmploymentPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
    absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    ["cuRentalExpenses", "cuRentalTaxesPaid", "cuRentalWithheld", "cuRentalOtherDeductions", "cuRentalAdvancePaid",
     "cuSelfEmploymentExpenses", "cuSelfEmploymentTaxesPaid", "cuSelfEmploymentRentPaid",
     "cuSelfEmploymentAdvancePaid", "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions", "cuSelfSocialContributionPaid"].all (absentOrZero j) &&
    (match j.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with
     | .error _ => true
     | .ok (.num n) => n.exponent == 0 &&
         ((n.mantissa == 1 && owner == some 0) || (n.mantissa == 2 && owner == some 1))
     | _ => false))

/-- Ley113 arts17(e),20,22,26(1): one ordinary resident's nonbusiness rental receipts.
Omitted deductions and payment facts default to zero; other income and special facts are uncomputed. -/
def rentalIssue (g : CanonGlobal) : Option String :=
  let c := g.household
  -- Ley 113 arts.16,17(e),19: identify the sole natural-person recipient.
  let owner := match c.raw.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with
    | .ok (.num n) =>
      if n.exponent == 0 && n.mantissa == 1 then some (0 : Nat)
      else if n.exponent == 0 && n.mantissa == 2 then some (1 : Nat) else none
    | _ => none
  let eligible :=
    if c.adults.length == 1 then
      match c.raw.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with
      | .error _ => true
      | _ => owner == some 0
    else if c.adults.length == 2 then
      match c.raw.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with
      | .error _ => true
      | _ => owner.isSome
    else false
  let noDeductibleTradeLoss :=
    ([g.raw, c.raw] ++ (TaxKernel.K.«adults».arr c.raw).toList).all (fun j => absentOrFalse j "cuSelfEmploymentLossFullyDeductible")
  let separateTradeLoss :=
    c.adults.length == 1 && c.adults.all (fun a => a.selfEmployment <= 0) && noDeductibleTradeLoss
  if g.entity != .household || !eligible then some "rental recipient or sole ownership not established"
  else if c.adults.any (fun a => a.wages != 0) ||
      (c.adults.any (fun a => a.selfEmployment != 0) && !distinctTradeRental g && !separateTradeLoss) ||
      c.interest < 0 || c.capitalGains != 0 || c.charitable != 0 || c.pensionContributions != 0 ||
      c.dividends < 0 ||
      (g.incomes.zipIdx.any fun (i, n) => !isHandledTypedDividend g i n) || !g.disposals.isEmpty then some "rental income combined with other income or deductions"
  -- Ley 113 art.18(f): only an identified social-security pension is exempt.
  else if c.adults.any (fun a => a.pension < 0) || !pensionSourceSocial c then
    some "pension amount or social-security source not established"
  else if c.rentalIncome < 0 then some "negative rental receipts"
  else if !(([g.raw, c.raw] ++ (TaxKernel.K.«adults».arr c.raw).toList).all fun j =>
      absentOrFalse j "nonResident" && absentOrFalse j "cuRentalPromptPayment" &&
      absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
      absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
      absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
      absentOrAllowed j "currency" ["", "CUP"] &&
      ["cuRentalExpenses", "cuRentalTaxesPaid", "cuRentalWithheld", "cuRentalOtherDeductions", "cuRentalAdvancePaid", "cuSelfSocialContributionPaid"].all (absentOrZero j) &&
      (match j.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with
       | .error _ => true
       | .ok (.num n) => n.exponent == 0 &&
           ((n.mantissa == 1 && owner == some 0) || (n.mantissa == 2 && owner == some 1))
       | _ => false)) then
    some "rental residence, activity, currency, deductions or payment facts outside zero-deduction scope"
  else none

def rentalCharges (g : CanonGlobal) : List Charge :=
  let c := g.household
  if c.rentalIncome == 0 || (rentalIssue g).isSome then [] else
  [charge .pit "Impuesto sobre Ingresos Personales (arrendamiento)" c.rentalIncome
    (fun x => pos (x - CuTax.minimoExento)) (fun b => CuTax.sched.tax Rule.unitDown b)
    (event := "year rental")
    (statute := "Ley113 arts17(e),18(f),(i),20,22,26(1); " ++
      (if g.year == 2026 then "Ley181 (2026) art45" else "Ley174 (2025) art61") ++
      "; one resident rental recipient, nonbusiness rent, no deductible costs or payments; whole-CUP floor convention")]

def rentalUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .household || g.household.rentalIncome == 0 then [] else
  match rentalIssue g with
  | some why => [s!"1100 household rental: {why}; not computed"]
  | none =>
    ["1100 household rental: separate global charge assumes omitted deductible costs, other taxes paid, withholding, advance payments and early-payment relief are zero; legacy PIT line excludes this income"]

/-- Ley181/2025 art49.1: progressive scale explicitly for 2025 income. -/
def selfSchedule25 : Schedule := Schedule.ofList
  [(0,500), (25000,1000), (50000,1500), (100000,2000), (200000,2500),
   (350000,3000), (500000,3500), (650000,4000), (800000,4500), (1000000,5000)]

-- provenance: property (well-formedness of the parameter record)
theorem selfSchedule25_valid : TaxKernel.Schedule.wf selfSchedule25 = true := by decide

def selfIncome (g : CanonGlobal) : Int := (g.household.adults.headD {}).selfEmployment

/-- Ley113 arts20,22,26(1),49–52 and Ley181 art45: zero-paid-quota scope;
2026 uses the general scale in force, subject to any subsequent settlement law. -/
def selfIssue (g : CanonGlobal) : Option String :=
  let c := g.household
  let adult := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Lean.Json.null
  if g.entity != .household || c.adults.length != 1 then some "self-employment recipient outside one-person scope"
  else if g.year != 2025 && g.year != 2026 then some "self-employment settlement scale for this income year not established"
  else if c.adults.any (fun a => a.wages != 0) ||
      c.interest < 0 || c.dividends < 0 || c.capitalGains != 0 || c.rentalIncome != 0 ||
      c.charitable != 0 || c.pensionContributions != 0 ||
      (g.incomes.zipIdx.any fun (i, n) => !isHandledTypedDividend g i n) || !g.disposals.isEmpty then
    some "self-employment combined with other income or deductions"
  -- Ley 113 art.18(f): only an identified social-security pension is exempt.
  else if c.adults.any (fun a => a.pension < 0) || !pensionSourceSocial c then
    some "pension amount or social-security source not established"
  else if selfIncome g < 0 then some "negative self-employment income"
  else if !([g.raw, c.raw, adult].all fun j =>
      absentOrFalse j "nonResident" && absentOrFalse j "cuSelfEmploymentPromptPayment" &&
      absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
      absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
      absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
      absentOrAllowed j "currency" ["", "CUP"] &&
      ["cuSelfEmploymentExpenses", "cuSelfEmploymentTaxesPaid", "cuSelfEmploymentRentPaid",
       "cuSelfEmploymentAdvancePaid", "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions", "cuSelfSocialContributionPaid"].all (absentOrZero j)) then
    some "self-employment residence, regime, currency, deductions or paid quotas outside zero-deduction scope"
  else none

/-- Ley113 arts.50–52: a sole resident's own-account income and recurring nonbusiness rent. -/
def mixedEligible (g : CanonGlobal) : Bool :=
  let c := g.household
  let adultRaws := (TaxKernel.K.«adults».arr c.raw).toList
  let owner := match c.raw.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with
    | .ok (.num n) =>
      if n.exponent == 0 && n.mantissa == 1 then some (0 : Nat)
      else if n.exponent == 0 && n.mantissa == 2 then some (1 : Nat) else none
    | _ => none
  let a1 := c.adults.headD {}
  let a2 := (c.adults.drop 1).headD {}
  let singleOwner :=
    if c.adults.length == 1 then
      a1.selfEmployment > 0 &&
      (match c.raw.getObjVal? TaxKernel.K.«cuRentalSoleOwnerAdult».name with | .error _ => true | _ => owner == some 0)
    else if c.adults.length == 2 then
      (owner == some 0 && a1.selfEmployment > 0 && a2.selfEmployment == 0) ||
      (owner == some 1 && a2.selfEmployment > 0 && a1.selfEmployment == 0)
    else false
  g.entity == .household && (g.year == 2025 || g.year == 2026) &&
  singleOwner && c.rentalIncome > 0 &&
  c.adults.all (fun a => a.wages == 0 && a.pension >= 0) && pensionSourceSocial c &&
  c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 &&
  c.charitable == 0 && c.pensionContributions == 0 &&
  g.incomes.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty &&
  (([g.raw, c.raw] ++ adultRaws).all fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuRentalPromptPayment" &&
    absentOrFalse j "cuSelfEmploymentPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
    absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
    absentOrAllowed j "cuRentalFrequency" ["", "recurring"] &&
    absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    ["cuRentalExpenses", "cuRentalTaxesPaid", "cuRentalWithheld", "cuRentalOtherDeductions", "cuRentalAdvancePaid",
     "cuSelfEmploymentExpenses", "cuSelfEmploymentTaxesPaid", "cuSelfEmploymentRentPaid",
     "cuSelfEmploymentAdvancePaid", "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions", "cuSelfSocialContributionPaid"].all (absentOrZero j))

/-- Ley113 arts.50–52: aggregate recurring rent and a stated fully allowable net trade loss. -/
def lossMixedEligible (g : CanonGlobal) : Bool :=
  let c := g.household
  let adult := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Lean.Json.null
  g.entity == .household && (g.year == 2025 || g.year == 2026) && c.adults.length == 1 &&
  selfIncome g < 0 && c.rentalIncome > 0 &&
  c.adults.all (fun a => a.wages == 0 && a.pension == 0) &&
  -- Ley113 art.18(i): only classified Cuban-bank savings interest is excluded.
  (c.interest == 0 || householdSavingsInterest c) && c.dividends == 0 && c.capitalGains == 0 &&
  c.charitable == 0 && c.pensionContributions == 0 &&
  g.incomes.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty &&
  (TaxKernel.K.«cuSelfEmploymentLossFullyDeductible».bool c.raw || TaxKernel.K.«cuSelfEmploymentLossFullyDeductible».bool adult) &&
  ([g.raw, c.raw, adult].all fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuRentalPromptPayment" &&
    absentOrFalse j "cuSelfEmploymentPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
    absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
    absentOrAllowed j "cuRentalFrequency" ["", "recurring"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    (match j.getObjVal? TaxKernel.K.«cuSelfEmploymentLossFullyDeductible».name with
      | .error _ => true | .ok (.bool true) => true | _ => false) &&
    ["cuRentalExpenses", "cuRentalTaxesPaid", "cuRentalWithheld", "cuRentalOtherDeductions", "cuRentalAdvancePaid",
     "cuSelfEmploymentExpenses", "cuSelfEmploymentTaxesPaid", "cuSelfEmploymentRentPaid",
     "cuSelfEmploymentAdvancePaid", "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions", "cuSelfSocialContributionPaid"].all (absentOrZero j))

def lossMixedCharges (g : CanonGlobal) : List Charge :=
  if !lossMixedEligible g then [] else
  [charge .pit "Impuesto sobre Ingresos Personales (trabajo y arrendamiento)"
    (selfIncome g + g.household.rentalIncome)
    (fun x => pos (x - CuTax.minimoExento))
    (fun b => (if g.year == 2026 then CuTax.sched else selfSchedule25).tax Rule.unitDown b)
    (event := "year allowable trade loss and recurring rental")
    (statute := "Ley113 arts17(a),(e),20,22,26(1),50–52; " ++
      (if g.year == 2026 then "Ley181 art45: 2026 general scale; " else "Ley181 art49.1: 2025 income; ") ++
      "asserted fully allowable net loss and recurring rent; other deductions and paid quotas zero; whole-CUP floor")]

def mixedCharges (g : CanonGlobal) : List Charge :=
  if !mixedEligible g then [] else
  let se := g.household.adults.foldl (fun s a => s + a.selfEmployment) 0
  [charge .pit "Impuesto sobre Ingresos Personales (trabajo por cuenta propia y arrendamiento)"
    (se + g.household.rentalIncome)
    (fun x => pos (x - CuTax.minimoExento))
    (fun b => (if g.year == 2026 then CuTax.sched else selfSchedule25).tax Rule.unitDown b)
    (event := "year self-employment and recurring rental")
    (statute := "Ley113 arts17(a),(e),20,22,26(1),49–52; " ++
      (if g.year == 2026 then "Ley181 art45: 2026 general scale; " else "Ley181 art49.1: 2025 income; ") ++
      "one resident, recurring nonbusiness rent, zero deductible costs, taxes paid and advance quotas; whole-CUP floor convention")]

def selfCharges (g : CanonGlobal) : List Charge :=
  let income := selfIncome g
  if income == 0 || (selfIssue g).isSome then [] else
  [charge .pit "Impuesto sobre Ingresos Personales (trabajo por cuenta propia)" income
    (fun x => pos (x - CuTax.minimoExento))
    (fun b => (if g.year == 2026 then CuTax.sched else selfSchedule25).tax Rule.unitDown b)
    (event := "year self-employment")
    (statute := "Ley113 arts17(a),18(f),(i),20,22,26(1),49–52; " ++
      (if g.year == 2026 then "Ley181 art45: 2026 general scale; " else "Ley181 art49.1: 2025 income; ") ++
      "one resident, zero deductible costs, taxes paid and advance quotas; whole-CUP floor convention")]

/-- Ley113 arts.17(a),196–199: the stated private gift is separate from trade receipts.
Its own transfer-tax treatment is independent and may remain uncomputed. -/
def privateGiftOnly (g : CanonGlobal) : Bool :=
  g.transfers.length <= 1 && g.transfers.zipIdx.all (fun (t, n) =>
    let j := ((TaxKernel.K.«transfers».arr g.raw)[n]?).getD Lean.Json.null
    t.kind == .gift && t.value >= 0 && t.person < g.household.adults.length &&
    TaxKernel.K.«kind».str j == "gift" &&
    VehicleSales.wholeCount j "person" (some 0) == some (Int.ofNat t.person) &&
    absentOrAllowed j "cuGiftNature" ["", "private"] &&
    absentOrFalse j "cuGiftBusinessConnected" &&
    absentOrAllowed j "assetKind" ["", "cash"] &&
    absentOrAllowed j "currency" ["", "CUP"])

/-- Ley113 arts.16,19,22,49–52: two separate ordinary resident own-account taxpayers. -/
def twoSelfEligible (g : CanonGlobal) : Bool :=
  let c := g.household
  let adultRaws := (TaxKernel.K.«adults».arr c.raw).toList
  g.entity == .household && (g.year == 2025 || g.year == 2026) && c.adults.length == 2 &&
  -- Ley113 art.18(f): only classified social-security pensions are exempt.
  c.adults.all (fun a => a.selfEmployment > 0 && a.wages == 0 && a.pension >= 0) &&
  pensionSourceSocial c &&
  c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0 &&
  c.charitable == 0 && c.pensionContributions == 0 &&
  g.incomes.isEmpty && g.disposals.isEmpty && privateGiftOnly g &&
  (([g.raw, c.raw] ++ adultRaws).all fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuSelfEmploymentPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
    absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    ["cuSelfEmploymentExpenses", "cuSelfEmploymentTaxesPaid", "cuSelfEmploymentRentPaid",
     "cuSelfEmploymentAdvancePaid", "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions", "cuSelfSocialContributionPaid"].all (absentOrZero j))

def twoSelfCharges (g : CanonGlobal) : List Charge :=
  if !twoSelfEligible g then [] else
  g.household.adults.zipIdx.map fun (a, n) =>
    charge .pit "Impuesto sobre Ingresos Personales (trabajo por cuenta propia)" a.selfEmployment
      (fun x => pos (x - CuTax.minimoExento))
      (fun b => (if g.year == 2026 then CuTax.sched else selfSchedule25).tax Rule.unitDown b)
      (event := s!"year self-employment person {n + 1}")
      (statute := "Ley113 arts16,19,22,26(1),49–52; " ++
        (if g.year == 2026 then "Ley181 art45: 2026 general scale; " else "Ley181 art49.1: 2025 income; ") ++
        "individual resident, zero deductible costs, taxes paid and advance quotas; whole-CUP floor convention")

/-- Ley181/2025 art.49.1: own-account charge of the person distinct from the rental owner. -/
def distinctTradeCharges (g : CanonGlobal) : List Charge :=
  if !distinctTradeRental g then [] else
  g.household.adults.zipIdx.filterMap fun (a, n) =>
    if a.selfEmployment <= 0 then none else
    some (charge .pit "Impuesto sobre Ingresos Personales (trabajo por cuenta propia)" a.selfEmployment
      (fun x => pos (x - CuTax.minimoExento))
      (fun b => (if g.year == 2026 then CuTax.sched else selfSchedule25).tax Rule.unitDown b)
      (event := s!"year self-employment person {n + 1}")
      (statute := "Ley113 arts16,17(a),19,22,26(1),49–52; " ++
        (if g.year == 2026 then "Ley181 art45: 2026 general scale; " else "Ley181 art49.1: 2025 income; ") ++
        "resident distinct from rental owner; zero deductible costs, taxes paid and advance quotas; whole-CUP floor convention"))

/-- Strict whole-CUP paid amount, used only for explicitly reported payments. -/
def paidWhole (j : Lean.Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) => if n.exponent == 0 && n.mantissa >= 0 then some n.mantissa else none
  | _ => none

def absentOrPaid (j : Lean.Json) (k : String) (amount : Int) : Bool :=
  match j.getObjVal? k with
  | .error _ => true
  | .ok (.num n) => n.exponent == 0 && n.mantissa == amount
  | _ => false

/-- Ley113 arts.20,26(1),38,49–52; Ley181/2025 arts.20.3,45,49.1,51.1:
aggregate ordinary wages and own-account income in 2025 and 2026;
omitted wage CESS and monthly wage withholding default to the statutory Res.41/2023 amounts. -/
def wageTradeEligible (g : CanonGlobal) : Bool :=
  let c := g.household
  let a := c.adults.headD {}
  let adult := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Lean.Json.null
  let optPaid (k : String) (dflt : Int) : Int :=
    match c.raw.getObjVal? k with
    | .error _ => dflt
    | .ok _ => (paidWhole c.raw k).getD (-1)
  let servicePaid := optPaid "cuSelfEmploymentTaxesPaid" 0
  let wageCessPaid := optPaid "cuWageSpecialContributionPaid" (CuTax.cessAnnual a.wages)
  let wageWithheld := optPaid "cuWageIncomeTaxWithheld" (CuTax.monthlyPerson a).tax
  let sched := if g.year == 2026 then CuTax.sched else selfSchedule25
  let annual := sched.tax Rule.unitDown
    (pos (a.wages + a.selfEmployment - CuTax.minimoExento - servicePaid - wageCessPaid))
  g.entity == .household && (g.year == 2025 || g.year == 2026) && c.adults.length == 1 &&
  a.wages > 0 && a.selfEmployment > 0 && a.pension == 0 &&
  c.interest == 0 && c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome == 0 &&
  c.charitable == 0 && c.pensionContributions == 0 &&
  g.incomes.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty &&
  servicePaid >= 0 && servicePaid <= a.selfEmployment &&
  wageCessPaid >= 0 && wageCessPaid == CuTax.cessAnnual a.wages &&
  wageWithheld >= 0 && wageWithheld == (CuTax.monthlyPerson a).tax && annual >= wageWithheld &&
  ([g.raw, c.raw, adult].all fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuSelfEmploymentPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
    absentOrAllowed j "cuWageTax" ["", "monthly"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    absentOrPaid j "cuSelfEmploymentTaxesPaid" servicePaid &&
    absentOrPaid j "cuWageSpecialContributionPaid" wageCessPaid &&
    absentOrPaid j "cuWageIncomeTaxWithheld" wageWithheld &&
    ["cuSelfEmploymentExpenses", "cuSelfEmploymentRentPaid", "cuSelfEmploymentAdvancePaid",
     "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions", "cuSelfSocialContributionPaid"].all (absentOrZero j))

def wageTradeCharges (g : CanonGlobal) : List Charge :=
  if !wageTradeEligible g then [] else
  let c := g.household
  let a := c.adults.headD {}
  let servicePaid := (paidWhole c.raw "cuSelfEmploymentTaxesPaid").getD 0
  let wageCessPaid := (paidWhole c.raw "cuWageSpecialContributionPaid").getD (CuTax.cessAnnual a.wages)
  let wageWithheld := (paidWhole c.raw "cuWageIncomeTaxWithheld").getD (CuTax.monthlyPerson a).tax
  let sched := if g.year == 2026 then CuTax.sched else selfSchedule25
  [charge .pit "Impuesto sobre Ingresos Personales (salario y trabajo por cuenta propia)"
    (a.wages + a.selfEmployment)
    (fun x => pos (x - CuTax.minimoExento - servicePaid - wageCessPaid))
    (fun b => pos (sched.tax Rule.unitDown b - wageWithheld))
    (event := "year wage and self-employment")
    (statute := "Ley113 arts5(x),17(a),(g),20,22,26(1),38,49–52; " ++
      (if g.year == 2026 then "Ley181/2025 art45: 2026 general scale; " else "Ley181/2025 art49.1: 2025 income; ") ++
      "actual or statutory paid service tax and wage contribution; ordinary wage withholding already counted; other paid quotas and deductions zero; whole-CUP floor convention")]

/-- Ley113 arts.17(a),(e),18(f),(i),20,22,26(1),38; Ley174/2024 art.61; Ley181/2025 art.45:
aggregate ordinary wages and nonbusiness rental receipts for a sole resident taxpayer in 2025 and 2026;
omitted wage CESS and monthly wage withholding default to the statutory Res.41/2023 amounts. -/
def wageRentalEligible (g : CanonGlobal) : Bool :=
  let c := g.household
  let a := c.adults.headD {}
  let adult := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Lean.Json.null
  let optPaid (k : String) (dflt : Int) : Int :=
    match c.raw.getObjVal? k with
    | .error _ => dflt
    | .ok _ => (paidWhole c.raw k).getD (-1)
  let wageCessPaid := optPaid "cuWageSpecialContributionPaid" (CuTax.cessAnnual a.wages)
  let wageWithheld := optPaid "cuWageIncomeTaxWithheld" (CuTax.monthlyPerson a).tax
  let annual := CuTax.sched.tax Rule.unitDown
    (pos (a.wages + c.rentalIncome - CuTax.minimoExento - wageCessPaid))
  g.entity == .household && (g.year == 2025 || g.year == 2026) && c.adults.length == 1 &&
  a.wages > 0 && a.selfEmployment == 0 && a.pension >= 0 && pensionSourceSocial c &&
  c.rentalIncome > 0 && (c.interest == 0 || householdSavingsInterest c) &&
  c.dividends == 0 && c.capitalGains == 0 &&
  c.charitable == 0 && c.pensionContributions == 0 &&
  g.incomes.isEmpty && g.disposals.isEmpty && g.transfers.isEmpty &&
  wageCessPaid >= 0 && wageCessPaid == CuTax.cessAnnual a.wages &&
  wageWithheld >= 0 && wageWithheld == (CuTax.monthlyPerson a).tax && annual >= wageWithheld &&
  ([g.raw, c.raw, adult].all fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuRentalPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
    absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
    absentOrAllowed j "cuWageTax" ["", "monthly"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    absentOrPaid j "cuWageSpecialContributionPaid" wageCessPaid &&
    absentOrPaid j "cuWageIncomeTaxWithheld" wageWithheld &&
    ["cuRentalExpenses", "cuRentalTaxesPaid", "cuRentalWithheld", "cuRentalOtherDeductions",
     "cuRentalAdvancePaid", "cuSelfSocialContributionPaid"].all (absentOrZero j))

def wageRentalCharges (g : CanonGlobal) : List Charge :=
  if !wageRentalEligible g then [] else
  let c := g.household
  let a := c.adults.headD {}
  let wageCessPaid := (paidWhole c.raw "cuWageSpecialContributionPaid").getD (CuTax.cessAnnual a.wages)
  let wageWithheld := (paidWhole c.raw "cuWageIncomeTaxWithheld").getD (CuTax.monthlyPerson a).tax
  [charge .pit "Impuesto sobre Ingresos Personales (salario y arrendamiento)"
    (a.wages + c.rentalIncome)
    (fun x => pos (x - CuTax.minimoExento - wageCessPaid))
    (fun b => pos (CuTax.sched.tax Rule.unitDown b - wageWithheld))
    (event := "year wage and rental")
    (statute := "Ley113 arts17(a),(e),18(f),(i),20,22,26(1),38; " ++
      (if g.year == 2026 then "Ley181/2025 art45: 2026 general scale; " else "Ley174/2024 art61: 2025 general scale; ") ++
      "statutory or stated paid wage contribution; ordinary wage withholding already counted; nonbusiness rent with zero omitted deductions and advance quotas; whole-CUP floor convention")]

/-- Ley113 arts.17(a),196–199: stated private cash gift at top-level or household level is separate from trade receipts. -/
def hhPrivateGiftOnly (g : CanonGlobal) : Bool :=
  let hhTs := (TaxKernel.K.«transfers».arr g.household.raw).toList
  privateGiftOnly g &&
  hhTs.length <= 1 && hhTs.all fun j =>
    TaxKernel.K.«kind».str j == "gift" &&
    (paidWhole j "value").isSome &&
    absentOrAllowed j "cuGiftNature" ["", "private"] &&
    absentOrFalse j "cuGiftBusinessConnected" &&
    absentOrAllowed j "assetKind" ["", "cash"] &&
    absentOrAllowed j "currency" ["", "CUP"]

/-- DL92/2024 art.9.1 and Res271/2024 art.12: contribution on the selected base. -/
def ownSocialEligible (g : CanonGlobal) : Bool :=
  let c := g.household
  let a := c.adults.headD {}
  let adult := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Lean.Json.null
  let base := (paidWhole c.raw "cuSelfSocialMonthlyBase").getD (-1)
  let months := (paidWhole c.raw "cuSelfSocialMonths").getD (-1)
  g.entity == .household && (g.year == 2025 || g.year == 2026) && c.adults.length == 1 &&
  a.wages == 0 && a.pension >= 0 && pensionSourceSocial c && base > 0 && months > 0 && months <= 12 &&
  c.dividends == 0 && c.capitalGains == 0 && c.rentalIncome >= 0 && c.charitable == 0 &&
  g.incomes.isEmpty && g.disposals.isEmpty && hhPrivateGiftOnly g &&
  ([g.raw, c.raw, adult].all fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuSelfSocialOtherRegime" &&
    absentOrFalse j "cuSelfSocialTemporaryExempt" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
    absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
    absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    absentOrPaid j "cuSelfSocialMonthlyBase" base && absentOrPaid j "cuSelfSocialMonths" months)

def ownSocialAmount (g : CanonGlobal) : Int :=
  let c := g.household
  let base := (paidWhole c.raw "cuSelfSocialMonthlyBase").getD 0
  let months := (paidWhole c.raw "cuSelfSocialMonths").getD 0
  divR .down (2000 * base * months) 10000

def ownSocialCharges (g : CanonGlobal) : List Charge :=
  if !ownSocialEligible g then [] else
  let c := g.household
  let base := (paidWhole c.raw "cuSelfSocialMonthlyBase").getD 0
  let months := (paidWhole c.raw "cuSelfSocialMonths").getD 0
  [charge .sscSelf "Contribución Especial a la Seguridad Social (trabajo por cuenta propia)"
    (base * months) id (fun x => divR .down (2000 * x) 10000)
    (event := "year self social") (level := .social) (bearer := .entity)
    (statute := "DL92/2024 arts5–7,9,12–13; Res271/2024 art12: 20% selected monthly base; " ++
      (if g.year == 2026 then "Ley181 (2026) art21" else "Ley174 (2025) art21") ++
      "; actual selected base and active months; whole-CUP floor convention")]

def ownSocialUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  let c := g.household
  if ownSocialEligible g then
    (if (paidWhole c.raw "cuSelfEmploymentTaxesPaid").isSome then
      ["5112 household: service tax is not computed from aggregate own-account receipts; monthly service facts required"]
     else [])
  else if c.adults.any (fun a => a.selfEmployment != 0) || (paidWhole c.raw "cuSelfSocialMonthlyBase").isSome then
    ["2300 household self-employment: selected base, active months or affiliation scope not established; not computed"]
  else []

/-- Ley113 arts.20,22,50–52: deduct the stated paid activity and social contributions, consolidating recurring nonbusiness rent when present. -/
def paidSelfEligible (g : CanonGlobal) : Bool :=
  let c := g.household
  let a := c.adults.headD {}
  let adult := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Lean.Json.null
  let servicePaid := (paidWhole c.raw "cuSelfEmploymentTaxesPaid").getD (-1)
  let socialPaid := (paidWhole c.raw "cuSelfSocialContributionPaid").getD (-1)
  ownSocialEligible g && (g.year == 2025 || g.year == 2026) && a.selfEmployment > 0 &&
  (c.interest == 0 || householdSavingsInterest c) &&
  servicePaid >= 0 && servicePaid <= a.selfEmployment && socialPaid > 0 &&
  socialPaid == ownSocialAmount g &&
  (c.pensionContributions == 0 || c.pensionContributions == socialPaid) &&
  ([g.raw, c.raw, adult].all fun j =>
    absentOrFalse j "cuSelfEmploymentPromptPayment" &&
    absentOrFalse j "cuRentalPromptPayment" &&
    absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
    absentOrAllowed j "cuRentalFrequency" ["", "recurring"] &&
    absentOrPaid j "cuSelfEmploymentTaxesPaid" servicePaid &&
    absentOrPaid j "cuSelfSocialContributionPaid" socialPaid &&
    ["cuRentalExpenses", "cuRentalTaxesPaid", "cuRentalWithheld", "cuRentalOtherDeductions", "cuRentalAdvancePaid",
     "cuSelfEmploymentExpenses", "cuSelfEmploymentRentPaid", "cuSelfEmploymentAdvancePaid",
     "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions"].all (absentOrZero j))

def paidSelfCharges (g : CanonGlobal) : List Charge :=
  if !paidSelfEligible g then [] else
  let c := g.household
  let income := (c.adults.headD {}).selfEmployment + c.rentalIncome
  let servicePaid := (paidWhole c.raw "cuSelfEmploymentTaxesPaid").getD 0
  let socialPaid := (paidWhole c.raw "cuSelfSocialContributionPaid").getD 0
  [charge .pit
    (if c.rentalIncome > 0 then "Impuesto sobre Ingresos Personales (trabajo por cuenta propia y arrendamiento)"
     else "Impuesto sobre Ingresos Personales (trabajo por cuenta propia)")
    income
    (fun x => pos (x - CuTax.minimoExento - servicePaid - socialPaid))
    (fun b => (if g.year == 2026 then CuTax.sched else selfSchedule25).tax Rule.unitDown b)
    (event := if c.rentalIncome > 0 then "year self-employment and recurring rental paid deductions" else "year self-employment paid deductions")
    (statute := "Ley113 arts17(a),(e),18(f),(i),20,22,26(1),50–52; " ++
      (if g.year == 2026 then "Ley181 art45: 2026 general scale; " else "Ley181 art49.1: 2025 income; ") ++
      "stated paid activity tax and special contribution; other paid quotas and deductions zero; whole-CUP floor convention")]

def selfUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .household || !(g.household.adults.any fun a => a.selfEmployment != 0) then [] else
  if paidSelfEligible g then
    ["1100 household self-employment: stated paid activity tax and social contribution deducted; other omitted costs and paid quotas assumed zero; legacy PIT line excludes this income"] ++
    (if g.household.rentalIncome > 0 then ["1100 household rental: recurring nonbusiness rent consolidated under Ley 113 art.50; omitted rental deductions assumed zero"] else []) ++
    (if g.transfers.isEmpty && (TaxKernel.K.«transfers».arr g.household.raw).isEmpty then [] else ["1100 household self-employment: stated private gift excluded from trade receipts; gift liability is separate and may be uncomputed"]) ++
    (if g.year == 2026 then ["1100 household self-employment: 2026 general scale in force; later settlement-year legislation may change this amount"] else [])
  else if wageTradeEligible g then
    ["1100 household wage and self-employment: annual charge credits the statutory or explicitly retained wage tax already counted; other omitted deductible expenses and paid quotas assumed zero; service tax not separately computed here; legacy PIT line excludes trade"] ++
    (if g.year == 2026 then ["1100 household self-employment: 2026 general scale in force; later settlement-year legislation may change this amount"] else [])
  else if distinctTradeRental g then
    ["1100 household self-employment: separate recipient charge assumes omitted deductible costs, taxes paid and advance quotas are zero; legacy PIT line excludes this income"] ++
    (if g.year == 2026 then ["1100 household self-employment: 2026 general scale in force; later settlement-year legislation may change this amount"] else [])
  else if twoSelfEligible g then
    ["1100 household self-employment: two separate charges assume omitted deductible costs, taxes paid and advance quotas are zero; legacy PIT line excludes these incomes"] ++
    (if g.transfers.isEmpty then [] else ["1100 household self-employment: stated private gift excluded from trade receipts; gift liability is separate and may be uncomputed"]) ++
    (if g.year == 2026 then ["1100 household self-employment: 2026 general scale in force; later settlement-year legislation may change this amount"] else [])
  else match selfIssue g with
  | some why => [s!"1100 household self-employment: {why}; not computed"]
  | none => ["1100 household self-employment: separate global charge assumes omitted deductible expenses, taxes, rental payments, advance quotas, withholding and early-payment relief are zero; legacy PIT line excludes this income"] ++
    (if g.year == 2026 then ["1100 household self-employment: 2026 general scale in force; later settlement-year legislation may change this amount"] else [])

/-- Ley113 arts.17(f),19,20,21,22,26(1),41,42,48: ordinary sale of rights or shares.
Unrelated negative trade or rental results are not deductible costs of disposing of rights. -/
def ordinaryRightsGain (g : CanonGlobal) : Option Int :=
  let c := g.household
  let a := c.adults.headD {}
  let adult := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Lean.Json.null
  let otherAdult := ((TaxKernel.K.«adults».arr c.raw)[1]?).getD Lean.Json.null
  let j := ((TaxKernel.K.«disposals».arr g.raw)[0]?).getD Lean.Json.null
  let hhDisps := TaxKernel.K.«disposals».arr c.raw
  let hj := (hhDisps[0]?).getD Lean.Json.null
  -- Ley113 arts.16,19: the extra adult has no taxable income; the sale is attributed.
  let ownerScope := c.adults.length == 1 ||
    (c.adults.length == 2 && c.capitalGains == 0 &&
      ((g.disposals.length == 1 && paidWhole j "person" == some 0) ||
       (g.disposals.isEmpty && hhDisps.size == 1 && paidWhole hj "person" == some 0)) &&
      -- Ley 113 art. 18 (f): a pension stated as a social-security pension is not taxed, so it does not change
      -- the charge on the attributed sale; any other pension keeps the household outside this scope.
      c.adults.zipIdx.all (fun (x, n) => x.wages == 0 && x.selfEmployment == 0 &&
        (x.pension == 0 || c.str? "cuPensionSource" == some "socialSecurity" ||
          strField (((TaxKernel.K.«adults».arr c.raw)[n]?).getD Lean.Json.null) "cuPensionSource" == "socialSecurity")))
  if !(g.entity == .household && (g.year == 2025 || g.year == 2026) &&
      ownerScope && a.wages == 0 && a.selfEmployment <= 0 && a.pension >= 0 &&
      (a.pension == 0 || c.str? "cuPensionSource" == some "socialSecurity" || TaxKernel.K.«cuPensionSource».str adult == "socialSecurity") &&
      -- Ley113 art.18(i): only classified Cuban-bank savings interest is exempt.
      (c.interest == 0 || householdSavingsInterest c) && c.dividends == 0 && c.rentalIncome <= 0 && c.charitable == 0 &&
      c.pensionContributions == 0 && g.incomes.isEmpty && g.transfers.isEmpty &&
      ([g.raw, c.raw, adult, j, hj] ++ (if c.adults.length == 2 then [otherAdult] else [])).all (fun x =>
        absentOrFalse x "nonResident" && absentOrFalse x "cuCapitalGainSpecialTreatment" &&
        absentOrFalse x "cuCapitalGainPromptPayment" &&
        absentOrFalse x "cuSelfEmploymentLossFullyDeductible" &&
        absentOrAllowed x "cuResidence" ["", "permanentResident"] &&
        absentOrAllowed x "cuCapitalGainNature" ["", "ordinaryRights"] &&
        absentOrAllowed x "cuRentalActivity" ["", "nonbusiness"] &&
        absentOrAllowed x "cuPensionSource" ["", "socialSecurity"] &&
        absentOrTrue x "cuCapitalGainTaxableNet" &&
        absentOrAllowed x "currency" ["", "CUP"] &&
        ["cuCapitalGainTaxesPaid", "cuCapitalGainWithheld", "foreignTaxPaid", "cuCapitalGainOtherDeductions", "cuCapitalGainAdvancePaid"].all (absentOrZero x))) then none
  else match g.disposals with
  | [] =>
    if c.capitalGains > 0 && hhDisps.isEmpty then some c.capitalGains
    else if c.capitalGains == 0 && hhDisps.size == 1 then
      let hk := TaxKernel.K.«kind».str hj
      let hProc := TaxKernel.K.«proceeds».int hj
      let hCost := TaxKernel.K.«cost».int hj
      let hCosts := TaxKernel.K.«costs».int hj
      let hGain := match hj.getObjVal? TaxKernel.K.«gain».name with
        | .error _ => hProc - hCost - hCosts
        | _ => TaxKernel.K.«gain».int hj
      if ["listedShares", "unlistedShares", "shares"].contains hk &&
         VehicleSales.wholeCount hj "person" (some 0) == some 0 &&
         VehicleSales.validDate g hj && hProc > 0 && hCost >= 0 &&
         hCost <= hProc && hCosts == 0 && hGain == hProc - hCost && hGain > 0 then some hGain else none
    else none
  | [d] =>
    if c.capitalGains == 0 && hhDisps.isEmpty &&
       (d.kind.isShares || TaxKernel.K.«kind».str j == "shares") && d.person == 0 &&
       VehicleSales.wholeCount j "person" (some 0) == some 0 &&
       VehicleSales.validDate g j && d.proceeds > 0 && d.cost >= 0 &&
       d.cost <= d.proceeds && d.costs == 0 && d.gain > 0 then some d.gain else none
  | _ => none

def ordinaryRightsCharges (g : CanonGlobal) : List Charge :=
  match ordinaryRightsGain g with
  | none => []
  | some amount =>
    [charge .pit "Impuesto sobre Ingresos Personales (venta de derechos)" amount
      (fun x => pos (x - CuTax.minimoExento)) (fun b => CuTax.sched.tax Rule.unitDown b)
      (event := "year ordinary rights sale")
      (statute := "Ley113 arts17(f),19,20,21,22,26(1),41,42,48; " ++
        (if g.year == 2026 then "Ley181 (2026) art45" else "Ley174 (2025) art61") ++
        "; ordinary rights or shares sale, allowable net gain; whole-CUP floor convention")]

/-- Ley113 arts.17(a),(e),(f),20,22,26(1),49–52: sole resident own-account worker declaring
additional art.17 ordinary rights-sale gain (and any nonbusiness rental result) on one annual return. -/
def selfRightsEligible (g : CanonGlobal) : Bool :=
  let c := g.household
  let adult := ((TaxKernel.K.«adults».arr c.raw)[0]?).getD Lean.Json.null
  g.entity == .household && (g.year == 2025 || g.year == 2026) && c.adults.length == 1 &&
  selfIncome g > 0 && c.capitalGains > 0 && c.rentalIncome <= 0 &&
  selfIncome g + c.capitalGains + c.rentalIncome > 0 &&
  c.adults.all (fun a => a.wages == 0 && a.pension >= 0) &&
  pensionSourceSocial c &&
  (c.interest == 0 || householdSavingsInterest c) && c.dividends == 0 &&
  c.charitable == 0 && c.pensionContributions == 0 &&
  g.incomes.isEmpty && g.disposals.isEmpty && (TaxKernel.K.«disposals».arr c.raw).isEmpty && g.transfers.isEmpty &&
  ([g.raw, c.raw, adult].all fun j =>
    absentOrFalse j "nonResident" && absentOrFalse j "cuSelfEmploymentPromptPayment" &&
    absentOrFalse j "cuRentalPromptPayment" && absentOrFalse j "cuCapitalGainSpecialTreatment" &&
    absentOrFalse j "cuCapitalGainPromptPayment" &&
    absentOrAllowed j "cuResidence" ["", "permanentResident"] &&
    absentOrAllowed j "cuSelfEmploymentRegime" ["", "ordinary"] &&
    absentOrAllowed j "cuRentalActivity" ["", "nonbusiness"] &&
    absentOrAllowed j "cuCapitalGainNature" ["", "ordinaryRights"] &&
    absentOrAllowed j "cuPensionSource" ["", "socialSecurity"] &&
    absentOrTrue j "cuCapitalGainTaxableNet" &&
    absentOrAllowed j "currency" ["", "CUP"] &&
    ["cuRentalExpenses", "cuRentalTaxesPaid", "cuRentalWithheld", "cuRentalOtherDeductions", "cuRentalAdvancePaid",
     "cuSelfEmploymentExpenses", "cuSelfEmploymentTaxesPaid", "cuSelfEmploymentRentPaid",
     "cuSelfEmploymentAdvancePaid", "cuSelfEmploymentWithheld", "cuSelfEmploymentOtherDeductions", "cuSelfSocialContributionPaid",
     "cuCapitalGainTaxesPaid", "cuCapitalGainWithheld", "foreignTaxPaid", "cuCapitalGainOtherDeductions", "cuCapitalGainAdvancePaid"].all (absentOrZero j))

def selfRightsCharges (g : CanonGlobal) : List Charge :=
  if !selfRightsEligible g then [] else
  [charge .pit "Impuesto sobre Ingresos Personales (trabajo por cuenta propia y venta de derechos)"
    (selfIncome g + g.household.capitalGains + g.household.rentalIncome)
    (fun x => pos (x - CuTax.minimoExento))
    (fun b => (if g.year == 2026 then CuTax.sched else selfSchedule25).tax Rule.unitDown b)
    (event := "year self-employment and ordinary rights sale")
    (statute := "Ley113 arts17(a),(e),(f),18(f),(i),20,22,26(1),49–52; " ++
      (if g.year == 2026 then "Ley181 art45: 2026 general scale; " else "Ley181 art49.1: 2025 income; ") ++
      "one resident, consolidated art.50 annual return with ordinary rights sale and nonbusiness rental result; other deductions and paid quotas zero; whole-CUP floor convention")]

def ordinaryRightsUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .household || selfRightsEligible g then [] else
  if (ordinaryRightsGain g).isSome then
    ["1100 household rights sale: asserted net amount and deductible acquisition cost accepted; omitted other deductions, advance payments, withholding, foreign tax credits and early-payment relief assumed zero; legacy PIT line excludes this income"]
  else if g.household.capitalGains != 0 then
    ["1100 household capital gain: ordinary rights classification or allowable net amount and scope not established; not computed"]
  else []

/-- Compatibility family identity; scoped sales/prizes, bank savings and personal income. -/
def capF : Family :=
  { name := "1100 capital income and gains stacked on the 1.x model", covers := [.sscSelf],
    run := fun _ g _ => VehicleSales.charges g ++ CashPrizes.charges g ++ BankSavings.charges g ++ rentalCharges g ++ selfCharges g ++ mixedCharges g ++ lossMixedCharges g ++ twoSelfCharges g ++ distinctTradeCharges g ++ wageTradeCharges g ++ wageRentalCharges g ++ ownSocialCharges g ++ paidSelfCharges g ++ ordinaryRightsCharges g ++ selfRightsCharges g ++ dividendCharges g }

def families : List Family := [capF]
def absent : List Absent := []
def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  (g.incomes.zipIdx.flatMap fun (i, n) =>
    if CashPrizes.isCashPrize i (CashPrizes.rawIncome g n) then CashPrizes.unsupportedIncome g i n
    else if BankSavings.candidate i (BankSavings.rawIncome g n) then BankSavings.unsupportedIncome g i n
    else if isHandledTypedDividend g i n then []
    else if i.amount == 0 && i.withheld == 0 then []
    else [s!"1100 income {n + 1} ({i.kind.name}): additional personal-income treatment not modelled; no tax amount computed"])
  ++ (g.disposals.zipIdx.flatMap fun (d, n) =>
    if d.kind == .vehicle then VehicleSales.unsupportedDisposal g d n
    else if (ordinaryRightsGain g).isSome then []
    else if d.proceeds == 0 && d.cost == 0 && d.costs == 0 then []
    else [s!"1100 disposal {n + 1}: personal-income treatment of proceeds/gain/loss not modelled; no tax amount computed"])
  ++ (if mixedEligible g then
        ["1100 household self-employment and rental: assumes omitted deductible costs, taxes paid and advance quotas are zero; legacy PIT line excludes these incomes"] ++
        (if g.year == 2026 then ["1100 household self-employment: 2026 general scale in force; later settlement-year legislation may change this amount"] else [])
      else if lossMixedEligible g then
        ["1100 household self-employment and rental: stated fully allowable net trade loss aggregated with recurring rent; other paid deductions and advance quotas assumed zero; legacy PIT line excludes these incomes"] ++
        (if g.year == 2026 then ["1100 household self-employment: 2026 general scale in force; later settlement-year legislation may change this amount"] else [])
      else if selfRightsEligible g then
        ["1100 household self-employment and rights sale: consolidated art.50 annual return with ordinary rights sale and nonbusiness rental result; other omitted deductions and paid quotas assumed zero; legacy PIT line excludes these incomes"] ++
        (if g.year == 2026 then ["1100 household self-employment: 2026 general scale in force; later settlement-year legislation may change this amount"] else [])
      else if wageRentalEligible g then
        ["1100 household wage and rental: annual general scale applied to combined wages and nonbusiness rent; statutory or stated wage CESS deducted and monthly wage withholding already counted in legacy PIT line; omitted rental deductions and advance quotas assumed zero"]
      else if paidSelfEligible g && g.household.rentalIncome > 0 then
        selfUnsupported g
      else rentalUnsupported g ++ selfUnsupported g)
  ++ ownSocialUnsupported g
  ++ ordinaryRightsUnsupported g
  -- Ley113 art.26(2) (DL 93/2024): scalar dividends computed by dividendCharges when in scope.
  ++ dividendUnsupported g
  -- Ley113 art.18(i): non-exempt or unclassified scalar interest is not covered by the computed families.
  ++ (if g.household.interest != 0 && !householdSavingsInterest g.household then
        ["1100 household interest: bank-savings exemption under Ley 113 art.18(i) not established; personal-income liability on interest not computed; zero is not an exemption"]
      else [])
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

example (args : List String) (c : HouseholdLine) : capF.run args (CanonGlobal.ofCanon c) [] = rentalCharges (CanonGlobal.ofCanon c) ++ selfCharges (CanonGlobal.ofCanon c) ++ mixedCharges (CanonGlobal.ofCanon c) ++ lossMixedCharges (CanonGlobal.ofCanon c) ++ twoSelfCharges (CanonGlobal.ofCanon c) ++ distinctTradeCharges (CanonGlobal.ofCanon c) ++ wageTradeCharges (CanonGlobal.ofCanon c) ++ wageRentalCharges (CanonGlobal.ofCanon c) ++ ownSocialCharges (CanonGlobal.ofCanon c) ++ paidSelfCharges (CanonGlobal.ofCanon c) ++ ordinaryRightsCharges (CanonGlobal.ofCanon c) ++ selfRightsCharges (CanonGlobal.ofCanon c) ++ dividendCharges (CanonGlobal.ofCanon c) := rfl

end CuGlobal.Capital
