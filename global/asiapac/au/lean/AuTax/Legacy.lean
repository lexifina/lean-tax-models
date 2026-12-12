import Lean.Data.Json
import AuTax.Household
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# `autax`: canonical households in, contract outputs out (JSON Lines)

    autax [--es] [--income-support] [--oecd = both] [households.jsonl]     (stdin when no file is given)

Input: `cmp/shared/CONTRACT.md`. `year` 2025 (default) = income year 2024-25; 2026 = 2025-26.
Household investment, rental, gift and pension-contribution totals are split equally between the adults (each
spouse is taxed on their own share; Australia has no joint return). Optional extras, per adult: `interest`,
`dividends`, `capitalGains`, `rentalIncome`, `charitable`, `superContrib` (added to that adult's share),
`salarySacrifice` (bool: `superContrib` comes out of the wage package), `privateHospitalCover` (bool, default true:
no Medicare levy surcharge), `helpDebt` (bool). Household: `energySupplement` (bool; `--es` sets it for all).
-/

open Lean AuTax

def numToInt (n : JsonNumber) : Int :=
  let d : Int := (10 : Int) ^ n.exponent
  (2 * n.mantissa + d) / (2 * d)

def getI (j : Json) (k : String) (d : Int := 0) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) => numToInt n
  | _ => d

/-- Declared statement credit in AUD, preserving cents (ITAA1997 s.207-20). -/
def getCreditC (j : Json) : Option Int :=
  match j.getObjVal? TaxKernel.K.«frankingCredit».name with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    some ((2 * n.mantissa * 100 + d) / (2 * d))
  | _ => none

def getB (j : Json) (k : String) (d : Bool := false) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => d

def getS (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.str s) => s
  | .ok v => v.compress
  | _ => ""

def getArr (j : Json) (k : String) : Array Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a
  | _ => #[]

/-- FBTAA1986 s.5E(3)(a): only meals "not provided under a salary packaging arrangement"
are excluded. s.135P(1): annual individual amount "more than $2,000"; (2): divide by
"1 - Rate of tax". FBTAct s.6: "47%", hence gross-up 100/53 in both 2025 and 2026.
The existing mealEntertainment input is the salary-packaged annual employee share.
Derive only an ordinary employer's sole meal component; declared totals take priority.
Held official PDF vol.2 C2024C00607 pp.35-36; source/hash in ownaub/report.md. -/
def mealReportableC (h a : Json) : Option Int :=
  let year := TaxKernel.K.«year».int h 2025
  let meal := pos (TaxKernel.K.«mealEntertainment».int a)
  let ordinary := getS a "employerKind" == "" || getS a "employerKind" == "other"
  let declared := match a.getObjVal? TaxKernel.K.«reportableFringeBenefitsTotal».name with
    | .ok (.num _) => true
    | _ => false
  if (year == 2025 || year == 2026) && !declared && ordinary && meal > 2000 &&
      TaxKernel.K.«packagedBenefits».int a == 0 && TaxKernel.K.«carBaseValue».int a == 0 &&
      TaxKernel.K.«companyCarListPrice».int a == 0 && TaxKernel.K.«employerHousingValue».int a == 0 &&
      TaxKernel.K.«lafhaAllowance».int a == 0 then
    some (meal * 10000 / 53)
  else none

/-- FBTAA1986 s.135P(1)-(2): individual amount "more than $2,000" for the
FBT year ending 31 March in the income year, divided by "1 - Rate of tax".
FBTAct s.6: "47%"; MLS-Fringe Benefits Act1999 s.12(2),(5): "1% of that total",
plus "0.5 of a percentage point" for tier3, in FY2024-25 and FY2025-26.
Infer only a resident employee's sole ordinary employer non-excluded housing
benefit: employerHousingValue is the final annual non-remote taxable value.
Mixed/special-employer benefits require the declared total, including zero.
Official versions, hashes and conditions: ownaub/report.md X-e49713ee. -/
def housingReportableC (h a : Json) : Option Int :=
  let year := TaxKernel.K.«year».int h 2025
  let housing := pos (TaxKernel.K.«employerHousingValue».int a)
  let ordinary := getS a "employerKind" == "" || getS a "employerKind" == "other"
  let resident := getB a "taxResident" true || getB a "residentDuringIncomeYear"
  let declared := match a.getObjVal? TaxKernel.K.«reportableFringeBenefitsTotal».name with
    | .ok (.num _) => true
    | _ => false
  let mixed := ["packagedBenefits", "mealEntertainment", "companyCarListPrice", "carBaseValue", "lafhaAllowance"].any
    (fun k => getI a k != 0)
  if (year == 2025 || year == 2026) && !declared && ordinary && resident &&
      !mixed && housing > 2000 then some (housing * 10000 / 53)
  else none

/-- Equal split of a household total over `n` adults: the first gets the remainder. -/
def share (total : Int) (n : Nat) (k : Nat) : Int :=
  if n ≤ 1 then total else
  let each := total / n
  if k = 0 then total - each * (n - 1) else each

def parseHousehold (j : Json) (es : Bool) (incomeSupportFlag : Bool := false) : Household :=
  let ads := (getArr j "adults").toList
  let n := ads.length
  let persons := ((List.range n).zip ads).map fun (k, a) =>
    { age := (TaxKernel.K.«age».nat a 40), wages := TaxKernel.K.«wages».int a, selfEmployment := TaxKernel.K.«selfEmployment».int a,
      -- ITAA1936s23L(1)/FBTAA1986s30: declared qualified allowance already in residentwages.
      -- lafhaEligible concerns employer valuation, not employee assessability; bothyears.
      includedLivingAwayAllowance := if (TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026) &&
          getB a "taxResident" true && getB a "lafhaIncludedInWages" then
        min (pos (TaxKernel.K.«wages».int a)) (pos (TaxKernel.K.«lafhaAllowance».int a)) else 0,
      pension := TaxKernel.K.«pension».int a,
      -- ITAA 1997 s. 301-10: taxed-element super pension at age >= 60 is NANE; default true for 2025/2026 (explicit false opts out).
      taxedAccountBasedPension := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        getB a "taxedAccountBasedPension" true else getB a "taxedAccountBasedPension",
      -- MLA 1986 ss. 3(1)(a), 7(1); ITAA 1936 s. 160AAAA(1)-(3); SSA 1991 s. 23(5A)-(5D): default true for resident age >= 67 in 2025/2026 (explicit false opts out).
      seniorRebateEntitled := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        getB a "seniorRebateEntitled" ((TaxKernel.K.«age».nat a 40) ≥ 67 && getB a "taxResident" true)
        else getB a "seniorRebateEntitled",
      -- ITAA1936s102AC/ITRA1986s13: qualified resident prescribedperson, bothkeys.
      prescribedMinor := (TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026) &&
        getB a "taxResident" true && getB a "prescribedMinor",
      minorOrdinaryAssessment := getB a "minorOrdinaryAssessment",
      -- ITAA1936s102AD: declared net eligible annual component, not additional income.
      minorEligibleTaxableIncome := pos (TaxKernel.K.«eligibleTaxableIncome».int a),
      -- ITAA1997s61-110(1)(a): "Australian resident at any time during the income year".
      -- An affirmative annual/payment-time residence establishes that condition;
      -- full-year nonresidence needs an explicit anytime declaration for a different period.
      residentDuringIncomeYear := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        getB a "taxResident" true || getB a "residentDuringIncomeYear" || getB a "frankingResidentAtPayment"
        else true,
      -- ITAA1997ss207-70/207-75: direct distribution residency at payment, years2025/2026.
      frankingResidentAtPayment := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        getB a "frankingResidentAtPayment" (getB a "taxResident" true) else true,
      -- ITAA1997s207-75(2): qualified attributable Australian permanent-establishment distribution.
      frankingAustralianPermanentEstablishment := (TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026) &&
        getB a "frankingAustralianPermanentEstablishment",
      -- ITAA 1997 Subdiv 328-F, ss. 328-355, 328-357 (< $5M), 328-360 (16%, cap $1,000), 328-365: default from selfEmployment (< $5M) for 2025/2026 (explicit 0 opts out).
      netSmallBusinessIncome := match a.getObjVal? TaxKernel.K.«netSmallBusinessIncome».name with
        | .ok (.num _) => some (TaxKernel.K.«netSmallBusinessIncome».int a)
        | _ =>
          if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
            let se := TaxKernel.K.«selfEmployment».int a
            if se > 0 && se < 5000000 then some se else none
          else none,
      adjustedFringeBenefitsTotal := TaxKernel.K.«adjustedFringeBenefitsTotal».int a,
      exemptForeignIncome := share (TaxKernel.K.«exemptForeignIncome».int j) n k + TaxKernel.K.«exemptForeignIncome».int a,
      targetForeignIncome := share (TaxKernel.K.«targetForeignIncome».int j) n k + TaxKernel.K.«targetForeignIncome».int a,
      deductibleChildMaintenance := share (TaxKernel.K.«deductibleChildMaintenance».int j) n k + TaxKernel.K.«deductibleChildMaintenance».int a,
      interest := share (TaxKernel.K.«interest».int j) n k + TaxKernel.K.«interest».int a,
      dividends := share (TaxKernel.K.«dividends».int j) n k + TaxKernel.K.«dividends».int a,
      -- ITAA1936s128B(3)(ga)(i)/128D: qualified cash amount already in dividends;
      -- household amount follows the same ownership split. BothFY2024-25/FY2025-26.
      nonResidentFrankedDividendCash := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        share (pos (TaxKernel.K.«nonResidentFrankedDividendCash».int j)) n k + pos (TaxKernel.K.«nonResidentFrankedDividendCash».int a) else 0,
      -- s.207-20 actual eligible distribution credit; household credit follows declared equal ownership.
      declaredFrankingCredit := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        if (getCreditC a).isSome || (getCreditC j).isSome then
          some ((getCreditC a).getD 0 + share ((getCreditC j).getD 0) n k) else none
        else none,
      capitalGains := share (TaxKernel.K.«capitalGains».int j) n k + TaxKernel.K.«capitalGains».int a,
      rental := share (TaxKernel.K.«rentalIncome».int j) n k + TaxKernel.K.«rentalIncome».int a,
      -- ITAA1997s8-1(1)(a)/s6-5(2): shared costs follow the same declared equal
      -- beneficial ownership as household interest; an adult amount is that adult's separate cost.
      -- FY2024-25/FY2025-26; qualified amount excludes private/capital/exempt-income portions.
      investmentLoanDeduction := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        share (pos (TaxKernel.K.«investmentLoanInterest».int j)) n k + pos (TaxKernel.K.«investmentLoanInterest».int a) else 0,
      -- ITAA1997s995-1(a): declared complete annual financial deduction excess.
      -- Household amount follows the same equal-owner convention as other investment amounts.
      financialInvestmentLoss := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        share (pos (TaxKernel.K.«financialInvestmentLoss».int j)) n k + pos (TaxKernel.K.«financialInvestmentLoss».int a) else 0,
      gifts := share (TaxKernel.K.«charitable».int j) n k + TaxKernel.K.«charitable».int a,
      superContrib := share (TaxKernel.K.«pensionContributions».int j) n k + TaxKernel.K.«superContrib».int a,
      -- ITAA1997s295-160 item1: declared ordinary employer amount additional to cash wages.
      employerSuperContrib := if TaxKernel.K.«year».int j 2025 = 2025 || TaxKernel.K.«year».int j 2025 = 2026 then
        pos (TaxKernel.K.«employerSuperContrib».int a) else 0,
      sacrifice := getB a "salarySacrifice", privateCover := getB a "privateHospitalCover" true,
      privateCoverDeclared := match a.getObjVal? TaxKernel.K.«privateHospitalCover».name with
        | .ok (.bool _) => true
        | _ => false,
      medicarePrescribedPerson := getB a "medicarePrescribedPerson",
      reportableFringeBenefitsTotal := TaxKernel.K.«reportableFringeBenefitsTotal».int a,
      reportableFringeBenefitsC := match housingReportableC j a with
        | some total => some total
        | none => mealReportableC j a,
      helpDebt := getB a "helpDebt", frankingRate := TaxKernel.K.«frankingRate».int a (TaxKernel.K.«frankingRate».int j 3000) : Person }
  { id := getS j "id", year := (TaxKernel.K.«year».nat j 2025), persons := persons, married := getB j "married",
    children := (getArr j "children").toList.map fun c => (TaxKernel.K.«age».nat c 0),
    energySupplement := es || getB j "energySupplement",
    incomeSupport := incomeSupportFlag || getB j "incomeSupport",
    cohabiting := getB j "cohabiting" || getB j "deFacto" }

def money (c : Int) : Json := Json.num { mantissa := c, exponent := 2 }

def personJson (x : Person) (r : PersonResult) : Json := Json.mkObj [
  ("age", Json.num (JsonNumber.fromNat x.age)),
  ("privateHospitalCover", Json.bool x.privateCover),
  ("privateHospitalCoverDeclared", Json.bool x.privateCoverDeclared),
  ("taxableIncome", money r.taxable), ("frankingCredit", money r.frankingCredit),
  ("taxOnTaxableIncome", money r.basicTax), ("lowIncomeTaxOffset", money r.lito),
  ("seniorTaxOffset", money r.seniorOffset),
  ("smallBusinessTaxOffset", money r.smallBusinessOffset),
  ("incomeTaxAfterOffsets", money r.incomeTax), ("medicareLevy", money r.levy),
  ("medicareLevySurcharge", money r.surcharge), ("division293", money r.div293),
  ("superContributionsTax", money r.contribTax), ("helpRepayment", money r.help),
  ("helpRepaymentIncome", money r.repaymentIncome),
  ("adjustedTaxableIncome", money r.broadIncome)]

def unsupportedFor (h : Household) : List String :=
  (if h.persons.any (fun x => x.netSmallBusinessIncome.isSome &&
      (h.year < 2025 || h.year > 2026 || x.age < 18)) then
    ["declared small-business income offset not calculated for this year or prescribed minor; eligibility and net valuation require separate rules"] else []) ++
  (if h.persons.any (fun p => p.age ≥ 67 && !p.seniorRebateEntitled) then
    ["senior rebate entitlement not declared; age alone does not establish ITAA1936 s.160AAAA conditions"] else []) ++
  (if h.persons.any (·.seniorRebateEntitled) && (h.year < 2025 || h.year > 2026) then
    ["senior rebate and levy thresholds for this income year not read"] else []) ++
  (if coupled h && h.persons.any (·.seniorRebateEntitled) then
    ["senior rebate illness separation, changing marital status and exempt government pension treatment not modelled"] else []) ++
  (if h.children.any (fun a => a ≥ 16 && a ≤ 19) then ["children 16-19 assumed full-time secondary students"] else []) ++
  (if h.persons.any (fun x => pos x.superContrib + pos x.employerSuperContrib > (paramsFor h.year).concessionalCap) then
    ["excess concessional contributions (Div 291) personal assessment not modelled; ordinary fund tax includes all declared qualifying contributions"] else []) ++
  (if h.persons.any (fun p => p.pension > 0 && !p.taxedAccountBasedPension) then
    ["pension assessed as ordinary income; a qualifying taxed-fund account-based pension can be declared with taxedAccountBasedPension"] else []) ++
  (if h.persons.any (fun p => reportableFringeC p > 0) then
    ["declared reported fringe total used for MLS/HELP; family-benefit income uses separately declared adjusted total"] else []) ++
  (if h.persons.any (fun p => reportableFringeC p > 0 && p.adjustedFringeBenefitsTotal = 0) then
    ["family-benefit adjusted fringe total not supplied; family-benefit income may be incomplete"] else []) ++
  (if (h.year < 2025 || h.year > 2026) && h.persons.any (fun p => p.adjustedFringeBenefitsTotal > 0) then
    ["adjusted fringe-benefit family-income component for this income year not read"] else []) ++
  (if (h.year < 2025 || h.year > 2026) && h.persons.any (fun p => reportableFringeC p > 0) then
    ["reported fringe-benefit surcharge thresholds for this income year not read"] else []) ++
  (if (h.year < 2025 || h.year > 2026) && h.persons.any (·.medicarePrescribedPerson) then
    ["whole-year prescribed-person exemption for this income year not read"] else []) ++
  (if (h.year < 2025 || h.year > 2026) && h.persons.any (fun p =>
    p.exemptForeignIncome != 0 || p.targetForeignIncome != 0 || p.deductibleChildMaintenance != 0) then
    ["declared foreign-income and child-maintenance income-test components for this year not read"] else []) ++
  -- FAAct1999 Sch3cl5(1)(b),(2): family foreign-income amount has its own valuation declaration.
  (if (h.year = 2025 || h.year = 2026) && h.persons.any (fun p =>
    p.exemptForeignIncome > 0 && p.targetForeignIncome = 0) then
    ["exempt foreign employment income declared without family-benefit target foreign income valuation; family-benefit income may be incomplete"] else []) ++
  (if h.year < 2025 && h.persons.any (·.helpDebt) then ["HELP repayment bands of 2024-25 used for an earlier income year"] else []) ++
  (if h.year < 2022 then [s!"income year ending {h.year} not modelled: 2021-22 parameters used"] else [])

def outputJson (h : Household) (r : Result) : Json :=
  let p := paramsFor h.year
  Json.mkObj [
    ("id", Json.str h.id), ("country", Json.str "AU"), ("currency", Json.str "AUD"),
    ("incomeTax", money r.incomeTax),
    ("surtaxes", Json.mkObj ([("medicareLevy", money r.medicareLevy)] ++
      (if r.mls ≠ 0 then [("medicareLevySurcharge", money r.mls)] else []) ++
      (if r.div293 ≠ 0 then [("division293", money r.div293)] else []) ++
      (if r.contribTax ≠ 0 then [("superContributionsTax", money r.contribTax)] else []))),
    ("localIncomeTax", money 0),
    ("employeeSocial", money 0),
    ("benefits", money r.benefits),
    ("detail", Json.mkObj [
      ("incomeYear", Json.str p.label),
      ("incomeTaxIs", Json.str "ITAA 1997 s. 4-10: ITRA Sch 7 tax less non-refundable LITO and declared senior rebate, then refundable franking credits (s. 67-25)"),
      ("employeeSocialIs", Json.str "none: Australia has no employee social security contributions (superannuation guarantee is an employer contribution)"),
      ("ftbPartA", money r.ftb.partA), ("ftbPartB", money r.ftb.partB), ("ftbMethod", Json.str r.ftb.method),
      ("familyAdjustedTaxableIncome", money r.ftb.ati),
      ("energySupplement", Json.bool h.energySupplement),
      ("helpRepayment", money r.help),
      ("parentingPaymentSingle", money r.pps.payment), ("telephoneAllowance", money r.pps.telephone),
      ("persons", Json.arr ((h.persons.zip r.persons).map fun (x, pr) => personJson x pr).toArray)]),
    ("unsupported", Json.arr ((unsupportedFor h).map Json.str).toArray)]

partial def loop (es isup : Bool) (inp : IO.FS.Stream) (out : IO.FS.Stream) : IO Unit := do
  let line ← inp.getLine
  if line.isEmpty then return
  let s := line.trimAscii.toString
  if s.isEmpty then loop es isup inp out else
  match Json.parse s with
  | .ok j =>
    let h := parseHousehold j es isup
    out.putStrLn (outputJson h (compute h)).compress
  | .error e => out.putStrLn (Json.mkObj [("error", Json.str e), ("input", Json.str s)]).compress
  loop es isup inp out

def legacyMain (args : List String) : IO Unit := do
  let es := args.contains "--es" || args.contains "--oecd"
  let isup := args.contains "--income-support" || args.contains "--oecd"
  match args.filter (fun a => !a.startsWith "--") with
  | [f] =>
    let h ← IO.FS.Handle.mk f .read
    loop es isup (IO.FS.Stream.ofHandle h) (← IO.getStdout)
  | _ => loop es isup (← IO.getStdin) (← IO.getStdout)
