import CaGlobal.Model
import TaxKernel.Global2

/-!
Canada, federal employer CPP/EI, Ontario employment: 2022, 2023, 2024.
official source identities/quotes/conditions in
global/household/nc1/CA_EMPLOYER_HISTORY/law_manifest.json.
Justice Laws C-8 dated versions 20200301,20230505,20230622,20240620,20241217
span the complete historical years; E-5.6 versions 20210926,20220609,
20220623,20220925,20221218,20230622,20240620 do likewise. URLs:
https://laws-lois.justice.gc.ca/eng/acts/C-8/20200301/P1TT3xt3.html
https://laws-lois.justice.gc.ca/eng/acts/E-5.6/20210926/P1TT3xt3.html
C-8 s9(1)/(1.1): "Every employer shall ... contribution rate for employers
for the year ... lesser of ... contributory salary and wages ... minus ...
basic exemption ... maximum contributory earnings"; s9(1.2): "For 2024
and each subsequent year ... exceeds ... maximum pensionable earnings".
C-8 s16: maximum contributory earnings = pensionable maximum minus basic
exemption; s20(2): "For each year after 1997 ... $3,500".
E-5.6 s68: "Subject to sections 69 and 70 ... 1.4 times the employees'
premiums ... required to deduct under subsection 82(1)". s70 attributes
late-paid earnings to the payment year. No reduced-premium plan is in scope.

CRA annual CPP publication, modified2026-11-09, SHA256
cff0504783bde3dfa8c30aecef9afaf43e27d07c8eabd5b53410abf44a90ec2c:
https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/payroll/payroll-deductions-contributions/canada-pension-plan-cpp/cpp-contribution-rates-maximums-exemptions.html
Headers "Maximum annual pensionable earnings", "Basic exemption amount",
"Employee and employer contribution rate (%)"; "Annually (1) $3,500".
Original annual rows: "2022 $64,900 $3,500 $61,400 5.70";
"2023 $66,600 $3,500 $63,100 5.95";
"2024 $68,500 $3,500 $65,000 5.95".
CRA CPP2 publication, modified2026-11-09, SHA256
04b234acb97f27436cc580de452373cf853a41ced6efce5696491e1dc6481206:
https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/payroll/calculating-deductions/making-deductions/second-additional-cpp-contribution-rates-maximums.html
"Beginning January 1, 2024"; "Additional maximum annual pensionable
earnings", "Employee and employer contribution rate (%)": "2024 $73,200 4%".
CRA EI publication, modified2025-09-16, SHA256
ee8e7a9afd1bb6b46f5f54474c5d5413d2060e72b0651a48aaaea618c9ef1bdc:
https://www.canada.ca/en/revenue-agency/services/tax/businesses/topics/payroll/payroll-deductions-contributions/employment-insurance-ei/ei-premium-rates-maximums.html
"Federal EI premium rates and maximums", "Maximum annual insurable
earnings", "Rate (%)": "2022 $60,300 1.58";
"2023 $61,500 1.63"; "2024 $63,200 1.66".

CPP Regulations ss3/5(2)/5(5)(a)(x)/5.1/7, historical intervals
2021-06-23 to2024-06-19 and2024-06-20 to2024-12-31, official
https://laws-lois.justice.gc.ca/eng/regulations/C.R.C.,_c._385/20210623/P1TT3xt3.html
SHA256 1bec221974bee9b9902b6aade7cff85f9bfe0cbc401f5cce1628764058c7a6be:
"rounding the result to the nearest multiple of $0.01 ... equidistant ...
to the higher"; "annually, $3,500"; employer contribution "equal to the
employee's contributions required to be deducted". Insurable Earnings
and Collection of Premiums Regulations s3(3)-(5), version2018-04-04 to
2026-11-12, official
https://laws-lois.justice.gc.ca/eng/regulations/SOR-97-33/20180404/P1TT3xt3.html
SHA256 23bbe0c5c0e2849d3736fb635b9e9e80b230e3fd8e6128f4239563ce8671c1c0:
"fraction of a cent ... nearest whole cent ... equidistant ... higher".
Employee CPP components/EI are rounded in cents before employer amounts
are converted to the global interface's whole units.

Four positive flags declare final ordinary cash base, full-calendar
employment with one annual payment by one employer, Ontario employment
establishment, and ordinary CPP6/EI5 pensionable/insured private arm-length
employment without regulatory exceptions or reduced EI plan. No other
CPP/QPP base, payer succession, disability, election, retirement receipt,
special remuneration, partial employment, exemption, foreign arrangement
or status change is in scope. Known contrary facts remain incomplete.
The annual pay-period flag is required: CRA's monthly exemption is291.66,
so a monthly payment profile is not inferred from annual wages.
Only adults aged19-64 throughout the declared year, households only.
EHT, WSIB actual employer class/experience, other historical families/PIT
and monthly payroll remittance settlement remain unmodelled. After the statutory cent calculation, annual
whole-unit output uses the existing kernel rounding convention.
2025/2026 rules are unchanged; both keys have byte controls on the same
boundaries. Their actual CRA2025/2026 CPP/CPP2/EI figures were read separately.
-/
namespace CaGlobal.HistoricalEmployer
open TaxKernel TaxKernel.Global

def cppCap (y : Nat) : Int :=
  if y == 2022 then 64900 -- CRA2022: "Maximum annual pensionable earnings ... $64,900".
  else if y == 2023 then 66600 -- CRA2023: "$66,600".
  else 68500 -- CRA2024: "$68,500"; only2024 plan.

def cppRate (y : Nat) : Int :=
  if y == 2022 then 570 -- CRA2022: "Employee and employer contribution rate (%) ... 5.70".
  else 595 -- CRA2023/2024: "5.95".

def eiCap (y : Nat) : Int :=
  if y == 2022 then 60300 -- CRA2022: "Maximum annual insurable earnings ... $60,300".
  else if y == 2023 then 61500 -- CRA2023: "$61,500".
  else 63200 -- CRA2024: "$63,200"; only2024 plan.

def eiRate (y : Nat) : Int :=
  if y == 2022 then 158 -- CRA2022: "Rate (%) ... 1.58".
  else if y == 2023 then 163 -- CRA2023: "1.63".
  else 166 -- CRA2024: "1.66"; only2024 plan.

def amounts (y : Nat) (w : Int) : Int × Int :=
  let first := pos (min (pos w) (cppCap y) - 3500) -- C-8 s20(2): "$3,500"; annual pay period declared.
  let second := if y == 2024 then pos (min (pos w) 73200 - 68500) else 0 -- CRA2024 CPP2: "$73,200 4%"; s9(1.2) from2024.
  let cppCents := divR .halfUp (cppRate y * first) 100 + divR .halfUp (400 * second) 100 -- CPPRegs5(2)/5.1: nearest0.01, ties higher.
  let eiCents := divR .halfUp (eiRate y * min (pos w) (eiCap y)) 100 -- EICollectionRegs3(4): nearest cent, ties higher.
  (divR .down cppCents 100, divR .down (14 * eiCents) 1000) -- CPPRegs7 equal; EI68: "1.4 times".

def required : List String :=
  ["caEmployerAnnualOrdinaryBase", "caEmployerFullYearAnnualPayment",
   "caEmployerOntarioEmployment", "caEmployerOrdinaryInsurance"]

def excluded : List String :=
  ["caEmployerForeignInsurance", "caEmployerReducedEiPlan", "caEmployerDisability",
   "caEmployerCppElection", "caEmployerOtherPensionBase", "caEmployerExemptEmployment",
   "caEmployerPartialYear", "caEmployerIrregularRemuneration", "caEmployerSuccession"]

def outsideProfile (g : CanonGlobal) : Bool :=
  g.entity == .company ||
  required.any (fun k => !(g.household.bool? k).getD false) ||
  excluded.any (fun k => (g.household.bool? k).getD false) ||
  (match g.household.str? "region" with | some r => r != "Ontario" && r != "ontario" && r != "ON" | none => false) ||
  (match g.household.str? "province" with | some r => r != "Ontario" && r != "ontario" && r != "ON" | none => false) ||
  g.household.adults.any (fun a => a.wages < 0 || a.selfEmployment > 0 || a.pension > 0 ||
    (a.wages > 0 && (a.age < 19 || a.age >= 65)))

def family (y : Nat) : Family :=
  { name := "2200 employer CPP and EI", covers := [.sscEmployer],
    run := fun _ g _ => if outsideProfile g then [] else
      (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).flatMap fun (a, i) =>
        let v := amounts y a.wages
        [flatCharge .sscEmployer "CPP employer contribution" v.1
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := s!"Canada Pension Plan s9(1)/(1.1)/(1.2),16/17/19/20; CPPRegs5/5.1/7; CRA {y} annual CPP/CPP2 publication; declared final ordinary annual cash base, Ontario employment and one full-year employer/annual payment"),
         flatCharge .sscEmployer "EI employer premium" v.2
          (event := s!"adult {i + 1}") (level := .social) (bearer := .employer)
          (statute := s!"Employment Insurance Act s5/67/68/69/70/82; EICollectionRegs3; CRA {y} federal EI publication; ordinary insured earnings, no reduced plan, payment year and one annual payment declared")] }

def plan (y : Nat) : YearPlan :=
  { year := y,
    families := fun n => if n == "2200 employer CPP and EI" then .replace [family y] else .unknown,
    keepUnsupported := false,
    unsupported := fun _ g =>
      if outsideProfile g then
        ["2200 employer CPP/EI: historical final ordinary annual base/full-year annual-payment/Ontario/insurance facts absent or contrary age/status/geography condition (incomplete)"]
      else
        ["Historical federal CPP/EI only: confirmed ordinary annual cash base and one annual payment; EHT employer-wide payroll, WSIB class/experience and monthly payroll remittance settlement not modelled"],
    notes := [s!"{y}: selected primary federal employer CPP/EI provisions, cent-rounding regulations and annual CRA figures read; other historical global families/PIT unread"] }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years ++ ([2022, 2023, 2024].map fun y => CaGlobal.model.forYear (plan y)) }
end CaGlobal.HistoricalEmployer
