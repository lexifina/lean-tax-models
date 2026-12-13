import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Timor-Leste: wage income tax, income tax on other income, social security, 2025

Access tier A. Sources (Jornal da República, official PDFs saved in `tl/law/`, sha256 in `tl/law/SHA256SUMS`):
* Lei n.º 8/2008, de 30 de junho, Lei Tributária (Série I, N.º 26, 2008; `jr2008_no26.pdf`), republished in its
  current wording by Lei n.º 5/2019, de 27 de agosto (Série I, N.º 33 B, 2019; `lei5_2019.pdf`); the only later change,
  Lei n.º 17/2023 art. 8 (Série I, N.º 32 A, 2023), rewrites the definition of a permanent establishment (art. 1 u))
  and nothing on wages. The State Budget law for 2025 (Lei n.º 8/2024, Série I, N.º 46 F) does not amend the tax law.
  - art. 20: "O imposto sobre salários incide sobre os rendimentos obtidos ... a título de salário ... às taxas
    estabelecidas no Anexo V"; Anexo V 1 a) resident: "US$ 0 - US$ 500 0%; Acima de US$ 500 10% do montante do salário
    acima de US$ 500" (monthly taxable wages); 1 b) non-resident 10 % of all wages.
  - art. 25: wage tax withheld at source discharges the employee (final tax).
  - art. 27 (1) e) income-tax base excludes "os salários sujeitos a imposto sobre salários"; art. 26 + Anexo VI a)
    resident individual "US$0 - US$ 6.000 0%; Superior a US$ 6.000 10%" (annual taxable income).
* Decreto-Lei n.º 20/2017 (regime de inscrição e obrigação contributiva), art. 10 as republished by Decreto-Lei
  n.º 30/2021 (Série I, N.º 49, 2021-12-09): "A taxa contributiva é fixada em 10%, cabendo respetivamente 6% e 4% à
  entidade empregadora e ao trabalhador ... mantendo-se em aplicação ... até que seja aprovado o novo valor"; no
  ceiling for private-sector employees (the cap at the top of the civil-service pay scale applies to State employees).
Currency: US dollar (whole dollars). Unit: individual. Wages are assumed evenly paid over 12 months.
-/

namespace TlTax
open TaxKernel

/-- Anexo V 1 a): monthly wage tax of a resident, 10 % above US$ 500. -/
def wageSched : Schedule := Schedule.flatAbove 500 1000

-- provenance: property (well-formedness of the parameter record)
theorem wageSched_valid : TaxKernel.Schedule.wf wageSched = true := by decide
def wageTaxMonthly (m : Int) : Int := wageSched.tax Rule.unitDown (pos m)
def wageTax (annual : Int) : Int := perPeriod 12 wageTaxMonthly annual

def nonresidentWageTax (annual : Int) : Int :=
  perPeriod 12 ((Schedule.flat 1000).tax Rule.unitDown) (pos annual)

/-- Anexo VI a): annual income tax of a resident individual on non-wage income, 10 % above US$ 6,000. -/
def incomeSched : Schedule := Schedule.flatAbove 6000 1000

-- provenance: property (well-formedness of the parameter record)
theorem incomeSched_valid : TaxKernel.Schedule.wf incomeSched = true := by decide

/-- Lei 8/2008 (republished by Lei 5/2019) arts. 55.º(1)-(2), 61.º(1)(c), 61.º(4)(b): final withholding tax of 10 % on gross rent from land or buildings, excluded from the Anexo VI(a) base for individuals. -/
def rentTax (gross : Int) : Int := (Schedule.flat 1000).tax Rule.unitDown (pos gross)

/-- DL 20/2017 art. 10: employee contribution 4 %, no ceiling. -/
def social : Contribution := { name := "INSS", sched := Schedule.flat 400 }

-- provenance: property (well-formedness of the parameter record)
theorem social_valid : TaxKernel.Contribution.wf social = true := by decide

def contributionBase (c : HouseholdLine) (adultIndex : Nat) (wages : Int) : Int :=
  let adult := (TaxKernel.K.«adults».arr c.raw)[adultIndex]?.getD Lean.Json.null
  let assessed := TaxKernel.K.«socialContributionAssessmentBase».int adult
  if assessed > 0 then assessed else wages

def isTaxResident (c : HouseholdLine) (adultIndex : Nat) : Bool :=
  let input := (TaxKernel.K.«adults».arr c.raw)[adultIndex]?.getD Lean.Json.null
  TaxKernel.K.«resident».bool input true && TaxKernel.K.«taxResident».bool input true

def ordinaryInterestSupported (c : HouseholdLine) (adultIndex : Nat) : Bool :=
  c.rentalIncome == 0 && c.pensionContributions == 0 && isTaxResident c adultIndex

def nonWageIncome (c : HouseholdLine) (index : Nat) (adult : Adult) : Int :=
  let share (amount : Int) :=
    if c.adults.length == 1 then amount else if index == 0 then half1 amount else half2 amount
  pos adult.selfEmployment +
    (if ordinaryInterestSupported c index then pos (share c.interest) else 0)

def out (c : HouseholdLine) : Out :=
  let wt := sumInts (c.adults.zipIdx.map fun (adult, index) =>
    if isTaxResident c index then wageTax adult.wages else nonresidentWageTax adult.wages)
  let otherIncs := c.adults.zipIdx.map fun (adult, index) => nonWageIncome c index adult
  let it := sumInts (otherIncs.map fun x => incomeSched.tax Rule.unitDown x)
  let rt := rentTax c.rentalIncome
  let ss := sumInts (c.adults.zipIdx.map fun (adult, index) => social.amount (contributionBase c index adult.wages))
  Out.make c "TL" "USD" (wt + it + rt) (employeeSocial := ss)
    (detail := [Out.d "wageTax" wt, Out.d "incomeTaxOtherIncome" it, Out.d "rentalWithholdingTax" rt, Out.d "taxableIncome" (sumInts otherIncs)])
    (unsupported :=
      (if c.interest != 0 && (c.adults.zipIdx.any fun (_, adultIndex) => !ordinaryInterestSupported c adultIndex) then
        ["interest: non-residence, mixed rental income or pension contribution deductions not modelled"] else []) ++
      (if c.dividends ≠ 0 then ["dividends: special regimes not modelled (Lei 8/2008 art. 29 f): ordinary dividends exempt"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: business-asset gains only (art. 27 (2)); not modelled"] else []) ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["pensions: tax treatment not modelled"] else []))

def country : Country := { code := "TL", name := "Timor-Leste", currency := "USD", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : wageSched.progressive = true := by decide
def sched : Schedule := wageSched

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/- Anexo V: nothing at US$ 500 a month; 10 % of the excess above. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wageTaxMonthly 500 = 0 ∧ wageTaxMonthly 1500 = 100
#guard wageTax 18000 = 12 * 100
#guard rentTax 2000 = 200 ∧ rentTax 10000 = 1000

/- hand arithmetic: monthly 10 % x (1,987 - 500) = 148.7 -> 148; annual 23,844 = 12 x 1,987 -> 12 x 148 = 1,776;
   non-resident 123,456 / 12 = 10,288 a month, 10 % = 1,028.8 -> 1,028, x 12 = 12,336;
   Anexo VI a) 10 % x (7,777 - 6,000) = 177.7 -> 177; rent 10 % x 12,345 = 1,234.5 -> 1,234 -/
-- provenance: statute (exchange/law/TL/consolidated.pdf, Jornal da República I-33-B 27 Aug 2019, Lei 8/2008 republished, sha256 ab1cc7e9... Anexo V 1 a) "US$ 0 - US$ 500 0% Acima de US$ 500 10% do montante do salário acima de US$ 500", "Salários mensais tributáveis"; 1 b) "Se o trabalhador dependente for um não-residente, 10%"; Anexo VI a) "US$ 0 - US$ 6.000 0% Superior a US$ 6.000 10%"; art. 55.º "à taxa de 10%"; in force 2026, no later amendment held)
#guard wageTaxMonthly 1987 = 148 ∧ wageTax 23844 = 1776
#guard nonresidentWageTax 123456 = 12336
#guard incomeSched.tax Rule.unitDown 7777 = 177 ∧ rentTax 12345 = 1234
end TlTax

-- B3 social statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/dl20_2017_art10_gl_2017.txt: "# Artigo 10.º — (Taxa contributiva) 1 A taxa contributiva é fixada em 10%, cabendo respetivamente 6% e 4% à entidade empregadora e ao trabalhad", quoted; employee share 4 %): earnings 10,000 and 50,000, below any ceiling, bear 400 and 2,000
#guard TlTax.social.amount 10000 == 400
#guard TlTax.social.amount 50000 == 2000
-- B3 social statute tests: end
