import JmGlobal.AgeExemption
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Jamaica: ordinary resident interest in annual income tax, 2025 and 2026

National Jamaica. Income Tax Act 5(1)(b)(i), quoted in TAJ Technical Advisory
on Bonds, issued 30 July 2026, pp.15-17: "profits or gains accruing in or derived
from the Island or elsewhere"; "discounts, interests, (including interest
referred to in section 31A)". Paragraph 21, p.12: "interest income alone or when
aggregated with other sources of income"; "30% for individuals"; "income in
excess of $6,000,000"; "submit an annual return". This is annual gross liability,
not a second withholding charge. Withheld/foreign tax and exemptions require
their own facts and are explicitly left unsupported here.
URL https://www.jamaicatax.gov.jm/documents/10194/32782/Technical-Advisory+-Tax-treatment-of-Bonds-Final-082026.pdf/42bc6572-be56-57c1-7399-8632fb9e2016
SHA256 b71cc6694c883264efd72c711526aeb4bcc7a39e8326e8b8efde3b526e10ed85.

Current official S04 return, revised 2024/06/14, published May 2025 and linked
by TAJ in November 2026: B32 "Gross Interest Received", D9 "Statutory Income",
F2 "rates of 0%, 25% and 30%", F3 "current threshold", F5 "maximum of
$6,000,000.00 less the current threshold", F7 "in excess of $6,000,000.00 at
30%". S04 G1 and NHT/NIS schedules exclude interest from assessable earnings.
URL https://www.jamaicatax.gov.jm/documents/10194/18228/S04_Return_with_Schedules_June_2024_efillable_052025.pdf/9badfa01-8d06-3bd9-7461-e1ba6c0acb07
SHA256 27d3956d0935cb0be9abfafa4621807933da337cc927385e14023d6902f14114.

The separate 2025/2026 annual thresholds and age exemption are inherited from
the year's modules. TAJ payroll April 2025 tables 2/3: "Effective Threshold -
2025 1,774,554", "Effective Threshold - 2026 1,876,614";
URL https://www.jamaicatax.gov.jm/documents/10194/53547865/Payroll+Taxes+and+Statutory+Contributions+%28Employee+Employer%29.pdf/bef9095b-fb2d-db4a-5de4-b19405bd8631
SHA256 1e04fdae83aea4c77f9ea8279b37b3112562143714e4880bbc1f421973db7817.
Age 65 exemption: s.12(1)(ab), source and both-year words in AgeExemption.lean.
Act 3 of 2025 section 3(b), amending s.12(1)(ab)(iii)(D): "any year of
assessment after 2024, $250,040.00 of his income"; age "sixty-five years or
attains that age at any time". Assent 12 March 2025, publication 13 March 2025.
URL https://lipj.gov.jm/cms/uploads/No_3_The_Income_Tax_Amendment_Act_2025_bdbb20a1f2.pdf
SHA256 5ae6e4262c0b01b4fd95efe50841a8ee7c76a696f6a06c52e854a6fe5de8e80c.
TAJ, Income Tax for Pensioners and Golden Agers, amended November 2026, p.2:
"This exemption may be utilized against the golden ager's income from all sources."
URL https://www.jamaicatax.gov.jm/documents/10194/20399532/2-Income+Tax+and+Pensioners+%28Amended+Nov+2026%29+Final.pdf/44824810-9994-5da4-8687-5c4d32833a19
SHA256 0e5c11d015dbcfc099d4c77f1b7f308b8119bb66039ded37a9ebdf53bf8fdff3.
Thus ordinary annual interest is aggregated with wages or pure self-employment
also at age 65 and above. Existing contribution bases/payment and age conditions
are retained with their reported limitations; this layer changes annual PIT only.
No annual indexed amount is carried from another year.

Scope: ordinary domestic interest of resident adults, with wages or pure
self-employment; no pension, pension contributions, losses, foreign source,
credit, exempt account or government instrument. Unknown payer classes receive
no new charge. Detailed income uses its person index. Household aggregate uses
the existing equal split for two adults, a contract convention, not a joint
statutory assessment. Other income heads and mixed wage/self-employment for one
adult remain unsupported. No new confirmation flag for the general rule.
-/
namespace JmGlobal.InterestIncome
open TaxKernel TaxKernel.Global Lean

def explicitlyFalse (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with | .ok (.bool false) => true | _ => false

def ordinaryPayer (j : Json) : Bool :=
  let p := TaxKernel.K.«payer».str j
  (p == "" || p == "bank" || p == "company" || p == "individual" || p == "fund" || p == "other") &&
  -- 2 Dec 2026: a payer outside the Island does not take interest out of the annual assessment: Income Tax Act
  -- s. 5(1)(b)(i) charges «profits or gains accruing in or derived from the Island or elsewhere» of a resident,
  -- «discounts, interests» included. Foreign tax paid is relieved by the cross-border layer, not here.
  !TaxKernel.K.«exempt».bool j

def eligible (c : HouseholdLine) : Bool :=
  (c.year == 2025 || c.year == 2026) && 1 <= c.adults.length && c.adults.length <= 2 &&
  -- 2 Dec 2026:
  -- Income Tax Act s. 5(1)(a)(i), (b)(i), (b)(ii): "rents, royalties, premiums and any other profits arising from
  -- property" and "discounts, interests ..., annuities, pensions or other annual sums" are income of the same annual
  -- assessment (TAJ S04: one statutory income, one threshold, 25 % / 30 %). Net rent is aggregated like interest, a
  -- pension no longer switches the aggregation off (its s. 12 relief of 250,040 is deducted below), a capital gain is
  -- not income (no tax on capital gains in the Act) and does not block the line, and no age condition applies
  -- (a minor's income is assessed like any other person's).
  -- 2 Dec 2026: dividends on the line no longer switch the aggregation off: they bear their own 15 % charge and are
  -- not part of this assessment, while the interest stays chargeable under s. 5(1)(b)(i).
  c.dividends >= 0 && c.rentalIncome >= 0 && c.capitalGains >= 0 && c.interest >= 0 &&
  c.pensionContributions == 0 && TaxKernel.K.«taxFavouredAccountIncome».int c.raw == 0 &&
  TaxKernel.K.«incomeTaxPayments».int c.raw == 0 && TaxKernel.K.«lossCarryForward».int c.raw == 0 &&
  c.adults.all (fun a => a.wages >= 0 && a.selfEmployment >= 0 && a.pension >= 0 &&
    (a.wages == 0 || a.selfEmployment == 0)) &&
  (TaxKernel.K.«adults».arr c.raw).all (fun a => !explicitlyFalse a "taxResident") &&
  (c.interest == 0 || ordinaryPayer ((c.raw.getObjValD TaxKernel.K.«incomePayers».name).getObjValD TaxKernel.K.«interest».name))

def aggregateFor (c : HouseholdLine) (i : Nat) : Int :=
  if c.adults.length == 2 then
    if i == 0 then half1 (c.interest + c.rentalIncome) else half2 (c.interest + c.rentalIncome)
  else if i == 0 then c.interest + c.rentalIncome else 0

/-- Annual income tax and statutory income, with ordinary interest per person. -/
def annual (c : HouseholdLine) (extra : List (Nat × Int)) : Int × Int :=
  let c := NisDeduction.adjusted c
  (c.adults.zipIdx.map fun (a, i) =>
    let interest := aggregateFor c i + isum ((extra.filter (fun (p : Nat × Int) => p.1 == i)).map (fun (p : Nat × Int) => p.2))
    let si := (if c.year == 2026 then (JmTax26.person a 0).si else (JmTax.person a 0).si) + interest
    let used := if a.age >= 65 then min (pos si) (if c.year == 2026 then JmTax26.ageRelief else JmTax.ageRelief) else 0
    let taxable := si - used - min (pos a.pension) (if c.year == 2026 then JmTax26.pensionRelief else JmTax.pensionRelief) -- s. 12(1)(z): pension relief
    (if c.year == 2026 then JmTax26.taxOf taxable JmTax26.threshold else JmTax.taxOf taxable JmTax.threshold, taxable)
  ).foldl (fun acc p => (acc.1 + p.1, acc.2 + p.2)) (0, 0)

def cleanUnsupported (ss : List String) : List String :=
  ss.filter (· != "interest, dividends, rents and gains not modelled")

def jsonAnnual (j : Json) (c : HouseholdLine) : Json :=
  let a := annual c []
  let j := j.setObjVal! TaxKernel.K.«incomeTax».name (toJson a.1)
  let j := j.setObjVal! TaxKernel.K.«detail».name ((j.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«taxableIncome».name (toJson a.2))
  j.setObjVal! TaxKernel.K.«unsupported».name (Json.arr ((TaxKernel.K.«unsupported».arr j).filter (fun s => s != Json.str "interest, dividends, rents and gains not modelled")))

def routed (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok p => { c with raw := c.raw.setObjVal! TaxKernel.K.«incomePayers».name p }
  | _ => c

def recordsEligible (c : HouseholdLine) (g : CanonGlobal) : Bool :=
  g.entity != .company && eligible c && g.incomes.all (fun i => i.kind == .interest) &&
  (g.incomes.zipIdx).all (fun (i, n) => i.amount >= 0 && i.person < c.adults.length &&
    !i.foreign && i.withheld == 0 && ordinaryPayer ((TaxKernel.K.«incomes».arr g.raw)[n]!))

def extraOf (g : CanonGlobal) : List (Nat × Int) := g.incomes.map (fun i => (i.person, i.amount))

def family (m : GlobalModel) : Family :=
  { name := "ordinary resident interest annual income tax", covers := [],
    run := fun _ g _ =>
      let c := routed m g
      if !recordsEligible c g || !(g.incomes.any (fun i => i.amount > 0)) then [] else
      let amount := isum (g.incomes.map (·.amount))
      let delta := (annual c (extraOf g)).1 - (annual c []).1
      [charge .pit "Income tax on additional ordinary interest" amount id (fun _ => delta)
        (event := "ordinary interest") (statute := "Income Tax Act 5(1)(b)(i), 12(1)(ab), 13(1)(p); TAJ S04 F2-F8; TAJ Bonds 30 July 2026 paragraph 21")] }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    route := routed m,
    pit := fun args c =>
      let j := m.pit args c
      if (c.interest > 0 || c.rentalIncome > 0) && eligible c then jsonAnnual j c else j, -- rent is aggregated like interest (s. 5(1)(b)(ii))
    families := m.families ++ [family m],
    unsupported := fun args g =>
      let ss := m.unsupported args g
      let hasInterest := g.household.interest != 0 || g.incomes.any (fun i => i.kind == .interest && i.amount != 0)
      if hasInterest && !recordsEligible (routed m g) g then
        ss ++ ["ordinary interest annual assessment not computed for these residence, payer, credit, income or contribution conditions"]
      else ss }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

def legacyCompute (args : List String) (c : HouseholdLine) : Out :=
  if c.interest <= 0 || !eligible c then AgeExemption.legacyCompute args c else
  let out := (if c.year == 2026 then JmTax26.country else JmTax.country).computeWith args (NisDeduction.adjusted c)
  let a := annual c []
  { out with
    incomeTax := a.1
    detail := out.detail.map (fun (k,v) => if k == "taxableIncome" then (k,toJson a.2) else (k,v))
    unsupported := cleanUnsupported out.unsupported }

def legacyCountry : Country :=
  { JmTax.country with compute := legacyCompute [], computeWith := legacyCompute }
def legacyMain (args : List String) : IO UInt32 := worldMain legacyCountry args
end JmGlobal.InterestIncome
