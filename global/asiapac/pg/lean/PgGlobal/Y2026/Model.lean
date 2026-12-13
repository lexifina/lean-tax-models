import PgGlobal.Model
import PgGlobal.Y2026.Corporate
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import PgGlobal.FamilyIds

/-!
# Papua New Guinea: tax year 2026 (kernel 2.10.0 `GlobalModel.forYear`) and the dated model (2025 + 2026)

Research: `y2026/research/pg.json` (PG s.25(8), identified goods zero-rated) by builder B8. Ledger rows: `y2026/ledger/CHANGES.jsonl`. Written by `y2026/build/b1/mkmodel.py`
from `y2026/build/b1/pg_cfg.json`.

| 2025 family | 2026 |
|---|---|
| 5111 Goods and Services Tax | 10 % ordinary rate; s.25(8) zero-rates identified goods throughout 2026 |

L057 (reviewer D12 2026-12-12): converted in place by `the build tools`: an arm that rewrites its own 2025 family is `.rework` (the kernel hands it the family), not a second look-up by name. This file carries hand edits made after `y2026/build/b1/mkmodel.py` wrote it, and that generator reads `results/`: it is maintained by hand from now (mkmodel.py writes the same `.rework` form).

L057 (reviewer D12 2026-12-12): 1 arm(s) whose every tax-prefix drop was vacuous are `.same` again: each dropped tax is made at one site, in a def the arm's 2025 family does not reach (agentD12/vac3.py R1-R6), so the filter kept every charge and `Family.reuse` cites the evidence exactly as the arm did.
-/

namespace PgGlobal.Y2026
open TaxKernel TaxKernel.Global

set_option linter.unusedVariables false in
/-- Charges the 2025 code of a filtered family books for taxes not read for 2026: listed grade C. -/
def droppedNotes (args : List String) (g : CanonGlobal) : List String :=
  (((PgGlobal.model.families.filter fun f => ["5111 Goods and Services Tax"].contains f.name).flatMap fun f => f.run args g []).filter
    fun ch => ["Withholding tax on payments to non-residents", "Income tax on companies"].any fun t => ch.tax.startsWith t).map (fun ch => ch.tax) |>.eraseDups.map
    fun t => s!"{t}: 2026 not modelled (grade C)"

set_option linter.unusedVariables false in
def familyYear (n : String) : FamilyYear :=
  match n with
  | "5111 Goods and Services Tax" => .same "Goods and Services Tax Act 2003 s.8; s.25(8), 2025 Budget Act s.2 and 2026 Budget Act s.2: listed goods zero-rated 1 June 2025 through 31 December 2026; unclassified food not separated. (Reviewer R7; builder B8, B)"
  | "1200 corporate income tax and withholding" =>
    .replace PgGlobal.Y2026.Corporate.families
  | "5121 Excise duty (petroleum) (reviewer F1)" => .replace [PgGlobal.F1Excise1.family26]
  | "1100 Withholding on resident individuals' dividends and interest (reviewer Y3)" => .replace [PgGlobal.Y3Income4.family26]
  | _ => .unknown

/-- 2026 dependant tax credit (Income Tax Act 2025, No. 11 of 2025, certified 20 October 2025,
effective 1 January 2026 per s.165(2); held certified copy
https://pdis.parliament.gov.pg/uploads/a5cc02a3-4bcb-4629-be8e-dac3ad307457,
SHA256 615d12de792f570153375bc3858680f76694a232b57d8cad219e51c76d5a3d97; unamended by
Income Tax (2026 Budget) (Amendment) Act 2025 No. 29 of 2025):
- s.11(5)(a): dependant tax credit under s.56 is offset first against income tax liability.
- s.56(1): "dependant", in relation to a resident individual, means (a)(i) a spouse, (ii) an unmarried child
  less than 16 years of age, (iii) a student child (age 16 to under 25 in full-time education), (iv) an
  invalid relative (age 16+ certified permanently incapacitated), or (v) a resident parent, whose (b)(i)
  taxable income does not exceed PGK 1,040.00 (Sch.1 Part II(11)) or (b)(ii) employment income does not
  exceed PGK 40.00 per fortnight (Sch.1 Part II(12), annual equivalent PGK 1,040.00).
- s.56(2): "(a) for one dependant, the lesser of - (i) 15% of the individual's assessed tax liability for
  the tax year before allowance of tax credits; and (ii) the amount specified in Part II of Schedule 1"
  [PGK 450.00, Sch.1 Part II(8)]; "(b) for each other dependant, the lesser of - (i) 10% of the individual's
  assessed tax liability for the tax year before allowance of tax credits; or (ii) the amount specified in
  Part II of Schedule 1" [PGK 300.00, Sch.1 Part II(9)].
- s.56(3)(c): apportioned where two or more persons contribute to maintenance (children are attributed to
  the resident adult with the highest pre-credit tax liability so they are not double-counted).
- s.56(4): "(a) must not exceed the greater of - (i) 35 percent of the tax payable by the resident individual
  for the tax year before allowance of any tax credit; or (ii) the amount specified in Part II of Schedule 1"
  [PGK 1,050.00, Sch.1 Part II(10)]; "(b) cannot reduce the resident individual's tax liability below zero and
  any excess credit is not refundable to, nor carried forward by, the resident individual."
- Sch.6 Cl.2(3): fortnightly SWT with employment declaration deducts C/26 where C is the s.56 credit.
Conditions: resident individual (modelled via resident/taxResident/residenceCountry); spouse income <= K1,040
(modelled); unmarried child < 16 (modelled); student 16-24 & invalid relative 16+ (input flags); resident
parents & part-year maintenance (not modelled without input fields). Whole kina, rounded down. -/
def dependantCreditFor (preTax : Int) (nDep : Nat) : Int :=
  let t := pos preTax
  if t == 0 || nDep == 0 then 0
  else
    let first := min (divR .down (15 * t) 100) 450
    let rest := Int.ofNat (nDep - 1) * min (divR .down (10 * t) 100) 300
    let cap := max (divR .down (35 * t) 100) 1050
    min (min (first + rest) cap) t

def isResidentAdult26 (j : Lean.Json) : Bool :=
  TaxKernel.K.«resident».bool j true && TaxKernel.K.«taxResident».bool j true &&
    let rc := TaxKernel.K.«residenceCountry».str j
    rc == "" || rc == "PG"

def childJson26 (c : HouseholdLine) (i : Nat) : Lean.Json :=
  (TaxKernel.K.«children».arr c.raw)[i]?.getD Lean.Json.null

def qualifyingChildCount26 (c : HouseholdLine) : Nat :=
  (c.children.zipIdx.filter fun (ch, i) =>
    let cj := childJson26 c i
    let chInc := pos (TaxKernel.K.«income».int cj) + pos (TaxKernel.K.«wages».int cj) +
      pos (TaxKernel.K.«childInvestmentIncome».int cj) + pos (TaxKernel.K.«investmentIncome».int cj)
    let qualifiesRel :=
      (ch.age < 16 && !TaxKernel.K.«married».bool cj false) ||
      (16 ≤ ch.age && ch.age < 25 &&
        (TaxKernel.K.«student».bool cj false || TaxKernel.K.«inEducation».bool cj false || TaxKernel.K.«fullTimeStudent».bool cj false)) ||
      (16 ≤ ch.age &&
        (TaxKernel.K.«disabled».bool cj false || TaxKernel.K.«invalid».bool cj false || TaxKernel.K.«incapacitated».bool cj false))
    qualifiesRel && chInc ≤ 1040).length

/-- Per-adult s.56 dependant tax credits for 2026. Children are claimed by the resident adult with the
highest positive pre-credit tax liability (tie-broken by first index), avoiding double-counting under s.56(3)(c)
while preserving spouse-order symmetry and wage monotonicity. -/
def dependantCredits26 (c : HouseholdLine) (preTaxes : List Int) (taxableIncomes : List Int) : List Int :=
  let adultJs := c.adults.zipIdx.map fun (_, i) => (TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null
  let isRes (i : Nat) : Bool := isResidentAdult26 (adultJs[i]?.getD Lean.Json.null)
  let nChildren := qualifyingChildCount26 c
  let childClaimant : Option Nat := Id.run do
    let mut bestIdx : Option Nat := none
    let mut bestTax : Int := 0
    for i in List.range c.adults.length do
      let t := pos (preTaxes[i]?.getD 0)
      if isRes i && t > bestTax then
        bestTax := t
        bestIdx := some i
    return bestIdx
  (List.range c.adults.length).map fun i =>
    let t := pos (preTaxes[i]?.getD 0)
    if !isRes i || t == 0 then 0
    else
      let spouseDep : Nat :=
        if c.married && c.adults.length == 2 then
          let otherIdx := 1 - i
          if pos (taxableIncomes[otherIdx]?.getD 0) ≤ 1040 then 1 else 0
        else 0
      let childDep : Nat := if childClaimant == some i then nChildren else 0
      dependantCreditFor t (spouseDep + childDep)

def pit26 (c : HouseholdLine) : Out :=
  let preTaxes := c.adults.map fun a => PgTax.swt a.wages
  let taxableIncomes := c.adults.map fun a => pos a.wages
  let credits := dependantCredits26 c preTaxes taxableIncomes
  let grossTax := sumInts preTaxes
  let totalCredit := sumInts credits
  let netTax := pos (grossTax - totalCredit)
  Out.make c "PG" "PGK" netTax (employeeSocial := 0)
    (detail := [Out.d "salaryOrWagesTax" netTax, Out.d "grossSalaryOrWagesTax" grossTax,
      Out.d "dependantTaxCredit" totalCredit,
      Out.dStr "note" "Income Tax Act 2025 ss.11(5)(a),55,56, Sch.1 Part I(1) & Part II(8)-(12), Sch.6 Cl.2(3): resident salary and wages tax with dependant tax credit (effective 1 January 2026)"])
    (unsupported := ["superannuation employee contribution (Superannuation (General Provisions) Act): not read; employeeSocial = 0"] ++
      (if c.adults.any (fun a => a.selfEmployment ≠ 0) ∨ c.interest ≠ 0 ∨ c.dividends ≠ 0 ∨ c.rentalIncome ≠ 0 ∨ c.capitalGains ≠ 0 then
        ["non-salary income: the resident general rates (Income Tax, Dividend (Withholding) Tax and Interest (Withholding) Tax Rates Act, Schedule 1) not read"] else []) ++
      (if c.adults.any (fun a => a.pension ≠ 0) then ["pensions: exemptions of ITA s. 29 not modelled"] else []))

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dependantCreditFor 0 2 == 0
#guard dependantCreditFor 9850 0 == 0
#guard dependantCreditFor 9850 1 == 450
#guard dependantCreditFor 9850 2 == 750
#guard dependantCreditFor 9850 3 == 1050
#guard dependantCreditFor 9850 4 == 1350
#guard dependantCreditFor 1500 1 == 225
#guard dependantCreditFor 1500 2 == 375
#guard dependantCreditFor 1500 3 == 525
#guard dependantCreditFor 300 10 == 300

set_option linter.unusedVariables false in
def plan : YearPlan :=
  { year := 2026,
    pit := .line (fun _ c => (pit26 c).toJson) "Income Tax Act 2025 (No. 11 of 2025, certified 20 October 2025, effective 1 January 2026) ss.11(5)(a),55,56, Sch.1 Part I(1) & Part II(8)-(12), Sch.6 Cl.2(3): resident scale (0% to K20,000; 30% to K33,000; 35% to K70,000; 40% to K250,000; 42% above) less s.56 dependant tax credit (1st dep min(15%, K450), each other min(10%, K300), cap max(35%, K1,050), non-refundable).",
    families := familyYear,
    absent := [{ oecd := .sscEmployer, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ... (builder B13)" }, { oecd := .payroll, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ... (builder B12)" }, { oecd := .wealth, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ... (builder B12)" }, { oecd := .estate, why := "PwC WTS Papua New Guinea pages, last reviewed 23 September 2026 (after ITA 2025 took effect 1.1.2026), and the 2026 National Budget Vol. 1 ch. 5, the complete list of 2026 revenue measures (househ ... (builder B12)" }],
    notes := ["Papua New Guinea 2026: kernel 2.10.0 dated model; family statuses in PgGlobal/Y2026/Model.lean; ledger y2026/ledger/CHANGES.jsonl"],
    keepUnsupported := false,
    unsupported := fun args g => PgGlobal.Y3Income4.notes26 g ++ PgGlobal.F1Excise1.notes26 g ++ (PgGlobal.Consumption.unsupported args g).filter (fun t => !t.startsWith "excise (") ++ droppedNotes args g ++ (PgGlobal.Y2026.Corporate.unsupported26 g) }

/-- First-time home buyer (3 Dec 2026). Stamp Duties (2025 Budget) (Amendment) Act 2024 (No. 20 of 2024, in
operation 1 January 2025; certified copy on treasury.gov.pg, read through OCR), Schedule 1 Item 5 (a) (i): where
«neither he nor (if he is married) his spouse has previously owned a residential property in Papua New Guinea or
elsewhere and he is purchasing the property for use solely as his or their ... principal residence»: «Does not
exceed K700,000.00: Nil. Exceeds K700,000.00: 5% of the value in excess of K700,000.00». The 2026 National Budget
keeps the K700,000 threshold. Read on a `home` purchase marked `firstHome`. The rest of Schedule 1 Item 5 (the
general bands) could still not be read in the Act itself: those rates stay as the Commission states them. -/
def pgStampFirstHome (v : Int) : Int := divR .down (5 * max 0 (v - 700000)) 100

/-- Stamp duty on the transfer of real property (2 Dec 2026). Stamp Duties Act, as stated by the Internal Revenue
Commission (irc.gov.pg, Tax information, Stamp duty): «The stamp on the transfer of real property valued at over
K140,000, is 5% of the value of the property»; 3 % for a value from K35,000 to K70,000 and 4 % from K70,000 to
K140,000; «Duty is calculated on the market value of the property»; «Duty is payable by the purchaser or the person
deemed to be the purchaser». The Commission's page refused direct reading on 2 Dec 2026 (three refusals): the words
are as that page is indexed, and the Act's schedule was not read. The rate of the band applies to the whole value;
the base is the price, or the assessed value where higher. A transfer below K35,000 is not computed (its rate is
not in the text held) and is listed. The 2 % rate for development licences is not applied. -/
def pgStampRate (v : Int) : Int := if v > 140000 then 5 else if v > 70000 then 4 else if v ≥ 35000 then 3 else 0

def stampTransfer26 : Family :=
  { name := "4400 Stamp duty on the transfer of real property", covers := [.transactions],
    run := fun _ g _ =>
      g.purchases.zipIdx.filterMap fun (p, i) =>
        if !p.kind.isRealEstate then none else
        let v := max p.price p.assessed
        let first := p.kind == .home && p.firstHome
        let due := if first then pgStampFirstHome v else divR .down (pgStampRate v * v) 100
        if due ≤ 0 then none else
        some (flatCharge .transactions "Stamp duty, transfer of real property" due (event := s!"purchase {i + 1}") (base := v)
          (statute := "Stamp Duties Act (Internal Revenue Commission, Stamp duty): 5 % of the value above K140,000, 4 % from K70,000, 3 % from K35,000; payable by the purchaser")) }

def stampNotes26 (g : CanonGlobal) : List String :=
  if g.purchases.any (fun p => p.kind.isRealEstate && max p.price p.assessed < 35000 && !(p.kind == .home && p.firstHome)) then
    ["4400 Stamp duty on the transfer of real property: a transfer below K35,000 is not computed (rate not in the text held)"] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pgStampFirstHome 400000 == 0
#guard pgStampFirstHome 1000000 == 15000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((stampTransfer26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 400000 }] } []).map (·.due)) == [20000]
#guard ((stampTransfer26.run [] { id := "h", household := { id := "h" }, purchases := [{ kind := .home, price := 100000 }] } []).map (·.due)) == [4000]

def model : GlobalModel :=
  { PgGlobal.model.forYear plan with
    families := (PgGlobal.model.forYear plan).families ++ [stampTransfer26],
    unsupported := fun args g => (PgGlobal.model.forYear plan).unsupported args g ++ stampNotes26 g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (PgGlobal.model.families.filter plan.isUnknown).map (·.name) == []
#guard model.year == 2026

-- provenance: property (L057 reviewer D13: on the base and year models, picking a family by its typed id selects exactly the families its printed name did)
#guard PgGlobal.model.families.all fun f => (f.name == "1100 Withholding on resident individuals' dividends and interest (reviewer Y3)") == (f.id == some PgGlobal.FamilyIds.fam1100WithholdingOnResidentIndividualsD)
#guard model.families.all fun f => (f.name == "1100 Withholding on resident individuals' dividends and interest (reviewer Y3)") == (f.id == some PgGlobal.FamilyIds.fam1100WithholdingOnResidentIndividualsD)
end PgGlobal.Y2026

namespace PgGlobal
open TaxKernel TaxKernel.Global

/-- Papua New Guinea with its tax years: 2025 (the released model, unchanged) and 2026. -/
def dated : DatedModel := { base := model, years := [Y2026.model] }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem dated_base : dated.base = model := rfl

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- For every 2025 line the dated exe prints the 2025 model's line, byte for byte. -/
theorem dated_line_2025 (args : List String) (line : String) (h : Line2025 line) :
    yearsLine dated.base dated.forYear args none line = globalLineV29 model args line :=
  DatedModel.line_2025 dated args line h

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard modelledYears dated.forYear == [2025, 2026]

end PgGlobal
