import ThTax.Basic

/-! # Thailand 2026: personal income tax and the employee social security contribution

Revenue Code s. 42 bis (50 %, max 100,000), s. 47 (1) (60,000 / 60,000 / 30,000 + 30,000), s. 48 (1)-(2) and the rate
schedule read on the RD consolidated ss. 38-64 page updated 17-11-2026: identical to the 1.x (research th.json pit, agent
D, A); no Revenue Code Amendment Act after No. 52 (B.E. 2562). Social Security Act s. 33 contribution wage: the
กฎกระทรวง of B.E. 2568 raises the ceiling from 15,000 to 17,500 baht a month from 1 January 2026 (floor 1,650 kept;
rate 5 % not re-read; values from secondary sources, regulation title official on sso.go.th: B). `out26` is the 1.x
`ThTax.out` with that ceiling; nothing else changes. Builder 3. -/

namespace ThGlobal.Y2026.Pit
open TaxKernel ThTax

def ssMonthly26 (m : Int) : Int := divR .halfUp (500 * max 1650 (min m 17500)) BP
def socialSecurity26 (a : Adult) : Int :=
  if a.wages ≤ 0 ∨ a.age < 15 then 0 else 12 * ssMonthly26 (a.wages / 12)

def out26 (c : HouseholdLine) : Out :=
  let w5 := (c.bool? "w5Contrib").getD true
  let excluded := ThTax.section4Excluded c
  let ssOf (a : Adult) : Int := if w5 && !excluded then socialSecurity26 a else 0
  let idx := List.range c.adults.length
  let assess (a : Adult) (i : Nat) : Int := pos a.wages + pos a.selfEmployment + pension40_1 c a i + separation40_1 c i + dividendAnnualIncomeFor c i + foreignRemittedFor c i
  let top : Nat := match c.adults with
    | [a0, a1] => if assess a1 1 > assess a0 0 then 1 else 0
    | _ => 0
  -- Code47(2),57ฉ: "สามีภริยาต่างฝ่ายต่างมีเงินได้"; ordinary taxable
  -- interest belongs to its recipient, including each equal share. Both2025/2026;
  -- RD5937 version17-11-2026, SHA/source and operative words in owners/TH/FIXES.md.
  let hasIncome (a : Adult) (i : Nat) : Bool := assess a i + pos (interestShare c i) > 0
  let familyAllowancesClaimed := (c.bool? "thFamilyAllowancesClaimed").getD true -- Revenue Code s. 47(1)(ข)–(ค).
  let person (a : Adult) (i : Nat) : Int × Int :=
    let others := (c.adults.zip idx).filter (fun (_, j) => j ≠ i)
    -- Revenue Code s. 47(1)(ข): "สามีหรือภริยาของผู้มีเงินได้ 60,000 บาท".
    -- Marriage is required in 2025 and 2026 (RD 5937, updated 17-11-2026; owners/TH/FIXES.md).
    let sp := if familyAllowancesClaimed ∧ c.isCouple ∧ c.married ∧ others.all (fun (b, j) => !hasIncome b j) then spouseAllowance else 0
    let ch := if familyAllowancesClaimed ∧ i = top then childrenAllowance (c.children.map (·.age)) 2026 (childDeductionExclusions c 2026) (childHigherEducation c) (childCourtCapacity c) else 0
    let employmentIncome0 := pos a.wages + pension40_1 c a i + separation40_1 c i -- Code40(1),42bis; Code47(1)(ฌ) contribution basis unchanged.
    -- 30 Nov 2026: MR126 cl. 2 (72) (กฎกระทรวง ฉบับที่ 257, held exchange/law/TH/th_rd_mr126_adj16.html): income received in the
    -- tax year by a resident aged 65 or more is exempt up to 190,000 baht; taken from section 40(1) income first, then the rest.
    let elder : Int := if a.age ≥ 65 then 190000 else 0
    let exE := min elder employmentIncome0
    let employmentIncome := employmentIncome0 - exE
    let seAfter := pos a.selfEmployment - min (elder - exE) (pos a.selfEmployment)
    let base := employmentIncome - expenseDeduction employmentIncome + seAfter + ownedBuildingRentNet c
    let net := base - personal - sp - ch - ssOf a - qualifiedHomeLoanInterestFor c i - assessedHomeLoanInterestFor c i + dividendAnnualIncomeFor c i + foreignRemittedFor c i -- Code47(1)(ซ), MR126(53), Code47bis gross-up, Code41p2, Code48(1).
    -- 2 Dec 2026: Revenue Code s. 47(7): donations up to 10 % of what is left after the allowances of (1)-(6).
    let net := net - (if i = top then min (pos c.charitable) (pos net / 10) else 0)
    let intr := interestShare c i
    -- Code48(2): rental gross stays in the non-employment minimum-tax basis.
    let t := incomeTaxWithInterest net (pos a.selfEmployment + ownedBuildingRentGross c + dividendAnnualIncomeFor c i + foreignRemittedNonEmpFor c i) intr
      (c.bool? "thInterestSeparateElection")
    -- Code48(1),48(3)(a): inclusion reports interest unless the separate tax is elected.
    (t - dividendAssessmentCreditFor c i, pos (if (c.bool? "thInterestSeparateElection") == some true then net else net + intr))
  let rs := (c.adults.zip idx).map fun (a, i) => person a i
  Out.make c "TH" "THB" (sumInts (rs.map (·.1))) (employeeSocial := sumInts (c.adults.map ssOf))
    (detail := [Out.d "taxableIncome" (sumInts (rs.map (·.2))),
      Out.dStr "note" "interest: included under section48(1) unless an eligible section48(3)(a) separate-tax election is confirmed. Confirmed single-taxpayer owned-building standard rental expenses are included; self-employment is net of section40(8) expenses."])
    (unsupported := pensionContributionReliefUnsupported c ++
      (if ["thInterestOwnerIndex", "thHomeLoanInterestOwnerIndex", "thDividendOwnerIndex"].any (fun key => adultOwnerDeclared c key && !(declaredAdultOwner c key).isSome) then ["income or mortgage owner: declared adult index is invalid; recipient/claimant attribution unresolved"] else []) ++
      (if c.adults.any (fun a => a.wages > 0) ∧ !w5 ∧ !excluded then ["employee social security contributions and their s. 47 (1) (ฌ) deduction: ministerial regulations on rate and wage base not reached"] else []) ++
      (if c.dividends ≠ 0 && !dividendCreditAssessmentSupported c then ["dividends: annual credit requires confirmed eligible Thai-company income, recipient status and actual single company tax rate; other dividend classes and allocation are unresolved"] else []) ++
      (if c.rentalIncome ≠ 0 ∧ ownedBuildingRentSupported c = false then ["rent: owned-building standard expenses require confirmation and one taxpayer; other assets, subletting, proved actual expenses and allocation between taxpayers are not computed (Decree11s5)"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains: depend on the asset (listed shares exempt; property s. 48 (4)); not modelled"] else []) ++
      (if (c.adults.zip idx).any (fun (a, i) => a.pension != 0 && (a.pension < 0 || (!(pensionClassified c i) && !(pensionExempt c i)))) then ["pensions: ordinary section40(1) treatment assumed without a specific exemption class; source/treaty and other exemption or age-relief conditions unresolved"] else []) ++
      (if c.adults.any (fun a => a.selfEmployment > 0) then ["s. 48 (2) minimum tax: assessable (gross) non-salary income is taken as the self-employment input, which the model also treats as net of expenses"] else []) ++
      (if c.adults.any (fun a => a.wages > 0) ∧ w5 ∧ !excluded then ["2026: social security wage ceiling 17,500 baht a month (กฎกระทรวง B.E. 2568; values from secondary sources); rate 5 % not re-read"] else []))

def k26 : Country :=
  { ThTax.country with
    year := "2026"
    compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "Revenue Code ss. 42 bis, 47 (1), 48 (1)-(2) and schedule as on the RD consolidated ss. 38-64 page updated 17-11-2026 (A, reviewer D); social security wage ceiling 17,500 baht a month from 1.1.2026 (กฎกระทรวง B.E. 2568, B); Y2026/Pit.lean (builder 3)"

/- Ceiling: 20,000 a month pays 875 in 2026 (750 in 2025); 10,000 a month pays 500 in both; floor 1,650 kept. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ssMonthly26 20000 = 875 ∧ ssMonthly 20000 = 750
#guard ssMonthly26 17500 = 875 ∧ ssMonthly26 10000 = 500 ∧ ssMonthly 10000 = 500
#guard ssMonthly26 1000 = 83 ∧ ssMonthly 1000 = 83
def hHi : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 600000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hHi).employeeSocial = 10500 ∧ (ThTax.country.computeWith [] hHi).employeeSocial = 9000
/- The tax moves only through the larger deduction: 600,000 - 100,000 - 60,000 - 10,500 = 429,500 in 2026. -/
#guard (k26.computeWith [] hHi).incomeTax = progressive 429500
#guard (ThTax.country.computeWith [] hHi).incomeTax = progressive 431000
def hLo : HouseholdLine := { id := "a", adults := [{ age := 40, wages := 120000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hLo).incomeTax = (ThTax.country.computeWith [] hLo).incomeTax ∧
  (k26.computeWith [] hLo).employeeSocial = (ThTax.country.computeWith [] hLo).employeeSocial
def hSe : HouseholdLine := { id := "a", adults := [{ age := 40, selfEmployment := 800000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hSe).incomeTax = (ThTax.country.computeWith [] hSe).incomeTax

/- "Contributions are levied at the rate of 5% of the monthly salary of each employee, subject to a maximum levy per employee of THB 875 per month." (PwC Thailand, Corporate - Other taxes, last reviewed 24 Aug 2026). 5% x 17,500 = 875; 5% x 10,000 = 500. The 1,650 floor is not stated by PwC and is not settled here. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Thailand, 2026)
#guard ssMonthly26 100000 == 875 && ssMonthly26 17500 == 875 && ssMonthly26 10000 == 500

end ThGlobal.Y2026.Pit
