import UsGlobal.Y2026.Pit.TaxCode.Individual.Form1040
import UsGlobal.Y2026.Pit.TaxCode.Individual.PriorYears
import UsGlobal.Y2026.Pit.Compare.Canon

/-!
# United States, tax year 2025: the canonical household on the existing Form 1040 model

The income tax is `TaxCode26.Individual.form1040`, the model in `wt/publish/lean-proofs/TaxCode/Individual` (copied
here unchanged; hashes in `refs/us_sources.sha256`): regular tax, AMT, credits, self-employment tax, the additional
Medicare tax (§§3101(b)(2), 1401(b)(2)) and the net investment income tax (§1411), as amended by Pub. L. 119-21.

This file adds only what the model's output leaves out:
* the employee's share of FICA on wages (§3101(a), (b)(1)), which the model computes only inside the additional child
  tax credit (`ficaEmployee`) and does not report;
* rents in the §1411 base (§1411(c)(1)(A)(i)), which the model's `Household` has no field for.

How the household is put on returns (the comparison's choices for the US):
* married: one joint return (§6013); one adult: head of household with a child (§2(b)), single otherwise;
* two unmarried adults: two returns, the children with the first adult (head of household), the second single;
  household investment and rental income, gifts and pension contributions split equally (first return gets the odd
  dollar);
* dividends are qualified dividends and gains are long-term (the contract: "long-held listed shares");
* rents are net rental income (Schedule E) carried in `otherIncome`; gifts are cash gifts to public charities
  (itemized, §170); pension contributions are traditional IRA contributions (§219) by people who are not active
  participants; pensions are fully taxable private pensions (no Social Security benefits).
-/

namespace Compare26.Us
open TaxCode26.Individual Lean

/-- Social Security Act §230 contribution and benefit base for 2025: $176,100 (SSA, "Cost-of-Living Increase and
Other Determinations for 2025", 89 FR 85276, 25 October 2024: "The OASDI contribution and benefit base is $176,100").
§3121(a)(1): remuneration above it paid by one employer in a year is not "wages" for §3101(a). -/
-- Y2026: SSA, Cost-of-Living Increase and Other Determinations for 2026 (FR 2025-19763): $184,500
def wageBase : Int := 184500

/-- **IRC §3101(a).** "a tax equal to 6.2 percent of the wages (as defined in section 3121(a)) received by the
individual". One employer per person; exact, rounded to the nearest dollar. -/
def oasdi (w : Int) : Int := roundDollar (62 * max 0 (min w wageBase)) 1000

/-- **IRC §3101(b)(1).** "1.45 percent of the wages ... received by the individual" (the 0.9% of §3101(b)(2) above
$200,000 is the additional Medicare tax, which the model computes on Form 8959 and the contract lists as a surtax). -/
def hospital (w : Int) : Int := roundDollar (145 * max 0 w) 10000

/-- Employee FICA of one person. -/
def fica (w : Int) : Int := oasdi w + hospital w

/-- **IRC §1411(a)(1), (c)(1)(A)(i).** 3.8% of the lesser of net investment income ("gross income from interest,
dividends, annuities, royalties, and rents", and net gain) and modified AGI over the threshold. The model's
`A.netInvestmentIncomeSigned` has no rents; this adds the rents the adapter carries in `otherIncome`, before the floor at
zero, so that an allowed capital loss is set off against rents too. Same rounding as `A.niit`. -/
-- 26 U.S.C. §§ 1411(c)(1)(B), 163(d)(1): reduce net investment income by properly allocable allowed investment interest deduction
def niitWithRents (h : Household) (agi rents : Int) (invDed : Int := 0) : Int :=
  roundDollar (38 * min (max 0 (A.netInvestmentIncomeSigned h + max 0 rents - max 0 invDed)) (max 0 (agi - A.niitThreshold h.filing))) 1000

-- provenance: statute (IRC §§ 1211 (b), 1411 (c)(1)(A)(i), (B); 26 CFR 1.1411-4(f)(4)(i)): rents of 20,000 and a capital loss
-- of 10,000, of which 3,000 is allowed: 3.8 % of 17,000
#guard niitWithRents { filing := .single, head := { age := 40 }, wages := 300000, otherIncome := 20000, shortTermGains := -10000 } 317000 20000 == 646

/-- The year whose limits the optional inputs use. -/
def xYear : Nat := 2026
def xP : Compare.Extra.YP := Compare.Extra.yp xYear

/-- Form W-2 box 1 wages of one adult: wages, tips (§ 3401(f)) and overtime pay, less elective deferrals excluded by
§ 402(g) and § 457(a) and cafeteria-plan HSA contributions (§ 106(d), § 125), plus a minister's rental allowance
above the § 107 exclusion. Without the optional inputs: `wages`. -/
-- IRC 415(c)(1)(B),(3)(A): "100 percent of the participant's compensation",
-- meaning compensation "from the employer for the year". Pension distributions
-- and section 83 property amounts are excluded by 26 CFR 1.415(c)-2(c)(1)-(2).
-- IRC 402(b)(1) applies "in accordance with section 83": qualification failure
-- alone establishes neither vesting nor taxable wages. Same rule in 2025/2026.
def employerPlanWithoutCompensation (a : Adult) : Bool :=
  let se := a.selfEmployment + a.x.guaranteedPayments + (if a.x.limitedPartner then 0 else a.x.partnershipShare)
  let cash := a.wages + a.x.tips + a.x.overtimePremium
    + Compare.Extra.pos a.x.ministerHousingAllowance - Compare.Extra.ministerExcluded a.x
  -- IRS Rev.Proc.2021-30 section6.06(2): a certified employer allocation corrected in trust is not paid cash.
  !Compare.Extra.employerPlanCorrectionInTrust a.x && !a.x.employerPlanVestedNonexempt && a.x.employerPlanContributions > 0 && cash ≤ 0 && se ≤ 0

-- IRC 415(c)(1)(A)-(B),(3)(A), 402(b)(1), 83(a); 26 CFR 1.415(c)-2(b),(c)(1):
-- Held law: exchange/law/US/us_usc2024_415.html (sha256=2e6417b4aa6fe0cf7df984d680939f2920c7fc18869045a0df323192043619b1):
--   26 U.S.C. § 415(c)(1): annual additions may not exceed the lesser of the indexed dollar limit
--   (2025: $70,000 per IRS Notice 2024-80, exchange/law/US/us_n_24-80.pdf, sha256=cbf7843c9c25317455e0373ad70381a13b80ab3dd2ff777f05d1d84ed22e59ad;
--    2026: $72,000 per IRS Notice 2025-67, exchange/law/US/us_n_25-67.pdf, sha256=1eea8f141b0cddd182f9f09b3bc8ffad683d27ceb806dfc6da126811dc0a1f8d)
--   or "100 percent of the participant's compensation".
-- Conditions: (1) annual additions exceed lesser of indexed dollar cap or 100% of § 415(c)(3) compensation [modelled];
-- (2) nonexempt trust & substantially vested interest under § 402(b)(1)/§ 83(a) [input flag employerPlanVestedNonexempt];
-- (3) EPCRS in-trust correction [input flag employerPlanExcessCorrectedInTrust];
-- (4) zero-compensation case already reported by employerPlanWithoutCompensation [excluded to avoid duplicate notice].
def employerPlanExceeds415 (a : Adult) : Bool :=
  !Compare.Extra.employerPlanCorrectionInTrust a.x && !a.x.employerPlanVestedNonexempt
    && !employerPlanWithoutCompensation a
    && Compare.Extra.employerPlanExcess415 xP a.wages a.selfEmployment a.x > 0

def boxWages (a : Adult) (law : Nat := 0) : Int :=
  a.wages + a.x.tips + a.x.overtimePremium - Compare.Extra.excludedDeferrals xP a.age a.x
    - Compare.Extra.hsaExcludedSalary xP a.age a.x + Compare.Extra.pos a.x.ministerHousingAllowance
    - Compare.Extra.ministerExcluded a.x + Compare.Extra.section83Income a.x law
    + Compare.Extra.nonexemptEmployerPlan xP a.wages a.selfEmployment a.x
    -- IRC402(a),(b)(1),83(a): an employer allocation alone is neither an
    -- "amount actually distributed" nor vested property in a nonexempt trust.
    -- Official2024Code402 SHA256eaca514317173d22ff550175c117634828dc4cd7b92a0615d7abfc552f6b77c6;
    -- 83 SHA256cecdf95d9db415339bb823e04e059c582b71211b19c5f92812b2d1fa85eb4cd6,read2026-11-28.
    -- No current salary or taxable vesting is inferred from missing415 compensation;
    -- the allocation remains unresolved in both2025 and2026.

/-- Wages for FICA (26 U.S.C. §§ 3101(a)-(b), 3121(a)): elective deferrals stay in (§ 3121(v)(1)(A)), cafeteria-plan HSA contributions do
not (§ 3121(a)(5)(G)); a minister's pay is not FICA wages (§ 3121(b)(8)(A)), while a non-minister's cash housing allowance is (§ 3121(a)). -/
def ficaWages (a : Adult) (law : Nat := 0) : Int :=
  -- IRC3121(a),(b)(8)(A),(q): "tips received by an employee ... shall be considered remuneration";
  -- covered employment includes its declared wages, tips and overtime, distinct from ministry service.
  if a.x.minister then Compare.Extra.pos (Compare.Extra.ministerCoveredWages
    (a.wages + a.x.tips + a.x.overtimePremium) a.x
    - Compare.Extra.hsaExcludedSalary xP a.age a.x)
  else a.wages + a.x.tips + a.x.overtimePremium - Compare.Extra.hsaExcludedSalary xP a.age a.x
    + Compare.Extra.pos a.x.ministerHousingAllowance + Compare.Extra.section83Income a.x law
    + Compare.Extra.nonexemptEmployerPlan xP a.wages a.selfEmployment a.x
    -- IRC3121(a),402(b)(1),83(a): no remuneration/vested nonexempt property
    -- is established solely by the employer allocation; declared salary and
    -- separately declared taxable section83 vesting remain in the base.
    -- Official2024Code402/83 hashes cited at boxWages;both2025/2026.

/-- A minister's net earnings from self-employment (26 U.S.C. §§ 1402(a)(8), (c)(4), 83(a), 457A(a)): active ministerial compensation (including vested property/nonqualified deferred compensation) and the whole rental allowance. -/
def ministerSeBase (a : Adult) (law : Nat := 0) : Int :=
  -- IRC1402(a)(8),(c)(4),3121(q): ministry cash excludes declared covered-job wages, tips and overtime;
  -- active housing enters SECA, while post-retirement housing is excluded.
  if a.x.minister then a.wages + a.x.tips + a.x.overtimePremium
    - Compare.Extra.ministerCoveredWages (a.wages + a.x.tips + a.x.overtimePremium) a.x
    + Compare.Extra.ministerActiveHousing a.x
    + Compare.Extra.section83Income a.x law
    + Compare.Extra.nonexemptEmployerPlan xP a.wages a.selfEmployment a.x else 0

/-- Self-employment income: a general partner's distributive share and guaranteed payments are net earnings from
self-employment; a limited partner's share is not (§ 1402(a)(13)); an S corporation share never is. -/
def seOf (a : Adult) : Int :=
  a.selfEmployment + a.x.guaranteedPayments + (if a.x.limitedPartner then 0 else a.x.partnershipShare)

/-- IRC 1402(a),(a)(8),(12),(b): combine each person's ordinary and ministry
net earnings before the $400 floor, 92.35% factor and one OASDI ceiling.
"gross income derived by an individual from any trade or business ... less the deductions".
Official 2024 Code SHA256 557324ea7bd53515f953997ceaf912a1f161fe9d2daf8084315adc842a800275;
these nonindexed rules apply in 2025 and 2026. The existing household contract
attributes its aggregate general business result to the head; ministry pay
remains attributed to each specified adult. -/
def seWithMinistry (computeSE : Int → Int → Int) (generalHead generalSpouse : Int)
    (people : List Adult) (law : Nat) : Int :=
  match people with
  | [] => computeSE generalHead 0
  | [head] => computeSE (generalHead + ministerSeBase head law) (ficaWages head law)
  | head :: spouse :: rest =>
    computeSE (generalHead + ministerSeBase head law) (ficaWages head law)
      + computeSE (generalSpouse + ministerSeBase spouse law) (ficaWages spouse law)
      + rest.foldl (fun acc p => acc + computeSE (ministerSeBase p law) (ficaWages p law)) 0

/-- Pass-through income outside self-employment income (a limited partner's share, an S corporation share, § 1366);
a loss from an activity in which the owner does not materially participate is passive and not allowed against other
income (§ 469(a), (c)(1)). -/
def passThrough (a : Adult) : Int :=
  let s := (if a.x.limitedPartner then a.x.partnershipShare else 0) + a.x.sCorpShare
  if a.x.materialParticipation then s else Compare.Extra.pos s

/-- § 1411(c)(1)(A)(iii), (c)(2): income from a trade or business that is a passive activity of the owner is net
investment income (items in net earnings from self-employment are not, (c)(6)). -/
def passiveBusiness (a : Adult) : Int :=
  if a.x.materialParticipation then 0
  else Compare.Extra.pos ((if a.x.limitedPartner then a.x.partnershipShare else 0) + a.x.sCorpShare)

def mkHousehold (filing : Filing) (people : List Adult) (kids : List Child)
    (interest dividends gains rents gifts pc : Int) (hx : Compare.Extra.HouseX := {})
    (year : Nat := 2026) : Household :=
  let head := people.headD {}
  let spouse := people.tail.head?
  let sumP (f : Adult → Int) : Int := people.foldl (fun a p => a + f p) 0
  let mfs := filing == .mfs
  let og := Compare.Extra.oilGasNet hx
  -- 26 U.S.C. §§ 1(h)(1)(E), (6)(A), 1411(c)(1)(A)(iii): standalone unrecaptured § 1250 gain is long-term capital gain when capitalGains is omitted
  let ltgBase := if gains == 0 && hx.unrecaptured1250Gain > 0 then hx.unrecaptured1250Gain else gains
  let invInc := interest + Compare.Extra.bondInterestTaxable hx + Compare.Extra.pos hx.shortTermGains + Compare.Extra.pos (Compare.Extra.insuranceIncomeTaxable hx)
  let h0 : Household :=
    { filing := filing, head := { age := head.age }, spouse := spouse.map fun s => ({ age := s.age } : Person),
      dependents := kids.map fun k => ({ age := k.age } : Dependent),
      wages := sumP (fun p => boxWages p hx.law),
      wagesSpouse := (match spouse with | some s => boxWages s hx.law | none => 0),
      seIncome := sumP seOf + Compare.Extra.activityBusiness hx + (if hx.oilGasWorkingInterest then og else 0),
      -- 26 U.S.C. §§ 1401(a)-(b), 1402(b)(1)-(2), 164(f)(1): per-individual self-employment income for tax year 2026
      -- (us_usc2024_1402.html SHA256 557324ea7bd53515f953997ceaf912a1f161fe9d2daf8084315adc842a800275)
      seIncomeSpouse := if year >= 2026 then (match spouse with | some s => seOf s | none => 0) else 0,
      taxableInterest := interest + Compare.Extra.bondInterestTaxable hx,
      taxExemptInterest := Compare.Extra.exemptInterest hx,
      ordinaryDividends := dividends, qualifiedDividends := dividends,
      shortTermGains := hx.shortTermGains,
      longTermGains := ltgBase + sumP (fun p => if p.x.employerStockSoldSameYear then
        Compare.Extra.pos (p.x.lumpSumEmployerStockValue - p.x.lumpSumEmployerStockBasis) else 0),
      niitExcludedPlanGain := sumP (fun p => if p.x.employerStockSoldSameYear then
        Compare.Extra.pos (p.x.lumpSumEmployerStockValue - p.x.lumpSumEmployerStockBasis) else 0),
      -- 26 U.S.C. §§ 61(a)(10), 402(a), 408(d)(1): pensions and retirement distributions included in gross income
      pensions := Compare.Extra.pos hx.retirementIncome + sumP (fun p => p.pension + Compare.Extra.pos p.x.lumpSumEmployerStockBasis),
      iraDistributions := sumP (fun p => p.x.iraDistributions + Compare.Extra.conversionTaxable p.x
        + Compare.Extra.pos p.x.inheritedIraDistribution),
      socialSecurity := sumP (fun p => p.x.socialSecurity),
      unemployment := hx.unemployment,
      netRentalIncome := Compare.Extra.residenceRentTaxable hx,
      netPassiveIncome := sumP passiveBusiness + (if hx.oilGasWorkingInterest then 0 else Compare.Extra.pos og),
      otherIncome := sumP passThrough + sumP (fun p => Compare.Extra.pos p.x.hsaNonMedicalDistributions)
        + sumP (fun p => Compare.Extra.excessAnnualAdditions xP p.x) + Compare.Extra.residenceRentTaxable hx
        + Compare.Extra.insuranceIncomeTaxable hx + Compare.Extra.activityOther hx
        + (if hx.oilGasWorkingInterest then 0 else Compare.Extra.pos og)
        + sumP (fun p => Compare.Extra.puertoRicoIncluded p.x),
      qbi := sumP (fun p => (if p.x.limitedPartner then p.x.partnershipShare else 0) + p.x.sCorpShare
        - p.x.guaranteedPayments),
      iraContributions := pc,
      activeParticipant := people.any (fun p => p.x.activePlanParticipant || p.x.deferrals401k > 0
        || p.x.employerPlanContributions > 0 || p.x.afterTaxPlanContributions > 0),
      hsaContributions := sumP (fun p => Compare.Extra.hsaDeductible xP p.age p.x),
      studentLoanInterest := hx.studentLoanInterest, educatorExpenses := hx.educatorExpenses,
      -- 26 U.S.C. § 225(c)(1) (Pub. L. 119-21 § 70202); 29 U.S.C. § 207(a)(1): FLSA required half-time increment above regular rate cannot exceed 1/3 of cash compensation
      qualifiedTips := sumP (fun p => p.x.tips),
      qualifiedOvertime := sumP (fun p => min (Compare.Extra.pos p.x.overtimePremium)
        (roundDollar (Compare.Extra.pos p.wages + Compare.Extra.pos p.x.tips + Compare.Extra.pos p.x.overtimePremium) 3)),
      carLoanInterest := hx.carLoanInterest, stateLocalTaxes := (if Compare.Extra.preLaw hx.law 2018 then 0 else hx.stateLocalTaxesPaid
        + Compare.Extra.pos (hx.stateIncomeTaxPaid - sumP (fun p => p.x.ptetCredit))),
      mortgageInterest := Compare.Extra.qualifiedResidenceInterest hx mfs
        + (if Compare.Extra.preLaw hx.law 2018 then Compare.Extra.pos hx.stateLocalTaxesPaid else 0)
        + min (Compare.Extra.pos hx.investmentInterestPaid) (Compare.Extra.pos invInc),
      charitableCash := gifts + Compare.Extra.easementDeduction hx + Compare.Extra.crtDeduction hx, medicalExpenses := hx.medicalExpenses, childCareExpenses := hx.childCareExpenses,
      qualifiedTuition := (if kids.isEmpty then [] else hx.tuition)
        ++ (if hx.ownQualifiedTuition > 0 then [hx.ownQualifiedTuition] else []),
      retirementContributions := sumP (fun p => Compare.Extra.excludedDeferrals xP p.age p.x -- IRC §25B(d)(1): only elective deferrals/IRA, not employer DB funding
        + Compare.Extra.pos p.x.rothIraContribution + Compare.Extra.pos p.x.nondeductibleIraContribution
        + Compare.Extra.pos p.x.afterTaxPlanContributions),
      marketplacePremium := hx.marketplacePremium, benchmarkPremium := hx.benchmarkPremium }
  -- IRC 164(f), 1402(a)(12),(b)(1): replace the general-business-only
  -- half-tax deduction by the deduction on combined earnings, without duplication.
  let halfAdjustment := if people.any (fun p => p.x.minister) then
    seWithMinistry A.halfSeTaxCore (A.headSeIncome h0) h0.seIncomeSpouse people hx.law - A.halfSeTax h0 else 0
  let h0 := { h0 with otherIncome := h0.otherIncome - halfAdjustment }
  let rep := people.any (fun p => p.x.realEstateProfessional)
  -- IRC 469(a)(1),(c)(2),(d)(1),(i)(1)-(3): canonical and optional rental
  -- amounts share the passive-loss limit. "The aggregate amount ... shall not
  -- exceed $25,000", reduced by "50 percent" of modified AGI above "$100,000".
  -- Official 2024 Code, us_usc2024_469.html SHA256
  -- 91ccd3c2936c45f9a60da9fbfe2c0fcba06353f7dd755ac0574a4d4af625f175.
  -- These nonindexed provisions apply in both 2025 and 2026.
  let rentalTotal := rents + hx.rentalNet
  if rentalTotal == 0 then h0 else
  let nonpassive := Compare.Extra.rentalNonpassive hx rep
  -- IRC 469(d)(1),(j)(10), 280A(c)(5),(d): losses offset other passive
  -- income, but personal-residence use "shall not be taken into account"
  -- under section 469. The residence input denotes use under 280A(d).
  let passiveOffset := if nonpassive then 0 else min (Compare.Extra.pos (-rentalTotal))
    (Compare.Extra.pos h0.netPassiveIncome)
  -- IRC 469(i)(3)(E)(i),(iii),(iv): exclude taxable Social Security, restore
  -- IRA/student-loan deductions, and disregard the net passive/rental loss.
  let magiHouse := { h0 with socialSecurity := 0, iraContributions := 0, studentLoanInterest := 0 }
  let rh := { hx with rentalNet := rentalTotal + passiveOffset }
  let rNet := Compare.Extra.rentalOnReturn rh rep mfs (A.agi magiHouse - passiveOffset) - passiveOffset
  { h0 with otherIncome := h0.otherIncome + rNet,
            netRentalIncome := h0.netRentalIncome + rNet,
            -- IRC199A(c)(1): "net amount ... with respect to any qualified trade or business";
            -- (d)(1): "any trade or business other than" specified exclusions, separate from section469 passive status.
            -- Official2024Code sec199a b571dfbfcb7e02c14f7dc74e23eeb4ad6f15569d4f5edc9198acf5bc5686e2bc;
            -- definition unchanged in2025/2026 by Pub.L.119-21 sec70105. Explicit eligibility admits passive businesses.
            -- With no declaration, retain the existing nonpassive rental-business scope.
            qbi := h0.qbi + (if hx.rentalQbiEligible.getD nonpassive then rNet else 0),
            -- IRC199A(i)(2)(B),Pub.L.119-21 sec70105(b): "materially participates" applies to the2026 minimum only.
            activeQbi := if hx.rentalQbiEligible.isSome then some
              (sumP (fun p => if p.x.materialParticipation then
                (if p.x.limitedPartner then p.x.partnershipShare else 0) + p.x.sCorpShare - p.x.guaranteedPayments else 0)
              + (if hx.rentalQbiEligible.getD false && hx.rentalMaterialParticipation then rNet else 0))
              else none }

/-- One return built from the canonical household. -/
structure Ret where
  h : Household
  rents : Int
  people : List Adult
  x : Compare.Extra.HouseX := {}
  pcShare : Int := 0

def returns (c : Canon) : List Ret :=
  let fs (kids : List Child) : Filing := if kids.isEmpty then .single else .hoh
  match c.adults with
  | [a] => [{ h := mkHousehold (fs c.children) [a] c.children c.interest c.dividends c.capitalGains c.rentalIncome
                c.charitable c.pensionContributions c.hx c.year, rents := c.rentalIncome, people := [a], x := c.hx,
              pcShare := c.pensionContributions }]
  | [a, b] =>
    if c.married then
      [{ h := mkHousehold .mfj [a, b] c.children c.interest c.dividends c.capitalGains c.rentalIncome c.charitable
          c.pensionContributions c.hx c.year, rents := c.rentalIncome, people := [a, b], x := c.hx,
         pcShare := c.pensionContributions / 2 }]
    else
      let x1 := c.hx.split half1
      let x2 := c.hx.split half2
      [{ h := mkHousehold (fs c.children) [a] c.children (half1 c.interest) (half1 c.dividends)
          (half1 c.capitalGains) (half1 c.rentalIncome) (half1 c.charitable) (half1 c.pensionContributions) x1 c.year,
         rents := half1 c.rentalIncome, people := [a], x := x1, pcShare := half1 c.pensionContributions },
       { h := mkHousehold .single [b] [] (half2 c.interest) (half2 c.dividends) (half2 c.capitalGains)
          (half2 c.rentalIncome) (half2 c.charitable) (half2 c.pensionContributions) x2 c.year,
         rents := half2 c.rentalIncome, people := [b], x := x2, pcShare := half2 c.pensionContributions }]
  | _ => []

/-- Net investment income the Form 1040 model does not see (§ 1411(c)(1)): passive business income, rent of a
residence rented 15 days or more, income on a contract that is not life insurance, royalty oil and gas income and
passive rental income. -/
def niiExtra (x : Ret) : Int :=
  let hx := x.x
  let rep := x.people.any (fun p => p.x.realEstateProfessional)
  x.people.foldl (fun a p => a + passiveBusiness p) 0
    + Compare.Extra.residenceRentTaxable hx + Compare.Extra.pos (Compare.Extra.insuranceIncomeTaxable hx)
    + (if hx.oilGasWorkingInterest then 0 else Compare.Extra.pos (Compare.Extra.oilGasNet hx))
    + (if hx.rentalNet > 0 && !(Compare.Extra.rentalNonpassive hx rep) then hx.rentalNet else 0)

/-- Taxes on the return outside the Form 1040 model: (income-tax additions, self-employment tax additions).
* § 4973: 6 % of excess contributions to IRAs (§ 408A(c)(2), (3): the Roth limit with modified AGI without the
  conversion, (c)(3)(B)(i); traditional contributions above § 219(b)) and to HSAs (§ 4973(g));
* § 223(f)(4): 20 % of HSA distributions not used for medical expenses;
* § 1(h)(1)(E): unrecaptured § 1250 gain taxed at the ordinary rates but at most 25 % (the Schedule D Tax Worksheet
  order: after ordinary income, below the other gain), the regular tax rising only when it then exceeds the
  tentative minimum tax;
* § 1401 on a minister's earnings (§ 1402(a)(8)). -/
def extraTaxes (x : Ret) (l : Line) : Int × Int :=
  let p := xP
  let joint := x.h.filing == .mfj
  let mfs := x.h.filing == .mfs
  let conv := x.people.foldl (fun a q => a + Compare.Extra.conversionTaxable q.x) 0
  let magi := l.agi - conv
  let excess := x.people.foldl (fun a q =>
      let lim := Compare.Extra.iraDollarLimit p q.age
      let used := q.x.nondeductibleIraContribution > 0 || q.x.rothIraContribution > 0
      let trad := Compare.Extra.pos q.x.nondeductibleIraContribution + (if used then x.pcShare else 0)
      let rAllowed := min (Compare.Extra.rothAllowed p joint mfs magi lim) (Compare.Extra.pos (lim - trad))
      a + Compare.Extra.pos (q.x.rothIraContribution - rAllowed)
        + (if q.x.nondeductibleIraContribution > 0 then Compare.Extra.pos (trad - lim) else 0)
        + Compare.Extra.hsaExcess p q.age q.x) 0
  let excise := roundDollar (6 * excess) 100
  -- 26 U.S.C. §§ 72(t)(1), (2)(A)(i), 408(d)(1): 10% additional tax on taxable traditional IRA distributions before age 59 1/2
  let hsaAdd := x.people.foldl (fun a q => a + Compare.Extra.hsaAdditionalTax q.age q.x
    + roundDollar (10 * (if q.age < 60 then Compare.Extra.pos q.x.iraDistributions else 0)) 100
    + roundDollar (25 * Compare.Extra.rmdShortfall q.x x.x.law) 100) 0
  let u := min (Compare.Extra.pos x.x.unrecaptured1250Gain) (Compare.Extra.pos x.h.longTermGains)
  let ncg := B.netCapitalGain x.h
  let u1250 : Int := if u == 0 || ncg == 0 then 0 else
    let ti := l.taxableIncome
    let uu := min u ncg
    -- IRC 1(h)(1)(A)-(E),(3),1(j)(5), unchanged in 2025/2026:
    -- ordinary tax on the "greater of" the two bases in (A); (B) "0 percent",
    -- (C) "15 percent", (D) "20 percent", and (E) "25 percent of the excess".
    -- The (E)(ii) subtraction removes amounts already taxed under (A).
    -- Official 2024 Code section 1 SHA256
    -- 725cb94c9ca65ec6258643eda0c5c9c551efdb11dfc1ed3fac103c31d7c5ab7a.
    let f := x.h.filing
    let adjustedGain := ncg - uu
    let ordinaryBase := max (max 0 (ti - ncg))
      (min (C.sched f).e4 (max 0 (ti - adjustedGain)))
    let eligibleGain := min (max 0 ti) adjustedGain
    let zeroBase := min eligibleGain (max 0 (C.maxZeroRate f - max 0 (ti - adjustedGain)))
    let fifteenBase := min (eligibleGain - zeroBase)
      (max 0 (C.max15Rate f - (ordinaryBase + zeroBase)))
    let twentyBase := eligibleGain - zeroBase - fifteenBase
    let twentyFiveBase := max 0 (uu - max 0 (ordinaryBase + ncg - ti))
    -- IRS 2025 Schedule D Tax Worksheet lines 31,34,40,44-47: tax each
    -- slice, use the Tax Table on the ordinary base when required, and cap
    -- the sum at tax on all taxable income. Existing year tables unchanged.
    let schedD := C.line16Tax f ordinaryBase + roundDollar (15 * fifteenBase) 100
      + roundDollar (20 * twentyBase) 100 + roundDollar (25 * twentyFiveBase) 100
    let adj := min schedD (C.line16Tax f ti)
    Compare.Extra.pos (max adj (l.regularTax + l.amt) - (l.regularTax + l.amt))
  -- IRC 1402(a),(a)(8),(12),(b): one tax on combined net earnings;
  -- replace, rather than add to, the general-business-only tax already in `l`.
  let seMin := if x.people.any (fun p => p.x.minister) then
    seWithMinistry A.seTaxCore (A.headSeIncome x.h) x.h.seIncomeSpouse x.people x.x.law - l.seTax else 0
  -- `law` pre-2013: no 20 % rate on net capital gain (§ 1 (h) (1) (D) before Pub. L. 112-240)
  let pre13 : Int := if Compare.Extra.preLaw x.x.law 2013 && ncg > 0 then
      0 - roundDollar (5 * (C.qdcg x.h.filing l.taxableIncome ncg).l20) 100 else 0
  (excise + hsaAdd + u1250 + pre13, seMin)

def filingName : Filing → String
  | .single => "single" | .mfj => "mfj" | .mfs => "mfs" | .hoh => "hoh" | .qss => "qss"

structure Res where
  incomeTax : Int := 0
  niit : Int := 0
  addl : Int := 0
  fica : Int := 0
  se : Int := 0
  agi : Int := 0
  ti : Int := 0
  regular : Int := 0
  amt : Int := 0
  nonref : Int := 0
  refundable : Int := 0
  ctc : Int := 0
  actc : Int := 0
  odc : Int := 0
  eitc : Int := 0
  std : Int := 0
  itemized : Int := 0
  deduction : Int := 0
  belowTheLine : Int := 0
  filings : List String := []

def Res.add (r : Res) (x : Ret) : Res :=
  let l := form1040 x.h
  let xt := extraTaxes x l
  -- 26 U.S.C. §§ 1411(c)(1)(B), 163(d)(1): allowed Schedule A investment interest deduction reduces net investment income
  let itemizedUsed := l.itemized > l.standardDeduction || (l.standardDeduction == 0 && l.itemized > 0)
  let invDed := if itemizedUsed then min (Compare.Extra.pos x.x.investmentInterestPaid)
    (Compare.Extra.pos (x.h.taxableInterest + Compare.Extra.pos x.x.shortTermGains + Compare.Extra.pos (Compare.Extra.insuranceIncomeTaxable x.x))) else 0
  let niit := if Compare.Extra.preLaw x.x.law 2013 then 0 else niitWithRents x.h l.agi (x.rents + niiExtra x) invDed
  { incomeTax := r.incomeTax + (l.incomeTaxAfterCredits - l.refundableCredits) + xt.1, niit := r.niit + niit,
    -- IRC 1401(b)(2)(A)-(B), 1402(a)(8), 3121(b)(8)(A): all ministry earnings enter
    -- Additional Medicare as self-employment; only covered wages reduce the shared threshold.
    addl := r.addl + (if x.people.any (fun p => p.x.minister) then
      if Compare.Extra.preLaw x.x.law 2013 then 0 else
      A.additionalMedicareCore x.h.filing
        (x.people.foldl (fun acc p => acc + ficaWages p x.x.law) 0)
        (seWithMinistry (fun se _ => A.seIncome10k se) (A.headSeIncome x.h) x.h.seIncomeSpouse x.people x.x.law)
      else l.additionalMedicare),
    fica := r.fica + x.people.foldl (fun a p => a + Compare26.Us.fica (ficaWages p x.x.law)) 0,
    se := r.se + l.seTax + xt.2, agi := r.agi + l.agi, ti := r.ti + l.taxableIncome, regular := r.regular + l.regularTax,
    amt := r.amt + l.amt, nonref := r.nonref + l.nonrefundableCredits,
    refundable := r.refundable + l.refundableCredits,
    ctc := r.ctc + l.ctc, actc := r.actc + l.actc, odc := r.odc + l.odc, eitc := r.eitc + l.eitc,
    std := r.std + l.standardDeduction, itemized := r.itemized + l.itemized, deduction := r.deduction + l.deduction,
    -- IRC225(a)-(b),63(b)(6), Schedule1-A: preserve the existing separately computed deduction.
    belowTheLine := r.belowTheLine + l.belowTheLine,
    filings := r.filings ++ [filingName x.h.filing] }

/-- Employee FICA of one person with another year's contribution and benefit base (`Prior.YP.wageBase`). -/
def ficaY (wb w : Int) : Int := roundDollar (62 * max 0 (min w wb)) 1000 + hospital w

/-- One return for tax years 2022-2024 (`TaxCode26.Individual.Prior`, wages-only returns). -/
def Res.addPrior (y : Prior.YP) (r : Res) (x : Ret) : Res :=
  let l := Prior.compute y x.h
  { r with
    incomeTax := r.incomeTax + l.incomeTax
    addl := r.addl + l.addl
    fica := r.fica + x.people.foldl (fun a p => a + ficaY y.wageBase p.wages) 0
    agi := r.agi + l.agi
    ti := r.ti + l.ti
    regular := r.regular + l.regular
    nonref := r.nonref + l.ctc
    refundable := r.refundable + l.actc + l.eic
    ctc := r.ctc + l.ctc
    actc := r.actc + l.actc
    eitc := r.eitc + l.eic
    std := r.std + l.std
    deduction := r.deduction + l.deduction
    niit := r.niit + l.niit
    se := r.se + l.se
    filings := r.filings ++ [filingName x.h.filing] }

/-- The tax year: 2022-2024 by `Prior` (round 3), 2025 (and any other year) by the 2025 Form 1040 model. -/
def compute (c : Canon) : Res :=
  match Prior.yearParams? c.year with
  | some y => (returns c).foldl (Res.addPrior y) {}
  | none => (returns c).foldl Res.add {}

/-- What the 2022-2024 path does not model (it computes wages only). -/
def priorUnsupported (c : Canon) : List String :=
  match Prior.yearParams? c.year with
  | none => []
  | some _ =>
    []  -- round 5: self-employment, QBI and the saver's credit are modelled for 2022-2024 too

/-- Medicaid's income test uses the HHS poverty guidelines of the year: 2026 $15,960 for one person plus $5,680 for each
additional person (48 contiguous states and D.C.; Annual Update of the HHS Poverty Guidelines, FR Doc. 2026-00755,
15 January 2026, effective 13 January 2026); 2025 $15,650 plus $5,500. (The 2026 premium tax credit keeps the 2025
guidelines, § 36B (d) (3) (B).) -/
def fplMedicaid (n : Nat) : Int := if xYear == 2026 then 15960 + 5680 * ((n : Int) - 1) else Compare.Extra.fpl2025 n

/-- 42 U.S.C. § 1396a (a) (10) (A) (i) (VIII), (e) (14) (I): an adult in an expansion state (`medicaidCoverage`) with
modified AGI up to 133 % of the poverty line plus the 5-point disregard (138 %). -/
def medicaidEligible (c : Canon) (r : Res) : Bool :=
  c.hx.medicaidCoverage &&
    100 * (r.agi + Compare.Extra.exemptInterest c.hx) ≤ 138 * fplMedicaid (c.adults.length + c.children.length)

/-- Benefits the optional inputs ask for (zero without them):
* Medicaid for adults in an expansion state (42 U.S.C. § 1396a (a) (10) (A) (i) (VIII), (e) (14) (I)): modified AGI
  up to 133 % of the poverty line plus the 5-point disregard; valued at `medicaidValue` per adult under 65;
* SSI (42 U.S.C. §§ 1382, 1382a): the federal benefit rate (2025 $967 / $1,450 a month, 2026 $994 / $1,491, SSA
  cost-of-living notices) less countable income ($20 general and $65 earned-income exclusions, half the remaining
  earnings), nothing when countable resources exceed $2,000 ($3,000 for a couple, § 1382 (a) (3) (B));
* the Medicare income-related premium adjustments (42 U.S.C. §§ 1395r (i), 1395w-113 (a) (7)), as a negative benefit. -/
def benefitsX (c : Canon) (r : Res) : Int :=
  let hx := c.hx
  let n := c.adults.length + c.children.length
  let couple := c.married && c.adults.length == 2
  let magiM := r.agi + Compare.Extra.exemptInterest hx
  let under65 : Int := (c.adults.filter (fun p => p.age < 65)).length
  let medicaid := if medicaidEligible c r then Compare.Extra.pos hx.medicaidValue * under65 else 0
  let elig := c.adults.filter (fun p => p.x.ssiCategorical)
  let both := couple && elig.length == 2
  let fbr : Int := if xYear == 2026 then (if both then 1491 else 994) else (if both then 1450 else 967)
  let sumA (f : Adult → Int) : Int := (if both then c.adults else elig).foldl (fun a p => a + f p) 0
  -- 42 U.S.C. § 1382a(a)(2)(B), (b)(23)(A): pensions/annuities count as unearned income; interest/dividends excluded
  let unearned := sumA (fun p => p.pension + p.x.socialSecurity + p.x.iraDistributions)
    + (if both || c.adults.length == 1 then c.rentalIncome + Compare.Extra.pos hx.retirementIncome else 0)
  let earned := sumA (fun p => p.wages + p.selfEmployment)
  let cu := Compare.Extra.pos (unearned - 240)
  let left := Compare.Extra.pos (240 - unearned)
  let ce := Compare.Extra.pos (earned - 780 - left) / 2
  -- 42 U.S.C. § 1382(a)(1)(B)(ii), (2)(B), (3)(A)-(B): realized share/property proceeds retained are countable liquid resources
  let ssiRes := max hx.ssiCountableResources (Compare.Extra.pos c.capitalGains + Compare.Extra.pos hx.shortTermGains)
  let ssi := if elig.isEmpty || ssiRes > (if both then 3000 else 2000) then 0
    else Compare.Extra.pos (12 * fbr - cu - ce)
  let enrolled : Int := (c.adults.filter (fun p => p.x.medicareEnrolled)).length
  let irmaa := enrolled * 12 * Compare.Extra.irmaaMonthly xYear couple hx.medicareMagiTwoYearsBack / 100
  medicaid + ssi - irmaa

def out (c : Canon) : Out :=
  let r0 := compute c
  -- 26 U.S.C. § 36B (c) (2) (B), § 5000A (f) (1) (A) (ii): no premium tax credit for a month in which the individual
  -- is eligible for Medicaid, so the marketplace premiums are dropped when the Medicaid test is met.
  let r := if medicaidEligible c r0 && (c.hx.benchmarkPremium ≠ 0 || c.hx.marketplacePremium ≠ 0) then
      compute { c with hx := { c.hx with benchmarkPremium := 0, marketplacePremium := 0 } } else r0
  let i (x : Int) : Json := Lean.toJson x
  let unsup : List String :=
    ["state and local income taxes (not modelled; the federal return only)"] ++ priorUnsupported c
      ++ (if c.year < 2026 && c.adults.length = 2 && c.married && c.adults.all (fun p => p.selfEmployment ≠ 0) then
            ["self-employment tax per spouse (the model puts all self-employment income on the head)"] else [])
      ++ (if c.adults.any (fun p => p.pension ≠ 0) then
            ["Social Security benefits (pensions read as fully taxable private pensions)"] else [])
      ++ (if c.adults.any employerPlanWithoutCompensation then
            ["IRC 415(c)(1)(B),(3): employer plan funding with no current compensation exceeds the ordinary compensation limit. Plan qualification and tax on this allocation are incomplete: funding does not itself establish cash remuneration, an actual distribution, or taxable vested rights in a nonexempt trust under IRC402(a),(b)(1),83(a); no allocation amount is added to wages from the compensation-limit finding alone. Plan exception, correction, trust status and vested rights need further facts. Pension distributions and portfolio gains are not current employer compensation."] else [])
      ++ (if c.adults.any employerPlanExceeds415 then
            ["IRC 415(c)(1)-(3), 402(b)(1), 83(a): employer plan contributions exceed the annual-additions limit ($72,000 in 2026 or 100% of section 415(c)(3) compensation). Tax treatment of the excess is incomplete without trust and vesting status: supply employerPlanVestedNonexempt (for vested rights in a nonexempt trust) or employerPlanExcessCorrectedInTrust (for timely EPCRS in-trust correction)."] else [])
      -- IRC 107(2), 1402(a)(8): minister housing alone does not establish clergy eligibility.
      ++ (if c.adults.any (fun p => !p.x.ministerStatusKnown &&
            (p.x.ministerHousingAllowance > 0 || p.x.ministerParsonageValue > 0)) then
            ["IRC 107(2),1402(a)(8): clergy status is incomplete for minister housing input; supply minister as a Boolean. Income-tax exclusion and ministry self-employment tax require that status."] else [])
      -- 26 U.S.C. §§ 1402(a), 183(c)-(d): missing activity purpose leaves classification incomplete.
      ++ (if Compare.Extra.activityPurposeIncomplete c.hx then
            ["IRC 1402(a),183(c)-(d): activity purpose is incomplete; supply activityProfitMotive or qualifying profit history. Self-employment tax and business deductions cannot be determined from activity receipts alone."] else [])
      ++ (if c.hx.used then
            ["optional inputs: § 469 passive losses of partnerships and S corporations are not carried forward; § 469(i) modified AGI is AGI before the rental loss; the § 461(l) excess business loss limit, the § 613A(d) 65 % depletion limit, § 1(g) and the AMT treatment of unrecaptured § 1250 gain are not applied; Roth limits ignore compensation below the dollar limit"] else [])
  { id := c.id, country := "US", currency := "USD", incomeTax := r.incomeTax,
    -- 26 U.S.C. § 3101 (b) (2), § 1401 (b) (2): the Additional Medicare tax is hospital insurance tax on wages and
    -- self-employment income, booked with the employee and self-employed contributions (2100), not as income tax.
    surtaxes := [("NIIT", r.niit)], localIncomeTax := 0,
    employeeSocial := r.fica + r.se + r.addl, benefits := benefitsX c r,
    -- Y2026: the copy is the 2026 return
    detail := [("taxYear", Lean.toJson (if (Prior.yearParams? c.year).isSome then c.year else 2026)),
      ("filing", Json.arr (r.filings.map Json.str).toArray), ("agi", i r.agi), ("taxableIncome", i r.ti),
      ("standardDeduction", i r.std), ("itemized", i r.itemized), ("deduction", i r.deduction),
      ("belowTheLineDeductions", i r.belowTheLine),
      ("regularTax", i r.regular), ("amt", i r.amt), ("nonrefundableCredits", i r.nonref),
      ("refundableCredits", i r.refundable), ("ctc", i r.ctc), ("actc", i r.actc), ("odc", i r.odc),
      ("eitc", i r.eitc), ("ficaEmployee", i r.fica), ("seTax", i r.se)],
    unsupported := unsup }

/-! ## Checks -/

-- FICA at the OECD Taxing Wages 2025 average wage ($73,520): 7.65% = $5,624.28 (OECD EECSSC: 5,624).
-- At the wage base: 6.2% of $176,100 = $10,918.20; above it only the 1.45% grows.
-- The model's own `ficaEmployee` (rounded down, both spouses) agrees at this wage.
end Compare26.Us

-- B7 statute tests: begin (dollars, 2026; expected values by arithmetic from the anchored 2026 HHS poverty guidelines (UsGlobal/Anchors.lean); not the model's output)
section B7Medicaid
private def b7c (s : String) : Compare26.Canon :=
  match Lean.Json.parse s with
  | .ok j => match Compare26.parseCanon j with
    | .ok c => c
    | .error _ => default
  | .error _ => default
/- 42 U.S.C. § 1396a (a) (10) (A) (i) (VIII) (income up to 133 % of the poverty line) and (e) (14) (I) (5-point
   disregard): 138 % of the 2026 HHS poverty guideline, $15,960 for one person plus $5,680 for each additional person.
   One person: 138 % x 15,960 = 22,024.80: wages 22,024 eligible, 22,025 not. Four persons: 15,960 + 3 x 5,680 = 33,000,
   138 % = 45,540: wages 45,540 eligible, 45,541 not. Outside an expansion state (no medicaidCoverage): not eligible. -/
-- provenance: statute (42 U.S.C. § 1396a (a) (10) (A) (i) (VIII), (e) (14) (I), via anchor anchor_Compare26_Us_fplMedicaid)
#guard (let c := b7c "{\"id\":\"m\",\"year\":2026,\"household\":{\"medicaidCoverage\":true,\"adults\":[{\"age\":40,\"wages\":22024}]}}"; Compare26.Us.medicaidEligible c (Compare26.Us.compute c)) == true
#guard (let c := b7c "{\"id\":\"m\",\"year\":2026,\"household\":{\"medicaidCoverage\":true,\"adults\":[{\"age\":40,\"wages\":22025}]}}"; Compare26.Us.medicaidEligible c (Compare26.Us.compute c)) == false
#guard (let c := b7c "{\"id\":\"m\",\"year\":2026,\"household\":{\"medicaidCoverage\":true,\"married\":true,\"adults\":[{\"age\":40,\"wages\":45540},{\"age\":40}],\"children\":[{\"age\":5},{\"age\":8}]}}"; Compare26.Us.medicaidEligible c (Compare26.Us.compute c)) == true
#guard (let c := b7c "{\"id\":\"m\",\"year\":2026,\"household\":{\"medicaidCoverage\":true,\"married\":true,\"adults\":[{\"age\":40,\"wages\":45541},{\"age\":40}],\"children\":[{\"age\":5},{\"age\":8}]}}"; Compare26.Us.medicaidEligible c (Compare26.Us.compute c)) == false
#guard (let c := b7c "{\"id\":\"m\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"wages\":10000}]}}"; Compare26.Us.medicaidEligible c (Compare26.Us.compute c)) == false
end B7Medicaid
-- B7 statute tests: end
