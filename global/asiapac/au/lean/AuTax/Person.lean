import AuTax.Params

/-!
# One person: taxable income, basic income tax, offsets, levies (ITAA 1997 s. 4-10)

ITAA 1997 s. 4-10(3): "Work out your income tax for the financial year using this formula:
(Taxable income x Rate) - Tax offsets", and s. 4-15(1): "taxable income = Assessable income - Deductions".
The Medicare levy is a separate tax imposed by the Medicare Levy Act 1986 and assessed with income tax (MLA s. 5;
ITAA 1936 Part VIIB); offsets reduce income tax only, except refundable offsets (ITAA 1997 s. 67-25), which are
refunded once all tax is paid.
-/

namespace AuTax

/-- One taxpayer's year, whole dollars. Investment amounts are this person's share. -/
structure Person where
  age : Nat := 40
  /-- ITAA1997s61-110(1)(a): Australian resident at any time during this incomeyear.
  Separate from distribution payment-time status and a full-year rate classification. -/
  residentDuringIncomeYear : Bool := true
  /-- Qualified ITAA1936s102AC prescribed person, under18 at income-yearend,
  not an excepted person. Declaration includes those statutory conditions. -/
  prescribedMinor : Bool := false
  /-- ITRA1986Sch11PartI ordinary assessment: no special-income component,
  primary-producer averaging or ITAA1936s160AAA rebate. Resident bothyearkeys. -/
  minorOrdinaryAssessment : Bool := false
  /-- ITAA1936ss102AD/102AE annual net eligible taxable income after allocated
  deductions, excluding excepted income; already included in assessable receipts. -/
  minorEligibleTaxableIncome : Int := 0
  wages : Int := 0
  /-- Qualified FBTAA1986s30 allowance already included in resident wages;
  ITAA1936s23L(1) excludes the fringe-benefit portion, independently of FBTvaluation.
  Other allowances and separate receipts are not this declared component. -/
  includedLivingAwayAllowance : Int := 0
  selfEmployment : Int := 0
  pension : Int := 0
  /-- `pension` is an ordinary account-based income stream from a taxed fund,
  with no untaxed fund element or capped defined-benefit income. Below age 60
  this input is its assessable component; from age 60 the whole benefit is non-assessable.
  Other pension receipts retain their ordinary income classification. -/
  taxedAccountBasedPension : Bool := false
  /-- Declared entitlement for this income year to ITAA1936 s.160AAAA rebate;
  age alone does not establish entitlement. Higher levy thresholds supported for 2025/2026. -/
  seniorRebateEntitled : Bool := false
  /-- Declared annual total net small business income eligible under ITAA1997
  ss.328-355/357/365/370: individual acting personally, eligible entity turnover
  test using "$5 million", net capital gain and ineligible personal services
  income excluded, attributable deductions already applied. Existing assessable
  receipts carry this income; this declaration is only the offset numerator.
  Prescribed persons under 18 (s.328-375) require a separate calculation. -/
  netSmallBusinessIncome : Option Int := none
  /-- Statutory annual adjusted fringe benefits total (ITAA1936 s.6(1)); declared valuation. -/
  adjustedFringeBenefitsTotal : Int := 0
  /-- HESA2003 s.154-5(4): declared net income exempt under ITAA1936 s.23AF/23AG,
  after qualifying non-capital losses/outgoings. Annual AUD; not assessable income. -/
  exemptForeignIncome : Int := 0
  /-- FAAct1999 Sch3 cl5: qualified annual target foreign income, excluding taxable
  income and employee fringe benefits; applicable netting and AUD conversion already supplied. -/
  targetForeignIncome : Int := 0
  /-- FAAct1999 Sch3 cl8: annual qualifying maintenance paid/provided for own natural,
  adopted or relationship child to another individual other than partner; valuation supplied. -/
  deductibleChildMaintenance : Int := 0
  interest : Int := 0
  /-- Cash dividends from Australian listed companies, assumed fully franked at the 30 % corporate rate. -/
  dividends : Int := 0
  /-- Declared eligible franking credit on these distributions, in cents; none retains
  the fully-franked rate convention. Entitlement conditions under s.207-145 are supplied. -/
  declaredFrankingCredit : Option Int := none
  /-- ITAA1997 ss207-70/207-75(1)(a): resident at the time of the direct distribution;
  annual taxResident=false supplies non-residence throughout the year unless the
  payment-time declaration is supplied separately. Indirect trust distributions
  and part-year residency without payment-time status need separate inputs. -/
  frankingResidentAtPayment : Bool := true
  /-- ITAA1997s207-75(2): recipient carries on Australian business at/through
  a permanent establishment as defined by the applicable treaty, or s6(1) if
  none, and this direct distribution is attributable to that establishment
  at payment. Qualified declaration, not simply foreign residence. -/
  frankingAustralianPermanentEstablishment : Bool := false
  /-- Declared direct cash portion qualified under ITAA1936s128B(3)(ga)(i)/128D:
  Australian resident company ordinary franked part, not former-exempting credit
  special cases, no s204-30(3)(c)/177EA(5)(b) determination, no128Dexcluded(2A)/(2C)/(9C)
  category. Payment-time non-residence and non-PE status must also be declared.
  Amount is part of dividends already included, not an additional receipt. -/
  nonResidentFrankedDividendCash : Int := 0
  /-- Gains on assets held at least 12 months (discount capital gains, ITAA 1997 s. 115-25). -/
  capitalGains : Int := 0
  /-- Net rent (negative: a rental loss, deductible against other income). -/
  rental : Int := 0
  /-- ITAA1997s8-1(1)(a): "incurred in gaining or producing your assessable income".
  The actual qualified borrowing cost incurred by this recipient, after all s8-1(2) exclusions.
  It reduces that individual's assessable income without changing income ownership or franking credits. -/
  investmentLoanDeduction : Int := 0
  /-- ITAA1997s995-1, total net investment loss paragraph(a): the complete annual
  positive excess of deductions attributable to financial investments over their gross income.
  A declared statutory income-test component, not an additional deduction or income receipt. -/
  financialInvestmentLoss : Int := 0
  /-- Gifts to deductible gift recipients (ITAA 1997 s. 30-15). -/
  gifts : Int := 0
  /-- Personal contributions to a complying super fund for which a deduction is claimed (ITAA 1997 s. 290-150),
  or salary-sacrificed (employer) contributions: either way concessional and reportable. -/
  superContrib : Int := 0
  /-- ITAA1997s295-160 table item1: ordinary arm's-length employer contributions
  actually accepted by a complying accumulation fund, paid in addition to cash wages.
  Excludes rollovers and non-arm's-length components; no personal deduction or salary sacrifice. -/
  employerSuperContrib : Int := 0
  /-- `true`: `superContrib` is salary-sacrificed out of `wages` (the package before the sacrifice). -/
  sacrifice : Bool := false
  /-- Appropriate hospital cover for taxpayer and relevant dependants throughout this income year. -/
  privateCover : Bool := true
  /-- Whether the caller supplied a boolean whole-year cover declaration.
  MLA1986 ss.8B-8D make appropriate cover a statutory condition. -/
  privateCoverDeclared : Bool := false
  /-- Declared whole-year prescribed person under ITAA1936 s.251U;
  no s.251VA treatment as a non-prescribed person for surcharge purposes. -/
  medicarePrescribedPerson : Bool := false
  /-- FBTAA1986 statutory annual reported grossed-up total; valuation/reporting eligibility already established. -/
  reportableFringeBenefitsTotal : Int := 0
  /-- FBTAA ss.5E(3)(a),135P: derived salary-packaged meal total, preserving cents. -/
  reportableFringeBenefitsC : Option Int := none
  helpDebt : Bool := false
  /-- Corporate tax rate at which the dividends are franked (bp): 3000 (listed companies) or 2500 (a base rate
  entity, ITRA s. 23(2); ITAA 1997 s. 202-60 corporate tax rate for imputation purposes). -/
  frankingRate : Int := 3000
  deriving Repr, Inhabited

/-- Franking credit on a fully franked dividend, in cents: d x t / (1 - t) for the corporate tax rate t
(ITAA 1997 s. 202-60 maximum franking credit; s. 207-20(1) gross-up, (2) tax offset of the same amount). -/
def frankingCreditC (divDollars : Int) (rateBp : Int := 3000) : Int := (divDollars * 100 * rateBp) / (10000 - rateBp)

/-- ITAA1997 s.207-20(1): assessable income includes "the amount of the franking credit
on the distribution"; s.207-20(2): "tax offset is equal to the franking credit".
Actual declared eligible credit replaces the maximum-rate convention, including zero/partial credits.
Official volume5 copies 2025-01-01 SHA2568f0f7c35ca990ef34cf531ef625e6e98a88bf0bfe9932bba05d928cbaaeb45f4;
2026-07-01 SHA2567878068dcbdc606f06846496f5b29e15dcccab3564a4a07f0bdec67638e052c7;
https://www.legislation.gov.au/C2004A05138/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_5/document_5.html -/
-- ITAA1997s207-70(a)-(b): "no amount is included" and "not entitled to a tax offset"
-- unless resident at payment (s207-75(1)(a)); both FY2024-25/FY2025-26.
-- Official vol5 2025-01-01 SHA2568f0f7c35ca990ef34cf531ef625e6e98a88bf0bfe9932bba05d928cbaaeb45f4;
-- 2026-07-01 SHA2567878068dcbdc606f06846496f5b29e15dcccab3564a4a07f0bdec67638e052c7.
def personFrankingCreditC (x : Person) : Int :=
  -- s207-75(2): qualifying Australian PE distributions also satisfy the requirement.
  if !(x.frankingResidentAtPayment || x.frankingAustralianPermanentEstablishment) then 0 else
  pos (x.declaredFrankingCredit.getD (frankingCreditC (pos x.dividends) x.frankingRate))

/-- Net capital gain: 50 % discount for an individual (s. 115-100(a)); a net capital loss is carried forward
(s. 102-10), so it is nil for the year. In cents. -/
def netCapitalGainC (g : Int) : Int := pos (aud g) / 2

/-- Deductible super contributions (s. 290-150): capped here at the concessional cap (amounts above it are excess
concessional contributions, Div 291, not modelled). Salary sacrifice is not a deduction (already out of wages). -/
def superDeductionC (p : Params) (x : Person) : Int :=
  if x.sacrifice then 0 else aud (min (pos x.superContrib) p.concessionalCap)

def concessionalC (p : Params) (x : Person) : Int := aud (min (pos x.superContrib) p.concessionalCap)

/-- Salary sacrificed to super: employer contributions, not the employee's assessable income (ITAA 1997
s. 6-5 needs a receipt; contributions are not; s. 295-160 taxes them in the fund). `wages` is the package
before the sacrifice. -/
def sacrificedC (p : Params) (x : Person) : Int := if x.sacrifice then concessionalC p x else 0

/-- ITAA 1997 s. 301-10: "If you are 60 years or over ... the benefit is not assessable income
and is not exempt income". The declaration identifies an ordinary taxed-fund account-based
benefit; Subdivision 301-C untaxed components and Subdivision 303-A defined benefits are separate categories.
Official 2025-01-01 and 2026-07-01 volume 6 copies:
https://www.legislation.gov.au/C2004A05138/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_6/document_6.html
SHA256 1ce2a4c071ecb2bfa65df3b859ee9a7a1904442838c250682a2d409482cc171d;
https://www.legislation.gov.au/C2004A05138/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_6/document_6.html
SHA256 7d46df710500b1bdf2537737381020ee858de604908e3074b34521b044e86072. -/
def assessablePension (x : Person) : Int :=
  if x.taxedAccountBasedPension && x.age ≥ 60 then 0 else x.pension

/-- ITAA1936s128D: "not assessable income and is not exempt income" for the
qualified franked part under128B(3)(ga)(i).128B(3E) excludes attributable Australian-PE
receipts from that treatment. No resident or PE exemption; no credit inferred.
Official1936vol3 2025-01-01 SHA0a13856c4274cced1f0fbe91da98a5f876f40b274fce00989bfe98e620862727;
2026-07-01 SHA132d0bdaeacbbeec3bccf32d88f1dd77d1fa6ad57a6a8d89c08643b61917c4f9.
https://www.legislation.gov.au/C1936A00027/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_3/document_3.html
https://www.legislation.gov.au/C1936A00027/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_3/document_3.html -/
def assessableDividendCash (x : Person) : Int :=
  if x.frankingResidentAtPayment || x.frankingAustralianPermanentEstablishment then x.dividends else
    x.dividends - min (pos x.dividends) (pos x.nonResidentFrankedDividendCash)

/-- ITAA1936s23L(1): "is not assessable income and is not exempt income".
Declared resident s30 fringe benefit already in wages; bound to actual positive wagecash.
Fullwages retain ordinary tax above the excluded component. Both2025/2026. -/
def assessableWages (x : Person) : Int :=
  x.wages - min (pos x.wages) (pos x.includedLivingAwayAllowance)

/-- Assessable income in cents (s. 6-5 ordinary income; s. 207-20 gross-up; s. 102-5 net capital gain). -/
def assessableC (p : Params) (x : Person) : Int :=
  aud (assessableWages x + x.selfEmployment + assessablePension x + x.interest + assessableDividendCash x + x.rental) - sacrificedC p x +
    personFrankingCreditC x + netCapitalGainC x.capitalGains

/-- Taxable income (s. 4-15), whole dollars (in cents). Gifts and personal super deductions cannot create a loss
(s. 26-55); a rental loss reduces other income (no quarantining in Australia). A tax loss is carried forward,
so taxable income is at least nil. -/
def taxableIncomeC (p : Params) (x : Person) : Int :=
  -- ITAA1997s8-1(1)(a)/s4-15: general borrowing deduction belongs to this individual.
  let a := assessableC p x - aud (pos x.investmentLoanDeduction)
  let ded := min (aud (pos x.gifts) + superDeductionC p x) (pos a)
  wholeDollars (pos (a - ded))

/-- ITAA1997s995-1: total net investment loss is "the sum of" the financial
investment deduction excess (a) and rental deduction excess (b), FY2024-25/FY2025-26.
Official vol10 2025-01-01 SHA4ca9a956bf58895e5b302d5c1086917e0e7e7ebf2cef83b1efdf87d806b5a3f6;
2026-07-01 SHA13ed6c3b55ea15db64a6bc62041bca215a394016be55f554d566f9c7d1b70323.
https://www.legislation.gov.au/C2004A05138/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_10/document_10.html
https://www.legislation.gov.au/C2004A05138/2026-07-01/2026-07-01/text/original/epub/OEBPS/document_10/document_10.html -/
def netInvestmentLossC (x : Person) : Int :=
  aud (pos (-x.rental) + pos x.financialInvestmentLoss)

/-- Reportable super contributions (s. 16-182): deducted personal contributions plus salary-sacrifice amounts. -/
def reportableSuperC (p : Params) (x : Person) : Int := concessionalC p x

/-- Common component of surcharge, family-benefit and HELP income tests: taxable income,
reportable super contributions and net investment loss. Declared fringe totals enter the separate tests
under ITAA1997 s.995-1, FA Act Sch3 cl2 and HESA s.154-5. Foreign income and FHSS releases are separate. -/
def reportableFringeC (x : Person) : Int :=
  pos (x.reportableFringeBenefitsC.getD (aud (pos x.reportableFringeBenefitsTotal)))

def broadIncomeC (p : Params) (x : Person) : Int :=
  taxableIncomeC p x + reportableSuperC p x + netInvestmentLossC x

/-- ITAA1936 s.6(1): rebate income includes taxable income, reportable super,
net investment loss and "adjusted fringe benefits total". Personal super is the deducted amount;
salary-sacrifice input is the full declared reportable employer amount. No FHSS release is in this contract. -/
def rebateIncomeC (p : Params) (x : Person) : Int :=
  taxableIncomeC p x + (if x.sacrifice then aud (pos x.superContrib) else superDeductionC p x) +
    netInvestmentLossC x + aud (pos x.adjustedFringeBenefitsTotal)

/-- ITAA1936 s.160AAAA; 2015 Regulation ss.4,9-11, carried into FY2025-26 by
2025 Regulations s.23(2): "An individual ... is not a spouse ... $2 230"; spouse "$1 602";
"159N rebate maximum amount means $445", reduction threshold "$37,000", rate "0.015".
Section9(5): tax-free threshold + (445 + base)/lowest rate; s.9(6)-(7) applies above37000;
s.9(8) rounds threshold up; s.11(2): "reduced by 12.5 cents for each $1" above it.
Full-year ordinary single/couple status; illness separation and status changes are separate.
Spouse base adjustment under s.12 is supplied by Household.seniorOffsetsC. -/
def saptoAmountC (p : Params) (x : Person) (baseC : Int) : Int :=
  if !x.seniorRebateEntitled || p.mlSeniorThreshold = 0 then 0 else
  let r1 := (p.brackets.headD (0, 0)).2
  let r2 := ((p.brackets.drop 1).headD (0, 0)).2
  let n1 := aud p.taxFree * r1 + (aud 445 + baseC) * 10000
  let threshold := if n1 ≤ aud 37000 * r1 then (n1 + 100 * r1 - 1) / (100 * r1) else
    let n2 := aud p.taxFree * r1 + (aud 445 + baseC) * 10000 + aud 37000 * (150 + r2 - r1)
    (n2 + 100 * (150 + r2) - 1) / (100 * (150 + r2))
  pos (baseC - pct (pos (rebateIncomeC p x - aud threshold)) 1250)

def saptoC (p : Params) (x : Person) (isCoupled : Bool) : Int :=
  saptoAmountC p x (aud (if isCoupled then 1602 else 2230))

/-- ITRA Sch 7 Pt I cl 1 as a kernel `Schedule` in whole dollars (a zero band below the tax-free threshold). -/
def auSchedule (p : Params) : TaxKernel.Schedule := TaxKernel.Schedule.ofList ((0, 0) :: p.brackets)

/-- Tax on taxable income `ti` (cents, a whole number of dollars), in cents: dollars x bp = ticks of 1/100 cent. -/
def basicTaxC (p : Params) (ti : Int) : Int := (auSchedule p).ticks (ti / 100) / 100

/-- Qualified annual resident Division6AA component; age alone is insufficient. -/
def minorEligibleIncomeC (x : Person) (ti : Int) : Int :=
  if x.prescribedMinor && x.minorOrdinaryAssessment && x.age < 18 then
    min (pos ti) (aud (pos x.minorEligibleTaxableIncome)) else 0

/-- ITRA1986s13(1)/(2)/(10), Sch11PartIcl1/2, years2025/2026:
"exceeding $416"; "66%" excess or ordinary marginal tax, "whichever is the greater";
cl2 "45%". s13(10) phaseout is floor(416*66/(66-45)) =1307 dollars. -/
def personBasicTaxC (p : Params) (x : Person) (ti : Int) : Int :=
  let e := minorEligibleIncomeC x ti
  if e ≤ aud 416 then basicTaxC p ti else
  let ordinary := basicTaxC p (ti - e)
  let eligible := pct e 4500
  let eligible := if e ≤ aud 1307 then
    min eligible (max (pct (e - aud 416) 6600) (pos (basicTaxC p ti - ordinary)))
    else eligible
  ordinary + eligible

/-- ITAA 1997 s. 61-115(1) table as two kernel credits in cents: item 1-2 ($700, less 5 % over $37,500) and item 3
($325, less 1.5 % over $45,000); the offset is the larger of the two (item 2 is the larger up to $45,000, where both
are $325). -/
def lito1 (p : Params) : TaxKernel.Credit :=
  { full := aud p.litoMax, start := aud p.litoT1, num := p.litoR1, den := 10000 }
def lito2 (p : Params) : TaxKernel.Credit :=
  { full := aud p.litoMid, start := aud p.litoT2, num := p.litoR2, den := 10000 }

/-- s. 61-110(1)(b): entitled only if taxable income does not exceed $66,667. -/
def litoC (p : Params) (ti : Int) : Int :=
  if ti > aud p.litoCeiling then 0
  else max ((lito1 p).value 0 ti) ((lito2 p).value 0 ti)

/-- ITAA 1997 s. 61-107 (2021-22, as the ATO tabulates it, see `Params`): the low and middle income tax offset, cents,
for taxable income `ti` (cents); nil from $126,000 and in every other year. -/
def lmitoC (p : Params) (ti : Int) : Int :=
  if !p.lmito || ti ≥ aud 126000 then 0
  else if ti ≤ aud 37000 then aud 675
  else if ti ≤ aud 48000 then min (aud 1500) (aud 675 + pct (ti - aud 37000) 750)
  else if ti ≤ aud 90000 then aud 1500
  else pos (aud 1500 - pct (ti - aud 90000) 300)

/-- The statute's three items read literally (the pre-kernel definition; `Theorems.lito_kernel_eq` proves the
kernel form equal to it). -/
def litoStatute (p : Params) (ti : Int) : Int :=
  if ti ≤ aud p.litoT1 then aud p.litoMax
  else if ti ≤ aud p.litoT2 then pos (aud p.litoMax - pct (ti - aud p.litoT1) p.litoR1)
  else if ti ≤ aud p.litoCeiling then pos (aud p.litoMid - pct (ti - aud p.litoT2) p.litoR2)
  else 0

/-- MLA ss. 6(1), 7(1)-(2) as a kernel `Surcharge` on whole dollars: 2 %, nothing up to the threshold amount, at most
10 % of the excess (the glide zone ends where 2 % takes over, at the phase-in limit). -/
def mlSurcharge (p : Params) : TaxKernel.Surcharge := { rate := p.mlRate, exempt := p.mlThreshold, glide := p.mlShadeRate }

/-- The levy before the family reduction (s. 8) and the surcharge (ss. 8B-8D), cents. -/
def levyS7C (p : Params) (ti : Int) : Int := (mlSurcharge p).ticks (ti / 100) / 100

/-- MLA ss.3(1),7: "for a person who is entitled to a rebate under section 160AAAA";
"$43,020" (FY2024-25), "$44,268" (FY2025-26). Higher family threshold s.8(7) remains separate. -/
def levyPersonC (p : Params) (x : Person) (ti : Int) : Int :=
  if x.seniorRebateEntitled && p.mlSeniorThreshold > 0 then
    ({ rate := p.mlRate, exempt := p.mlSeniorThreshold, glide := p.mlShadeRate } : TaxKernel.Surcharge).ticks (ti / 100) / 100
  else levyS7C p ti

/-- s. 7 read literally, with the phase-in limit as written (`Theorems.levy_kernel_eq` proves it equal to the
kernel form on whole dollars). -/
def levyStatute (p : Params) (ti : Int) : Int :=
  if ti ≤ aud p.mlThreshold then 0
  else if ti ≤ aud p.mlPhaseIn then min (pct ti p.mlRate) (pct (ti - aud p.mlThreshold) p.mlShadeRate)
  else pct ti p.mlRate

/-- Division 293 tax (ITAA 1997 s. 293-20): 15 % of the lesser of the taxable contributions and the excess of
(income for surcharge purposes, excluding reportable super contributions, + low tax contributions) over $250,000. -/
def div293C (p : Params) (x : Person) : Int :=
  -- ITAA1997ss293-25/293-30: ordinary low-tax employer and personal contributions, less excess.
  -- This annual-cap case has no carried-forward allowance or defined-benefit modification.
  let c := aud (min (pos x.superContrib + pos x.employerSuperContrib) p.concessionalCap)
  let inc := taxableIncomeC p x + netInvestmentLossC x + c
  pct (min c (pos (inc - aud p.div293Threshold))) p.div293Rate

/-- ITRA 1986 s. 26(1)(a): "in respect of the low tax component—15%".
ITAA 1997 s. 295-160 includes employer contributions in the receiving fund's
assessable income; s. 295-190(1), table item 1 includes a personal contribution
"covered by a valid and acknowledged notice" under s. 290-170. Neither fund
inclusion is limited by the member's annual concessional contributions cap.
`superContrib` denotes contributions to a complying fund with the required notice
for a personal deduction (see `Person`); other contributions are not this input.
Official versions 2025-01-01 and 2026-07-01, both year keys:
https://www.legislation.gov.au/C2004A05138/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_6/document_6.html
SHA256 1ce2a4c071ecb2bfa65df3b859ee9a7a1904442838c250682a2d409482cc171d;
https://www.legislation.gov.au/C2004A03348/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_1/document_1.html
SHA256 d075b7cffe3b5e63fb4a7c1ff00811c06a59621a485f2fa424ac28e0a31880b4.
2026 copies and hashes: ownau/law_fetches.md. -/
-- ITAA1997s295-160 item1 and ITRA1986s26(1)(a), both year keys:
-- "Contribution to provide *superannuation benefits for someone else" enters the ordinary low-tax fund component in full.
def contribTaxC (p : Params) (x : Person) : Int :=
  pct (aud (pos x.superContrib + pos x.employerSuperContrib)) p.contribTaxRate

/-- HELP compulsory repayment (HESA s. 154-20; ATO tables): 2024-25 a rate on all repayment income; 2025-26
marginal. In cents. -/
def helpBandRate : List (Int × Int) → Int → Int
  | [], _ => 0
  | (lo, r) :: rest, ri => if ri ≥ aud lo then max r (helpBandRate rest ri) else helpBandRate rest ri

def helpRepaymentC (p : Params) (ri : Int) : Int :=
  if p.helpMarginal then
    if ri ≤ aud p.helpMin then 0
    else if ri ≤ aud p.helpMid then pct (ri - aud p.helpMin) p.helpR1
    else if ri ≤ aud p.helpTop then aud p.helpMidBase + pct (ri - aud p.helpMid) p.helpR2
    else pct ri p.helpTopRate
  else pct ri (helpBandRate p.helpBands (wholeDollars ri))

/-- ITAA1997 s.328-360(1): "16%" of total net small business income / taxable
income times basic income tax liability; the numerator "does not exceed your
 taxable income". Subsection(2): "$1,000" if the result exceeds "$1,000".
Non-refundable s.63-10 offset, before refundable distribution credits.
Annual declared eligible adult amount (ss.328-355/357/365/370); entitlement and
net valuation supplied, no inferred eligibility from self-employment alone.
Both FY2024-25 and FY2025-26: official versions2025-01-01 and2026-07-01,
https://www.legislation.gov.au/C2004A05138/2025-01-01/2025-01-01/text/original/epub/OEBPS/document_7/document_7.html
SHA256 a3a914cf69ba26f9470338188696c918e015915cc8b32f0c9fd69a7de385f318;
2026 same path/date2026-07-01 SHA256 de0240703b027f713679c254ff9bcc49709039c90c436750d7e7e22870400dad.
The published formula image.014.png has operative accessible alt text. -/
def smallBusinessOffsetC (x : Person) (ti bt : Int) : Int :=
  if x.age < 18 || ti ≤ 0 then 0 else
  let net := min ti (aud (pos (x.netSmallBusinessIncome.getD 0)))
  min (aud 1000) ((net * bt * 1600) / (ti * 10000))

end AuTax
