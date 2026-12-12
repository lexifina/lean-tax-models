import UsGlobal.Pit
import UsGlobal.StatePitUsbA2
import TaxKernel.Keys
import TaxKernel.KeyRead
/-!
# Rules between states: Virginia credit for income tax paid to another state (usbaws1, 30 Nov 2026)

Official text read: law.lis.virginia.gov, Code of Virginia § 58.1-332 (page dated 11/30/2026), A: a resident is
allowed a credit for income tax imposed by another state on income derived from sources there, which "shall not
exceed: (i) such proportion of the income tax otherwise payable ... as his income upon which the tax imposed by the
other state was computed bears to his Virginia taxable income"; and not where the other state allows a credit to
Virginia nonresidents under a provision substantially similar to subsection B. In force for tax years 2025 and 2026
(no amendment of the formula for those years).

Conditions: resident of Virginia (`usState` = "VA"; the Virginia charge in UsGlobal/StatePitUsb2c.lean treats the
filer as a resident) - modelled; tax paid to the other state (`otherStateTaxPaid`) - input; income on which that tax
was computed (`otherStateIncome`) - input; other state grants a substantially similar reverse credit
(`otherStateGrantsReverseCredit`, default false) - input flag; the income is derived from sources in the other state
- assumed by the inputs. The Virginia tax and Virginia taxable income are read from the charge "Virginia income tax"
(its `gross` and `relieved`). The credit is a negative line, at most the Virginia tax.
-/
namespace UsGlobal.StateCredits
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def has (h : Json) (k : String) : Bool := (h.getObjVal? k).toOption.isSome
def yearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- § 58.1-332 A limit: min(tax paid, tax × other-state income / Virginia taxable income), at most the tax. -/
def vaCredit (paid otherInc vaTax vaTi : Int) : Int :=
  if paid ≤ 0 || otherInc ≤ 0 || vaTax ≤ 0 || vaTi ≤ 0 then 0 else
  min vaTax (min paid (divR .down (vaTax * min otherInc vaTi) vaTi))

def vaCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let h := hr g
  if !yearOk g || TaxKernel.K.«usState».str h != "VA" then [] else
  if TaxKernel.K.«otherStateGrantsReverseCredit».bool h then [] else
  match prev.find? (fun c => c.tax == "Virginia income tax") with
  | none => []
  | some c =>
    -- § 58.1-332 C 2: pass-through entity tax paid under a law of another state substantially similar to
    -- § 58.1-390.3 is deemed paid by the owners in proportion to ownership (input: the owner's share).
    let ptet := if TaxKernel.K.«otherStatePtetNotSimilar».bool h then 0 else pos (TaxKernel.K.«otherStatePtetPaid».int h)
    let paid := pos (TaxKernel.K.«otherStateTaxPaid».int h) + ptet
    let inc := pos (TaxKernel.K.«otherStateIncome».int h) + (if TaxKernel.K.«otherStateIncome».hasEntry h then 0 else pos (TaxKernel.K.«otherStateSourceIncome».int h))
    let cr := vaCredit paid inc (pos c.due) c.relieved
    -- § 58.1-390.3 E: owner's pro rata share of the Virginia entity tax, credited and refundable (§ 58.1-499)
    let own := pos (TaxKernel.K.«vaPtetCreditShare».int h)
    (if cr == 0 then [] else
    [flatCharge .pit "Virginia credit for income tax paid to another state" (0 - cr) (level := .state) (base := inc)
      (statute := s!"Va. Code § 58.1-332 A, C 2 (min of tax paid {paid}, of which pass-through entity tax {ptet}, and Virginia tax {c.due} × {inc} / Virginia taxable income {c.relieved}); {g.year}")]) ++
    (if own == 0 then [] else
    [flatCharge .pit "Virginia pass-through entity tax owner credit" (0 - own) (level := .state) (base := own)
      (statute := s!"Va. Code § 58.1-390.3 E (owner's pro rata share {own} of the 5.75 % entity tax; excess over the § 58.1-320 tax refundable under § 58.1-499); {g.year}")])

/-- Shared inputs: tax paid to the other state (plus an entity-level share where the statute deems it paid) and the
income on which it was computed (`otherStateIncome`, else `otherStateSourceIncome`). -/
def otherInc (h : Json) : Int :=
  pos (TaxKernel.K.«otherStateIncome».int h) + (if TaxKernel.K.«otherStateIncome».hasEntry h then 0 else pos (TaxKernel.K.«otherStateSourceIncome».int h))

/-- Proportional limit used by DE § 1111(b), IA § 422.8(1)(a), IL 5/601(b)(3): min(paid, tax × inc / total), at most the
tax; `inc` is capped at `total`. -/
def propCredit (paid inc tax total : Int) : Int :=
  if paid ≤ 0 || inc ≤ 0 || tax ≤ 0 || total ≤ 0 then 0 else
  min tax (min paid (divR .down (tax * min inc total) total))

/-! ## Delaware, 30 Del. C. § 1111 (held copy exchange/law/US/de_code_t30_ch11.html, sha256 7a336a49f12f9deb...)
(a) "A resident individual shall be allowed a credit against the tax otherwise due under this chapter for the amount
of any income tax imposed for the taxable year by another state of the United States, or the District of Columbia, on
income derived from sources therein which is also subject to tax under this chapter."
(b) limit: "the tax otherwise due under this chapter by a fraction, the numerator of which is the amount of the
taxpayer's taxable income derived from sources in the other taxing jurisdiction (applying the rules of § 1122 of this
title) and the denominator of which is the entire taxable income." Years 2025 and 2026 (no amendment read).
Conditions: resident (`usState` = "DE", the Delaware charge treats the filer as resident) - modelled; tax imposed by
the other state (`otherStateTaxPaid`) - input; taxable income from sources there (`otherStateIncome` /
`otherStateSourceIncome`) - input, capped at Delaware taxable income; § 1122 sourcing - assumed by the input.
Tax otherwise due = the Delaware charge's `due` (regular tax less personal credit); entire taxable income = its
`relieved`. -/
def deCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let h := hr g
  if !yearOk g || TaxKernel.K.«usState».str h != "DE" then [] else
  match prev.find? (fun c => c.tax == "Delaware resident single regular income tax" || c.tax == "Delaware income tax") with
  | none => []
  | some c =>
    let paid := pos (TaxKernel.K.«otherStateTaxPaid».int h)
    let inc := otherInc h
    let cr := propCredit paid inc (pos c.due) c.relieved
    if cr == 0 then [] else
    [flatCharge .pit "Delaware credit for income tax paid to another state" (0 - cr) (level := .state) (base := inc)
      (statute := s!"30 Del. C. § 1111(a),(b) (min of tax paid {paid} and tax otherwise due {c.due} × source taxable income {inc} / entire taxable income {c.relieved}); {g.year}")]

/-! ## Iowa, Iowa Code § 422.8(1) (https://www.legis.iowa.gov/docs/code/422.8.pdf, fetched 2026-11-30)
(1)(a) "The amount of income tax paid to another state or foreign country by a resident taxpayer of this state on
income derived from sources outside of Iowa shall be allowed as a credit ... Income earned outside of Iowa and taxed
by another state or foreign country shall be divided by the total income of the resident taxpayer of Iowa. This
quotient multiplied by the net Iowa tax ... shall be the maximum tax credit against the Iowa net tax."
(1)(b)(1): a resident partner / S shareholder / beneficiary "shall be deemed to have paid the ... pro rata share of
entity-level income tax paid ... to another state", "but only if the entity provides ... a statement".
Years 2025 and 2026. Conditions: resident - modelled (`usState` = "IA"); tax paid (`otherStateTaxPaid`) - input;
entity-level share (`otherStatePtetPaid`) with the statement (`otherStatePtetStatement`) - input and input flag;
income earned outside Iowa and taxed there - input; total income = the Iowa charge's `base`; net Iowa tax = its `due`. -/
def iaCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let h := hr g
  if !yearOk g || TaxKernel.K.«usState».str h != "IA" then [] else
  match prev.find? (fun c => c.tax == "Iowa resident single regular income tax" || c.tax == "Iowa income tax") with
  | none => []
  | some c =>
    let ptet := if TaxKernel.K.«otherStatePtetStatement».bool h then pos (TaxKernel.K.«otherStatePtetPaid».int h) else 0
    let paid := pos (TaxKernel.K.«otherStateTaxPaid».int h) + ptet
    let inc := otherInc h
    let cr := propCredit paid inc (pos c.due) c.base
    if cr == 0 then [] else
    [flatCharge .pit "Iowa credit for income tax paid to another state" (0 - cr) (level := .state) (base := inc)
      (statute := s!"Iowa Code § 422.8(1)(a),(b)(1) (min of tax paid {paid}, of which entity-level share {ptet}, and net Iowa tax {c.due} × outside income {inc} / total income {c.base}); {g.year}")]

/-! ## Illinois, 35 ILCS 5/601(b)(3) (an archived copy of ilga.gov fulltext 003500050K601, Source P.A. 101-585)
"The aggregate amount of tax which is imposed upon or measured by income and which is paid by a resident for a taxable
year to another state or states on income which is also subject to the tax imposed by subsections 201(a) and (b) ...
shall be credited against the tax imposed by subsections 201(a) and (b) otherwise due ... For taxable years ending on
or after December 31, 2009, the credit ... shall not exceed that amount which bears the same ratio to the tax imposed
by subsections 201(a) and (b) otherwise due under this Act as the amount of the taxpayer's base income that would be
allocated or apportioned to other states if all other states had adopted the provisions in Article 3 of this Act bears
to the taxpayer's total base income subject to tax by this State". "The credit provided by this paragraph shall not be
allowed if any creditable tax was deducted in determining base income".
Years 2025 and 2026. Conditions: resident (`usState` = "IL", not `resident` = false) - modelled; tax paid - input;
base income allocable to other states under Article 3 rules - input (`otherStateIncome`); creditable tax deducted
(`otherStateTaxDeducted`) - input flag; total base income = the Illinois charge's `base`; tax = its `gross`; the credit
is also capped at the charge's `due`. -/
def ilCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let h := hr g
  if !yearOk g || TaxKernel.K.«usState».str h != "IL" then [] else
  if (h.getObjValD TaxKernel.K.«resident».name) == Json.bool false || TaxKernel.K.«otherStateTaxDeducted».bool h then [] else
  match prev.find? (fun c => c.tax == "Illinois income tax") with
  | none => []
  | some c =>
    -- 35 ILCS 5/201(p)(7) (ilga.gov via an archived copy 2025-04-21, tax years beginning prior to Jan 1, 2026 -> year 2025):
    -- "tax paid by a partnership or Subchapter S corporation to another state which, as determined by the Department,
    -- is substantially similar to the tax imposed under this subsection, shall be considered tax paid by the partner
    -- or shareholder" for purposes of the Section 601(b)(3) credit.
    let pteSim := (h.getObjValD TaxKernel.K.«otherStatePtetSubstantiallySimilar».name) != Json.bool false
    let ptePaid := if g.year == 2025 && pteSim then
      pos (TaxKernel.K.«otherStatePteTax».int h) + pos (TaxKernel.K.«otherStatePtetPaid».int h) else 0
    let paid := pos (TaxKernel.K.«otherStateTaxPaid».int h) + ptePaid
    let inc := otherInc h
    let cr := min (pos c.due) (propCredit paid inc (pos c.gross) c.base)
    if cr == 0 then [] else
    let pteNote := if ptePaid > 0 then s!"; 35 ILCS 5/201(p)(7) (substantially similar other-state PTET {ptePaid})" else ""
    [flatCharge .pit "Illinois credit for income tax paid to another state" (0 - cr) (level := .state) (base := inc)
      (statute := s!"35 ILCS 5/601(b)(3) (min of tax paid {paid} and 201(a),(b) tax {c.gross} × base income allocable elsewhere {inc} / total base income {c.base}, at most the tax due {c.due}){pteNote}; {g.year}")]

/-! ## Maryland, Md. Code Tax-General § 10-703 (mgaleg.maryland.gov Statutes Text gtg 10-703, fetched 2026-11-30T17:46Z,
sha256 ba08a64f191c209e...)
(b) "a resident may claim a credit against the income tax for a taxable year ... for State tax on income paid to another
state"; (c) not allowed "(1) ... if the laws of the other state allow the resident a credit for State income tax paid to
this State", "(3) a resident for less than the full taxable year ...", "(4) a nonresident"; (d)(1) "the lesser of: (i)
the amount of allowable tax on income that the resident paid to another state; or (ii) an amount that does not reduce
the income tax to an amount less than would be payable if the income subjected to tax in the other state were
disregarded"; (d)(2) pass-through entity tax: the member's "pro rata share"; (e)(1) the part "applied against the State
income tax is ... calculated under subsection (d) ... using the State income tax rate as the only applicable rate".
This is the State part; the county part (e)(2) is in UsGlobal/MdCountyTaxes.lean. Years 2025 and 2026.
Conditions: resident (`usState` = "MD", not `resident` = false / `nonresident`) - modelled; full-year (`partYear`) -
input flag, credit refused; reverse credit by the other state (`otherStateGrantsReverseCredit`) - input flag; tax paid
(`otherStateTaxPaid`, PTE share `otherStatePteTax` / `otherStatePtetPaid`) - input; income taxed by the other state
(`otherStateIncome` / `otherStateSourceIncome`) - input, capped at Maryland taxable income (the charge's `relieved`);
State rate = § 10-105(a)(1) or (a)(2) schedule (joint or head of household), as in StatePitUsbA2. -/
def mdCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let h := hr g
  let milDom : String :=
    if g.year == 2026 && (TaxKernel.K.«militarySpouse».bool h || TaxKernel.K.«activeDutyMilitary».bool h) then
      let el := (TaxKernel.K.«electedTaxState».str h).toUpper
      if el != "" then el else (TaxKernel.K.«domicileState».str h).toUpper
    else ""
  let effMdSt : String := if milDom != "" then milDom else TaxKernel.K.«usState».str h
  if !yearOk g || effMdSt != "MD" then [] else
  if (h.getObjValD TaxKernel.K.«resident».name) == Json.bool false || TaxKernel.K.«nonresident».bool h || TaxKernel.K.«partYear».bool h
    || TaxKernel.K.«otherStateGrantsReverseCredit».bool h then [] else
  match prev.find? (fun c => c.tax == "Maryland income tax") with
  | none => []
  | some c =>
    let married := g.household.married
    let mfs := married && TaxKernel.K.«marriedFilingSeparately».bool h
    let jointLike := (married && !mfs) || (!married && !g.household.children.isEmpty)
    let sched := if jointLike then UsGlobal.StatePitA2.rateJoint else UsGlobal.StatePitA2.rateSingle
    let st : Int → Int := fun b => sched.tax {} (pos b)
    let paid := pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStatePteTax».int h) + pos (TaxKernel.K.«otherStatePtetPaid».int h)
    let ti := pos c.relieved
    -- Md. Code, Tax-Gen. § 10-703(d)(1),(e)(1): when otherState and otherStateTaxPaid are supplied without
    -- an explicit otherStateIncome sub-amount in 2026+, treat full MD taxable income as taxed by the other state.
    let rawOth := otherInc h
    let x := min ti (if g.year ≥ 2026 && TaxKernel.K.«otherState».str h != "" && paid > 0 && rawOth == 0 then ti else rawOth)
    let cr := if paid == 0 || x == 0 then 0 else min (pos c.due) (min paid (st ti - st (ti - x)))
    if cr == 0 then [] else
    [flatCharge .pit "Maryland credit for income tax paid to another state (State part)" (0 - cr) (level := .state) (base := x)
      (statute := s!"Md. Tax-General § 10-703(b),(d)(1),(e)(1) (min of tax paid {paid} and State-rate tax on taxable income {ti} less State-rate tax without other-state income {x}); {g.year}")]


/-! ## North Dakota 2026 individual income tax subtractions, exemptions, credits, withholding, and estimated tax
(uso15, 4 Neon, 2026-12-04).

Official sources read:
1. N.D.C.C. ch. 57-38: https://ndlegis.gov/cencode/t57c38.pdf
   (sha256 2429bef99ad1fccf9bc14f4e0d4cbb11948c3798fbadc3326677fd34c5e42979, version 2025/2026 Century Code).
2. 2026 Form ND-1ES (SFN 28709 12-2025, p. 2, 2026 Forms ND-1 and ND-EZ Tax Rate Schedules):
   https://www.tax.nd.gov/sites/www/files/documents/forms/individual/2025-iit/28709-form-nd-1es-2026.pdf
   (sha256 8ae79e875b28c19ee124cbfe59a700f880e231cea0f5d6807b79958bf90cb864).
   2026 brackets (0.00%, 1.95%, 2.50%): Single 49575/250400; MFJ 82800/304850; MFS 41400/152425; HoH 66400/277600.
   Highest marginal rate under § 57-38-30.3 = 2.50% (250 bp).
3. Minn. Stat. § 290.081 (https://www.revisor.mn.gov/statutes/cite/290.081, fetched 2026-12-04T16:02Z,
   sha256 e75728441c018e38af8b02b966dc2c9f2c19b2a16b11807bcb36ab24307189ef).
4. MCA § 15-30-2621 (https://archive.legmt.gov/bills/mca/title_0150/chapter_0300/part_0260/section_0210/0150-3000-0260-0210.html,
   fetched 2026-12-04T16:02Z, sha256 aa8d0f07b811f03c6c3df9239018be27096bbc3612345765210b93574ddea801).

All rules are strictly guarded to `g.year == 2026 && strField h "usState" == "ND"` and trigger only on explicit
ND input keys so unstated inputs leave the StateParams26 ND charge untouched.

Conditions summary (modelled / input flag / not modelled):
- § 57-38-30.3(2)(g),(m) military pay & College SAVE 529: active duty/guard/reserve military pay (`militaryPay`)
  and Bank of North Dakota 529 contribution (`bnd529Contribution`/`collegeSaveContribution`/`plan529Contribution`,
  capped at $5,000 or $10,000 MFJ) modelled; inclusion in federal taxable income assumed by input.
- § 57-38-59.1 reciprocity: MN/MT resident (`residentState` = "MN" or "MT") modelled; reciprocity agreement in force
  for 2026 verified via Minn. Stat. § 290.081 and MCA § 15-30-2621; wages-only scope assumed by input.
- § 57-38-59.3(1)(a)-(b) mobile workforce: nonresident (`nonresident`), `ndWorkDays` <= 20 modelled; no other ND-source
  income (`hasOtherNdSourceIncome`), home state reciprocal/no-IIT (`homeStateReciprocalOrNoIit`, default true), and
  excluded professions (`excludedProfession`: athlete/entertainer/public figure/key employee) are input flags.
- §§ 57-38-29.3, 57-38-30.3(7)(l) long-term care partnership plan credit: `ltcPremiums`, $250 per insured
  (`ltcInsuredCount` or `ltcSpouseInsured`, max 2 if married else 1), nonrefundable modelled; partnership qualification
  assumed by input.
- §§ 57-38-01.20(4)-(7), 57-38-30.3(7)(a) family member care credit: `familyCareExpenses`, 30% rate step-down 1% per
  $2,000 or fraction above $25,000 ($35,000 MFJ) to 20% floor, $1-for-$1 phaseout above $50,000 ($70,000 MFJ), cap
  $2,000 per qualifying member (`qualifyingFamilyMembers`) up to $4,000 total, MFS 50% reduction, nonrefundable modelled.
- §§ 57-38-01.38(2)-(3), 57-38-30.3(7)(q) adoption credit: 10% of federal adoption credit (`federalAdoptionCredit` or
  `adoptionExpenses`), capped at 50% of ND tax liability, nonrefundable modelled; 3-year carryforward not modelled.
- §§ 57-38-01.21(2)(a)-(b), 57-38-30.3(7)(e) planned gift & qualified endowment credit: 40% of `plannedGift` (max
  $10,000/$20,000 MFJ) and 40% of `endowmentGift` >= $5,000 (max $10,000/$20,000 MFJ), nonrefundable modelled;
  § 57-38-30.3(2)(j) federal deduction add-back not triggered unless itemized (not modelled separately); 3-year
  carryforward not modelled.
- §§ 57-38-30.5(1)(e)-(f),(3)-(5), 57-38-30.3(7)(j) R&D credit: regular 25% first $100k / 8% excess over
  `researchBaseAmount`, ASC 17.5% / 5.6% over 50% of `researchPriorAvg`, ASC zero-prior 7.5% / 2.4%, $2,000,000 annual
  cap, nonrefundable modelled; carryback/carryforward not modelled.
- §§ 57-38-59.2, 57-38-30.3(1) lottery withholding: 2.50% (highest marginal rate) on `lotteryWinnings` > $5,000 modelled.
- §§ 57-38-59.4(2)-(4),(6), 57-38-30.3(1) nonresident oil/gas royalty withholding: 1.75% (2.50% - 0.75%) on
  `oilRoyalties`/`oilGasRoyalty` when `nonresident`; exemptions (`exemptRoyaltyOwner`, `smallProducerRemitter`,
  `royaltyWaiver` with royalties < $1,000) are input flags.
- §§ 57-38-31.1(2)-(3), 57-38-30.3(1) nonresident passthrough withholding: 2.50% on `partnershipIncome`/
  `ndPartnershipIncome`/`ndPassthroughIncome` when `nonresident` and >= $1,000 (or `compositeReturn`) modelled.
- § 57-38-62(1),(3)-(4) estimated income tax: required if prior-year ND tax (`priorYearNdTax`) >= $1,000 (when stated)
  and current net tax minus `ndWithholding` >= $1,000; amount is max(0, min(90% current net tax, 100% prior tax) - wh). -/
def ndBracketTax26 (married mfs hoh : Bool) (ti : Int) : Int :=
  let t := pos ti
  let (b1, b2) :=
    if married && !mfs then (82800, 304850)
    else if married && mfs then (41400, 152425)
    else if hoh then (66400, 277600)
    else (49575, 250400)
  let s1 := pos (min t b2 - b1)
  let s2 := pos (t - b2)
  divR .halfUp (s1 * 195 + s2 * 250) 10000

def ndCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let h := hr g
  if g.year != 2026 || TaxKernel.K.«usState».str h != "ND" then [] else
  let married := g.household.married
  let mfs := married && TaxKernel.K.«marriedFilingSeparately».bool h
  let hoh := !married && g.household.children.any (fun c => c.age < 19)
  let ndOpt := prev.find? (fun c => c.tax == "North Dakota income tax")
  let ti := match ndOpt with | some c => pos c.relieved | none => 0
  let baseDue := match ndOpt with | some c => pos c.due | none => 0

  -- 1. N.D.C.C. § 57-38-30.3(2)(g),(m): military pay and Bank of North Dakota College SAVE 529 subtractions
  let milPay := pos (TaxKernel.K.«militaryPay».int h)
  let raw529 :=
    if TaxKernel.K.«bnd529Contribution».hasEntry h then pos (TaxKernel.K.«bnd529Contribution».int h)
    else if TaxKernel.K.«collegeSaveContribution».hasEntry h then pos (TaxKernel.K.«collegeSaveContribution».int h)
    else pos (TaxKernel.K.«plan529Contribution».int h)
  let cap529 := if married && !mfs then 10000 else 5000
  let sub529 := min raw529 cap529
  let subTot := min ti (milPay + sub529)
  let subRed :=
    if subTot == 0 || baseDue == 0 then 0
    else min baseDue (pos (ndBracketTax26 married mfs hoh ti - ndBracketTax26 married mfs hoh (ti - subTot)))
  let ti1 := ti - subTot
  let taxAfterSub := pos (baseDue - subRed)
  let cSub : List Charge :=
    if subRed == 0 then [] else
    [flatCharge .pit "North Dakota income tax — military pay and College SAVE 529 subtractions" (0 - subRed)
      (level := .state) (base := subTot)
      (statute := s!"N.D.C.C. § 57-38-30.3(2)(g),(m) (military pay {milPay} + Bank of North Dakota 529 {sub529}, capped at {cap529}; taxable income {ti} -> {ti1}); 2026")]

  -- 2. N.D.C.C. § 57-38-59.1; Minn. Stat. § 290.081; MCA § 15-30-2621: MN/MT reciprocity wage exemption
  let resSt := TaxKernel.K.«residentState».str h
  let recipRed := if (resSt == "MN" || resSt == "MT") && taxAfterSub > 0 then taxAfterSub else 0
  let tax2 := taxAfterSub - recipRed
  let cRecip : List Charge :=
    if recipRed == 0 then [] else
    [flatCharge .pit "North Dakota income tax — reciprocal wage exemption" (0 - recipRed)
      (level := .state) (base := ti1)
      (statute := s!"N.D.C.C. § 57-38-59.1; Minn. Stat. § 290.081; MCA § 15-30-2621 (residentState={resSt} wage reciprocity); 2026")]

  -- 3. N.D.C.C. § 57-38-59.3(1)(a)-(b): nonresident mobile workforce <= 20 days exclusion
  let mobTrig := TaxKernel.K.«nonresident».bool h && TaxKernel.K.«ndWorkDays».hasEntry h
  let ndDays := pos (TaxKernel.K.«ndWorkDays».int h)
  let homeRecip := if TaxKernel.K.«homeStateReciprocalOrNoIit».hasEntry h then TaxKernel.K.«homeStateReciprocalOrNoIit».bool h else true
  let mobElig := mobTrig && ndDays <= 20 && !TaxKernel.K.«hasOtherNdSourceIncome».bool h && !TaxKernel.K.«excludedProfession».bool h && homeRecip
  let mobRed := if mobElig && tax2 > 0 then tax2 else 0
  let tax3 := tax2 - mobRed
  let cMob : List Charge :=
    if mobRed == 0 then [] else
    [flatCharge .pit "North Dakota income tax — nonresident mobile workforce exclusion" (0 - mobRed)
      (level := .state) (base := ti1)
      (statute := s!"N.D.C.C. § 57-38-59.3(1)(a)-(b) (nonresident working {ndDays} <= 20 days in ND); 2026")]

  -- 4. N.D.C.C. §§ 57-38-29.3, 57-38-30.3(7)(l): long-term care partnership plan premiums credit
  let ltcPrem := pos (TaxKernel.K.«ltcPremiums».int h)
  let ltcInsured :=
    min (if married then 2 else 1)
      (if TaxKernel.K.«ltcInsuredCount».hasEntry h then max 1 (TaxKernel.K.«ltcInsuredCount».int h)
       else if TaxKernel.K.«ltcSpouseInsured».bool h then 2 else 1)
  let ltcCr := if ltcPrem == 0 || tax3 == 0 then 0 else min tax3 (min ltcPrem (250 * ltcInsured))
  let tax4 := tax3 - ltcCr
  let cLtc : List Charge :=
    if ltcCr == 0 then [] else
    [flatCharge .pit "North Dakota income tax — long-term care partnership plan credit" (0 - ltcCr)
      (level := .state) (base := ltcPrem)
      (statute := s!"N.D.C.C. §§ 57-38-29.3, 57-38-30.3(7)(l) (min of premiums {ltcPrem} and $250 x {ltcInsured} insured, nonrefundable); 2026")]

  -- 5. N.D.C.C. §§ 57-38-01.20(4)-(7), 57-38-30.3(7)(a): family member care expenses credit
  let careExp := pos (TaxKernel.K.«familyCareExpenses».int h)
  let careStepBase := if married && !mfs then 35000 else 25000
  let careSteps := if ti1 <= careStepBase then 0 else (ti1 - careStepBase + 1999) / 2000
  let carePct := max 20 (30 - careSteps)
  let careRaw := divR .halfUp (careExp * carePct) 100
  let carePhBase := if married && !mfs then 70000 else 50000
  let carePh := pos (ti1 - carePhBase)
  let careMem := max 1 (if TaxKernel.K.«qualifyingFamilyMembers».hasEntry h then TaxKernel.K.«qualifyingFamilyMembers».int h else 1)
  let careCap := min 4000 (2000 * careMem)
  let careAllow0 := min careCap (pos (careRaw - carePh))
  let careAllow := if married && mfs then divR .halfUp careAllow0 2 else careAllow0
  let careCr := if careExp == 0 || tax4 == 0 then 0 else min tax4 careAllow
  let tax5 := tax4 - careCr
  let cCare : List Charge :=
    if careCr == 0 then [] else
    [flatCharge .pit "North Dakota income tax — family member care expenses credit" (0 - careCr)
      (level := .state) (base := careExp)
      (statute := s!"N.D.C.C. §§ 57-38-01.20(4)-(7), 57-38-30.3(7)(a) ({carePct}% of {careExp} less phaseout {carePh}, cap {careCap}); 2026")]

  -- 6. N.D.C.C. §§ 57-38-01.38(2)-(3), 57-38-30.3(7)(q): adoption tax credit
  let fedAd :=
    if TaxKernel.K.«federalAdoptionCredit».hasEntry h then pos (TaxKernel.K.«federalAdoptionCredit».int h)
    else pos (TaxKernel.K.«adoptionExpenses».int h)
  let adRaw := divR .halfUp (fedAd * 10) 100
  let adCap := divR .down (taxAfterSub * 50) 100
  let adCr := if fedAd == 0 || tax5 == 0 then 0 else min tax5 (min adRaw adCap)
  let tax6 := tax5 - adCr
  let cAd : List Charge :=
    if adCr == 0 then [] else
    [flatCharge .pit "North Dakota income tax — adoption tax credit" (0 - adCr)
      (level := .state) (base := fedAd)
      (statute := s!"N.D.C.C. §§ 57-38-01.38(2)-(3), 57-38-30.3(7)(q) (10% of federal adoption credit {fedAd} = {adRaw}, capped at 50% of liability {adCap}); 2026")]

  -- 7. N.D.C.C. §§ 57-38-01.21(2)(a)-(b), 57-38-30.3(7)(e): planned gift and qualified endowment credit
  let endowGift := pos (TaxKernel.K.«endowmentGift».int h)
  let planGift := pos (TaxKernel.K.«plannedGift».int h)
  let endowCap := if married && !mfs then 20000 else 10000
  let cPlanAmt := min endowCap (divR .halfUp (planGift * 40) 100)
  let cEndowAmt := if endowGift >= 5000 then min endowCap (divR .halfUp (endowGift * 40) 100) else 0
  let endowCr := if (cPlanAmt + cEndowAmt) == 0 || tax6 == 0 then 0 else min tax6 (cPlanAmt + cEndowAmt)
  let tax7 := tax6 - endowCr
  let cEndow : List Charge :=
    if endowCr == 0 then [] else
    [flatCharge .pit "North Dakota income tax — qualified endowment and planned gift credit" (0 - endowCr)
      (level := .state) (base := endowGift + planGift)
      (statute := s!"N.D.C.C. §§ 57-38-01.21(2)(a)-(b), 57-38-30.3(7)(e) (40% planned {planGift} + 40% endowment {endowGift} >= $5,000, cap {endowCap} each); 2026")]

  -- 8. N.D.C.C. §§ 57-38-30.5(1)(e)-(f),(3)-(5), 57-38-30.3(7)(j): research and experimental expenditures credit
  let rdExp := pos (TaxKernel.K.«researchExpenses».int h)
  let rdRaw :=
    if rdExp == 0 then 0
    else if TaxKernel.K.«researchAsc».bool h then
      if TaxKernel.K.«researchZeroPrior».bool h then
        let t1 := min rdExp 100000
        let t2 := pos (rdExp - 100000)
        divR .halfUp (t1 * 750 + t2 * 240) 10000
      else
        let priorAvg := pos (TaxKernel.K.«researchPriorAvg».int h)
        let ex := pos (rdExp - divR .halfUp priorAvg 2)
        let t1 := min ex 100000
        let t2 := pos (ex - 100000)
        divR .halfUp (t1 * 1750 + t2 * 560) 10000
    else
      let baseAmt := pos (TaxKernel.K.«researchBaseAmount».int h)
      let ex := pos (rdExp - baseAmt)
      let t1 := min ex 100000
      let t2 := pos (ex - 100000)
      divR .halfUp (t1 * 2500 + t2 * 800) 10000
  let rdCr := if rdRaw == 0 || tax7 == 0 then 0 else min tax7 (min 2000000 rdRaw)
  let tax8 := tax7 - rdCr
  let cRd : List Charge :=
    if rdCr == 0 then [] else
    [flatCharge .pit "North Dakota income tax — research and experimental expenditures credit" (0 - rdCr)
      (level := .state) (base := rdExp)
      (statute := s!"N.D.C.C. §§ 57-38-30.5(1)(e)-(f),(3)-(5), 57-38-30.3(7)(j) (R&D credit {rdRaw}, capped at $2,000,000 and liability); 2026")]

  -- 9. N.D.C.C. §§ 57-38-59.2, 57-38-30.3(1): state lottery winnings withholding (2.50% on proceeds > $5,000)
  let cLot : List Charge :=
    if !TaxKernel.K.«lotteryWinnings».hasEntry h then [] else
    let lot := pos (TaxKernel.K.«lotteryWinnings».int h)
    let due := if lot > 5000 then divR .halfUp (lot * 250) 10000 else 0
    [flatCharge .pit "North Dakota lottery winnings withholding" due
      (level := .state) (base := lot)
      (statute := s!"N.D.C.C. §§ 57-38-59.2, 57-38-30.3(1) (2.50% highest marginal rate on state lottery proceeds > $5,000; proceeds {lot}); 2026")]

  -- 10. N.D.C.C. §§ 57-38-59.4(2)-(4),(6), 57-38-30.3(1): nonresident oil & gas royalty withholding (1.75%)
  let cRoy : List Charge :=
    if !(TaxKernel.K.«nonresident».bool h && (TaxKernel.K.«oilRoyalties».hasEntry h || TaxKernel.K.«oilGasRoyalty».hasEntry h)) then [] else
    let roy := if TaxKernel.K.«oilRoyalties».hasEntry h then pos (TaxKernel.K.«oilRoyalties».int h) else pos (TaxKernel.K.«oilGasRoyalty».int h)
    let exempt := TaxKernel.K.«exemptRoyaltyOwner».bool h || TaxKernel.K.«smallProducerRemitter».bool h || (TaxKernel.K.«royaltyWaiver».bool h && roy < 1000)
    let due := if exempt then 0 else divR .halfUp (roy * 175) 10000
    [flatCharge .pit "North Dakota nonresident oil and gas royalty withholding" due
      (level := .state) (base := roy)
      (statute := s!"N.D.C.C. §§ 57-38-59.4(2)-(4),(6), 57-38-30.3(1) (2.50% - 0.75% = 1.75% on nonresident oil/gas royalties {roy}); 2026")]

  -- 11. N.D.C.C. §§ 57-38-31.1(2)-(3), 57-38-30.3(1): nonresident passthrough withholding (2.50% if >= $1,000 or composite)
  let cPt : List Charge :=
    if !(TaxKernel.K.«nonresident».bool h && (TaxKernel.K.«partnershipIncome».hasEntry h || TaxKernel.K.«ndPartnershipIncome».hasEntry h || TaxKernel.K.«ndPassthroughIncome».hasEntry h)) then [] else
    let ptInc :=
      if TaxKernel.K.«partnershipIncome».hasEntry h then pos (TaxKernel.K.«partnershipIncome».int h)
      else if TaxKernel.K.«ndPartnershipIncome».hasEntry h then pos (TaxKernel.K.«ndPartnershipIncome».int h)
      else pos (TaxKernel.K.«ndPassthroughIncome».int h)
    let due := if ptInc >= 1000 || TaxKernel.K.«compositeReturn».bool h then divR .halfUp (ptInc * 250) 10000 else 0
    [flatCharge .pit "North Dakota nonresident passthrough withholding" due
      (level := .state) (base := ptInc)
      (statute := s!"N.D.C.C. §§ 57-38-31.1(2)-(3), 57-38-30.3(1) (2.50% highest marginal rate on nonresident ND passthrough income {ptInc} >= $1,000); 2026")]

  -- 12. N.D.C.C. § 57-38-62(1),(3)-(4): individual estimated income tax
  let cEst : List Charge :=
    if !(TaxKernel.K.«priorYearNdTax».hasEntry h || TaxKernel.K.«ndEstimatedTax».hasEntry h || TaxKernel.K.«ndWithholding».hasEntry h) then [] else
    let wh := pos (TaxKernel.K.«ndWithholding».int h)
    let curNet := tax8
    let estCurr := pos (curNet - wh)
    let priorExempt := TaxKernel.K.«priorYearNdTax».hasEntry h && TaxKernel.K.«priorYearNdTax».int h < 1000
    let target :=
      if TaxKernel.K.«priorYearNdTax».hasEntry h then min (divR .halfUp (curNet * 90) 100) (pos (TaxKernel.K.«priorYearNdTax».int h))
      else divR .halfUp (curNet * 90) 100
    let due := if priorExempt || estCurr < 1000 then 0 else pos (target - wh)
    [flatCharge .pit "North Dakota estimated income tax" due
      (level := .state) (base := curNet)
      (statute := s!"N.D.C.C. § 57-38-62(1),(3)-(4) (lesser of 90% current net tax {curNet} or 100% prior tax less withholding {wh}; $1,000 threshold); 2026")]

  cSub ++ cRecip ++ cMob ++ cLtc ++ cCare ++ cAd ++ cEndow ++ cRd ++ cLot ++ cRoy ++ cPt ++ cEst

/-! ## Oregon credits, subtractions, QBIRTR and PTE-E tax (uso4, 5 Dec 2026)
Official sources read:
- Oregon DOR Publication OR-17 (2025 Individual Income Tax Guide, 150-101-431, Rev. 01-29-26),
  https://www.oregon.gov/dor/forms/FormsPubs/publication-or-17_101-431_2025.pdf
- Oregon DOR Publication OR-ESTIMATE (2026 Oregon Estimated Income Tax, 150-101-026, Rev. 10-07-25),
  https://www.oregon.gov/dor/forms/FormsPubs/publication-or-estimate_101-026_2026.pdf
- Oregon DOR Kicker page, https://www.oregon.gov/dor/programs/individuals/pages/kicker.aspx
- Oregon DOR Pass-Through Entity Elective (PTE-E) Tax page,
  https://www.oregon.gov/dor/programs/businesses/pages/pass-through-entity-elective-tax.aspx
- Oregon DOR Tax Credits page, https://www.oregon.gov/dor/programs/individuals/pages/credits.aspx

Provisions implemented (guarded on explicit input keys so existing 2025/2026 rows without those keys are unchanged):
1. ORS 291.349 (personal surplus kicker refundable credit): "The kicker on your 2025 personal income tax return will be
   9.863 percent of your 2024 tax liability." Odd-numbered year 2025 only (2026 = 0). Input: `priorYearTax`.
2. Or. Laws 2025, ch. 321 (HB 2339); ORS 315.273 (Oregon Kids Credit): refundable, $1,050/qualifying dependent age <= 5
   (up to 5), non-MFS, qualifying income < $31,550 including excluded foreign earned income added back; full credit at
   <= $26,550, phased out linearly over $5,000 to $0 at $31,550 (2025 indexed figures carried for 2026 until 2026 DOR
   Pub OR-17 publishes updated figures). Guarded on `foreignEarnedIncome` or `orKidsCredit`.
3. Or. Laws 2025, ch. 562 (HB 2087); ORS 316.157 (retirement income credit): nonrefundable, age 62+, household income
   < $22,500 ($45,000 MFJ), Social Security < $7,500 ($15,000 MFJ); 9% of min(retirement income, max(0, (7500/15000 - SS)
   - max(0, hhInc - 15000/30000))), capped at Oregon income tax due. Years 2025 & 2026 (sunset extended to 2032).
   Guarded on `pensionIncome` or `orRetirementCredit`.
4. Or. Laws 2025, ch. 562 (HB 2087); ORS 316.090 (manufactured dwelling park closure credit): $5,000 refundable credit
   for qualifying owner moving out of closing park. Years 2025 & 2026 (sunset extended to 2032). Guarded on
   `manufacturedParkClosure`.
5. Or. Laws 2025, ch. 562 (HB 2087); ORS 316.798, 316.800 (first-time homebuyer savings account subtraction): Table 10
   limits (All others: $6,125 < $104k, $4,900 < $111k, $3,675 < $117k, $2,450 < $123k, $1,225 < $131k, $0 >= $131k;
   MFJ: $12,245 < $149k, $9,795 < $158k, $7,345 < $167k, $4,900 < $176k, $2,450 < $187k, $0 >= $187k; 2025 table
   carried for 2026). Tax reduction computed against 2026 ORS 316.037 schedule. Guarded on `firstTimeHomebuyerContrib`.
6. Or. Laws 2025, ch. 562 (HB 2087); ORS 315.156 (crop donation credit): 25% of wholesale market value of donated crop,
   nonrefundable (3-yr carryforward). Years 2025 & 2026 (sunset extended to 2032). Guarded on `cropDonationValue`.
7. ORS 316.043 (qualified business income reduced tax rate, QBIRTR): Table 4 schedule (7% to $500k; $35,000 + 7.5% to
   $1M; $72,500 + 8% to $2.5M; $192,500 + 9% to $5M; $417,500 + 9.9% over $5M) for pass-through QBI with material
   participation and >= 1 Oregon employee. Years 2025 & 2026. Guarded on `passThroughIncome` and `employees >= 1`.
8. ORS 314.775-.784; SB 1510 (2026) (PTE-E tax): electing S corporation or partnership pays 9% on first $250,000 of
   distributive proceeds and 9.9% on excess over $250,000; extended through tax years beginning before Jan 1, 2028.
   Years 2025 & 2026. Guarded on company `usState = "OR"` and `ptetElection = true`.
-/

def orTax26 (jointLike : Bool) (ti : Int) : Int :=
  let t := pos ti
  let b1 := if jointLike then 9100 else 4550
  let b2 := if jointLike then 22800 else 11400
  let b3 := if jointLike then 250000 else 125000
  let t1 := min t b1
  let t2 := min (pos (t - b1)) (b2 - b1)
  let t3 := min (pos (t - b2)) (b3 - b2)
  let t4 := pos (t - b3)
  divR .halfUp (t1 * 475 + t2 * 675 + t3 * 875 + t4 * 990) 10000

def orFthbsaCap (mfj : Bool) (agi : Int) : Int :=
  if mfj then
    if agi < 149000 then 12245
    else if agi < 158000 then 9795
    else if agi < 167000 then 7345
    else if agi < 176000 then 4900
    else if agi < 187000 then 2450
    else 0
  else
    if agi < 104000 then 6125
    else if agi < 111000 then 4900
    else if agi < 117000 then 3675
    else if agi < 123000 then 2450
    else if agi < 131000 then 1225
    else 0

def orQbirtrTax (qbi : Int) : Int :=
  let q := pos qbi
  if q == 0 then 0
  else if q ≤ 500000 then divR .halfUp (q * 700) 10000
  else if q ≤ 1000000 then 35000 + divR .halfUp ((q - 500000) * 750) 10000
  else if q ≤ 2500000 then 72500 + divR .halfUp ((q - 1000000) * 800) 10000
  else if q ≤ 5000000 then 192500 + divR .halfUp ((q - 2500000) * 900) 10000
  else 417500 + divR .halfUp ((q - 5000000) * 990) 10000

def orKidsCreditAmt (deps qInc : Int) : Int :=
  let d := min 5 (pos deps)
  if d == 0 || qInc ≥ 31550 then 0
  else if qInc ≤ 26550 then d * 1050
  else divR .halfUp (d * 1050 * (31550 - qInc)) 5000

def orRetCreditAmt (mfj : Bool) (maxAge retInc hhInc ss : Int) : Int :=
  let cap := if mfj then 15000 else 7500
  let base := if mfj then 30000 else 15000
  let maxHh := if mfj then 45000 else 22500
  if maxAge < 62 || retInc ≤ 0 || hhInc ≥ maxHh || ss ≥ cap then 0 else
  let line6 := pos (cap - ss)
  let line9 := pos (hhInc - base)
  let line10 := pos (line6 - line9)
  divR .halfUp (min retInc line10 * 9) 100

def orPteTaxAmt (netInc : Int) : Int :=
  let b := pos netInc
  divR .halfUp (min b 250000 * 900 + pos (b - 250000) * 990) 10000

def orCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let h := hr g
  if g.entity == .company || !yearOk g || TaxKernel.K.«usState».str h != "OR" then [] else
  let married := g.household.married
  let mfs := married && TaxKernel.K.«marriedFilingSeparately».bool h
  let mfj := married && !mfs
  let hoh := !married && !g.household.children.isEmpty
  let jointLike := mfj || hoh
  let adultWages := g.household.adults.foldl (fun s a => s + pos a.wages) 0
  let adultSe := g.household.adults.foldl (fun s a => s + pos a.selfEmployment) 0
  let adultPen := g.household.adults.foldl (fun s a => s + pos a.pension) 0
  let wages := if adultWages > 0 then adultWages else pos (TaxKernel.K.«wages».int h)
  let nonPenInc := wages + adultSe + pos g.household.interest + pos g.household.dividends
    + pos g.household.capitalGains + pos g.household.rentalIncome
  let penInc := if TaxKernel.K.«pensionIncome».hasEntry h then pos (TaxKernel.K.«pensionIncome».int h) else adultPen
  let agi := nonPenInc + penInc
  let maxAge := max (pos (TaxKernel.K.«age».int h)) (g.household.adults.foldl (fun m a => max m a.age) 0)
  let orPitOpt := prev.find? (fun c => c.tax == "Oregon income tax")
  let orTaxDue := match orPitOpt with | some c => pos c.due | none => 0
  -- 1. ORS 291.349 personal surplus kicker (2025 only: 9.863% of 2024 tax liability)
  let kicker :=
    if g.year != 2025 then [] else
    let prior := pos (TaxKernel.K.«priorYearTax».int h)
    let cr := divR .halfUp (prior * 9863) 100000
    if cr == 0 then [] else
    [flatCharge .pit "Oregon personal surplus kicker refundable credit" (0 - cr) (level := .state) (base := prior)
      (statute := s!"ORS 291.349 (2025 kicker = 9.863% of 2024 tax liability {prior}; even-numbered years = 0); {g.year}")]
  -- 2. ORS 315.273 / HB 2339 Oregon Kids Credit (adds excluded foreign earned income to qualifying income)
  let kids :=
    if g.year != 2026 || mfs || !(TaxKernel.K.«foreignEarnedIncome».hasEntry h || TaxKernel.K.«orKidsCredit».bool h) then [] else
    let deps : Int :=
      if TaxKernel.K.«dependents».hasEntry h then pos (TaxKernel.K.«dependents».int h)
      else Int.ofNat (g.household.children.filter (fun ch => ch.age ≤ 5)).length
    let fei := pos (TaxKernel.K.«foreignEarnedIncome».int h)
    let qInc := agi + fei
    let cr := orKidsCreditAmt deps qInc
    if cr == 0 then [] else
    [flatCharge .pit "Oregon Kids Credit" (0 - cr) (level := .state) (base := qInc)
      (statute := s!"Or. Laws 2025, ch. 321 (HB 2339); ORS 315.273 ($1,050/dependent age <= 5 up to 5, qualifying income {qInc} incl. foreign earned income {fei}, full <= $26,550, phased out to $0 at $31,550); {g.year}")]
  -- 3. ORS 316.157 / HB 2087 retirement income credit (nonrefundable, age 62+, 9%)
  let ret :=
    if g.year != 2026 || !(TaxKernel.K.«pensionIncome».hasEntry h || TaxKernel.K.«orRetirementCredit».bool h) then [] else
    let ss := pos (TaxKernel.K.«socialSecurity».int h)
    let hhInc := agi + ss
    let rawCr := orRetCreditAmt mfj maxAge penInc hhInc ss
    let cr := match orPitOpt with | some _ => min orTaxDue rawCr | none => rawCr
    if cr == 0 then [] else
    [flatCharge .pit "Oregon retirement income credit" (0 - cr) (level := .state) (base := penInc)
      (statute := s!"Or. Laws 2025, ch. 562 (HB 2087); ORS 316.157 (9% retirement income credit, age {maxAge} >= 62, household income {hhInc}, nonrefundable); {g.year}")]
  -- 4. ORS 316.090 / HB 2087 manufactured dwelling park closure refundable credit ($5,000)
  let park :=
    if g.year != 2026 || !TaxKernel.K.«manufacturedParkClosure».bool h then [] else
    [flatCharge .pit "Oregon manufactured dwelling park closure credit" (-5000) (level := .state) (base := 5000)
      (statute := s!"Or. Laws 2025, ch. 562 (HB 2087); ORS 316.090 ($5,000 refundable credit for manufactured dwelling park closure); {g.year}")]
  -- 5. ORS 316.798, 316.800 / HB 2087 first-time homebuyer savings account subtraction
  let fthb :=
    let contrib := pos (TaxKernel.K.«firstTimeHomebuyerContrib».int h)
    if g.year != 2026 || contrib == 0 then [] else
    let sub := min contrib (orFthbsaCap mfj agi)
    if sub == 0 then [] else
    let red := match orPitOpt with
      | some c =>
        let ti := pos c.relieved
        min (pos c.due) (pos (orTax26 jointLike ti - orTax26 jointLike (pos (ti - sub))))
      | none =>
        let std := if mfj then 5800 else if hoh then 4650 else 2900
        let ti := pos (agi - std)
        pos (orTax26 jointLike ti - orTax26 jointLike (pos (ti - sub)))
    if red == 0 then [] else
    [flatCharge .pit "Oregon first-time homebuyer savings account subtraction" (0 - red) (level := .state) (base := sub)
      (statute := s!"Or. Laws 2025, ch. 562 (HB 2087); ORS 316.798, 316.800 (FTHBSA subtraction {sub} capped per Table 10 by AGI {agi}); {g.year}")]
  -- 6. ORS 315.156 / HB 2087 crop donation credit (25% wholesale value, nonrefundable)
  let crop :=
    let val := pos (TaxKernel.K.«cropDonationValue».int h)
    if g.year != 2026 || val == 0 then [] else
    let rawCr := divR .halfUp (val * 25) 100
    let cr := match orPitOpt with | some _ => min orTaxDue rawCr | none => rawCr
    if cr == 0 then [] else
    [flatCharge .pit "Oregon crop donation credit" (0 - cr) (level := .state) (base := val)
      (statute := s!"Or. Laws 2025, ch. 562 (HB 2087); ORS 315.156 (25% of wholesale crop donation value {val}, nonrefundable); {g.year}")]
  -- 7. ORS 316.043 qualified business income reduced tax rate (QBIRTR)
  let qbirtr :=
    let qbi := pos (TaxKernel.K.«passThroughIncome».int h)
    let emp := pos (TaxKernel.K.«employees».int h)
    let matPart := (h.getObjValD TaxKernel.K.«materialParticipation».name) != Json.bool false
    if g.year != 2026 || qbi == 0 || emp < 1 || !matPart then [] else
    let tax := orQbirtrTax qbi
    [flatCharge .pit "Oregon qualified business income reduced tax rate (QBIRTR)" tax (level := .state) (base := qbi)
      (statute := s!"ORS 316.043 (Table 4 reduced rate 7% to 9.9% on qualifying pass-through QBI {qbi} with {emp} Oregon employee(s)); {g.year}")]
  kicker ++ kids ++ ret ++ park ++ fthb ++ crop ++ qbirtr

def orPteCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  if TaxKernel.K.«usState».str c != "OR" || !TaxKernel.K.«ptetElection».bool c then [] else
  let et := TaxKernel.K.«entityType».str c
  let eligible := et == "S_corp" || et == "s_corp" || et == "partnership" || et == "llc_partnership" || et == ""
  if !eligible then [] else
  let base := if pos (TaxKernel.K.«netIncome».int c) > 0 then pos (TaxKernel.K.«netIncome».int c) else pos g.company.profit
  let tax := orPteTaxAmt base
  if tax == 0 then [] else
  [flatCharge .cit "Oregon pass-through entity elective (PTE-E) tax" tax (level := .state) (base := base)
    (statute := s!"ORS 314.775-.784; SB 1510 (2026) (9% on first $250,000 + 9.9% on excess over $250,000 of distributive proceeds {base}; extended before 2028); {g.year}")]

def orPteFamily : Family :=
  { name := "1311 Oregon pass-through entity elective (PTE-E) tax (ORS 314.775-.784)",
    covers := [.cit],
    run := fun _ g _ => orPteCharges g }


def family : Family :=
  { name := "1310 US rules between states (VA § 58.1-332, DE § 1111, IA § 422.8(1), IL 5/601(b)(3), MD § 10-703 credits)",
    covers := [.pit],
    run := fun _ g prev => vaCharges g prev ++ deCharges g prev ++ iaCharges g prev ++ ilCharges g prev ++ mdCharges g prev ++ ndCharges g prev ++ orCharges g prev}


/-! ## Wyoming, W.S. 39-13-109(c)(v)-(vi) (2025 HB0039 § 1, eff. July 1, 2025)

Official texts read:
- Wyoming Statutes Title 39 (`https://wyoleg.gov/statutes/compress/title39.pdf`, sha256 `c7a5dd52faea30903d707e4e6a412cd1d7066b0ce16dedae3cda98eba79de0a6`), W.S. 39-13-109(c)(v)-(vi);
- 2025 Enrolled Act No. 29 (HB0039, held copy `exchange/law/US/wy_enrolled_2025_HB0039.pdf`, sha256 `4f607728eb7ae843997eca3142c3e93b6e3e0dd182e48049787d77c05c214150`, eff. July 1, 2025);
- WY Economic Analysis Division 2025 Median Household Income (Feb 19, 2026) and WY DOR 2025 County Median Property Tax Calculation + 2025 Property Tax Refund Program Brochure (COLI-adjusted asset cap $169,866/adult for the 2025 tax year / 2026 refund cycle, deadline June 1, 2026).

Conditions modelled:
- State refund `(v)`: WY principal residence (`usState == "WY"`, `homeowner` default true), 5-year residency (`wyResidencyYears`, default 5), occupied >= 9 months (`occupancyMonths`, default 12), household income <= greater of 145% county or statewide median (`householdIncome` else `g.household.wages`), non-exempt assets <= $169,866 × adult count (waived if `propertyTaxPaid * 10 > householdIncome`, excluding statutory items (I)-(VI)), refund <= 75% prior-year property tax and <= 1/2 county median residential property tax (when county or `countyMedianPropertyTax` provided), tiered 100% (<=125%) or 65% (125%-145%).
- County-optional refund `(vi)`: fires for Teton County (unless `countyOptionalRefund == false`) or when `countyOptionalRefund == true`; occupied > 9 months; household income <= 145% county median; same asset cap (or stricter county cap via `countyAssetCapPerAdult`) waived if `propertyTaxPaid * 10 > householdIncome`; refund <= min(75%, `countyMaxRefundPct`) of prior-year tax and <= 1/2 county median residential tax, adjusted 100%/65%; combined state + county refund capped at 100% of prior-year property tax.
-/

/-- 2025 tax year / 2026 refund cycle WY county table: (canonical lowercase name, 125% MHI USD, 145% MHI USD, 1/2 county median residential property tax in cents). -/
def wyCountyData25 (countyRaw : String) : Option (Int × Int × Int) :=
  let c := ((countyRaw.toLower).replace " county" "").trimAscii.toString
  match c with
  | "albany"      => some (82500, 95700, 81591)
  | "big horn"    => some (83250, 96570, 43679)
  | "campbell"    => some (116775, 135459, 64591)
  | "carbon"      => some (94050, 109098, 41230)
  | "converse"    => some (107138, 124280, 56373)
  | "crook"       => some (108175, 125483, 58579)
  | "fremont"     => some (85413, 99079, 65020)
  | "goshen"      => some (76963, 89277, 45662)
  | "hot springs" => some (78863, 91481, 44699)
  | "johnson"     => some (96713, 112187, 73650)
  | "laramie"     => some (105938, 122888, 79672)
  | "lincoln"     => some (121638, 141100, 80047)
  | "natrona"     => some (94138, 109200, 60835)
  | "niobrara"    => some (81938, 95048, 22944)
  | "park"        => some (95925, 111273, 96546)
  | "platte"      => some (87900, 101964, 48408)
  | "sheridan"    => some (97363, 112941, 89484)
  | "sublette"    => some (112663, 130689, 72095)
  | "sweetwater"  => some (98313, 114043, 60629)
  | "teton"       => some (175650, 203754, 436955)
  | "uinta"       => some (103750, 120350, 56642)
  | "washakie"    => some (85788, 99514, 50954)
  | "weston"      => some (97438, 113028, 43828)
  | _             => none

def wyStateMhi125_25 : Int := 98313
def wyStateMhi145_25 : Int := 114043
def wyAssetCapPerAdult25 : Int := 169866

def wyTierPct (income m125 m145 : Int) : Int :=
  if income ≤ m125 then 100
  else if income ≤ m145 then 65
  else 0

/-- Compute WY state refund (USD) and county-optional refund (USD) for a 2026-cycle household. -/
def wyComputeRefunds (taxPaid income nonExemptAssets adults resYears occMonths : Int)
    (isHomeowner : Bool) (countyData : Option (Int × Int × Int))
    (overrideCountyMedTaxCents overrideCountyMhi125 overrideCountyMhi145 : Int)
    (countyOptEnabled : Bool) (countyMaxPct countyAssetCapPerAdult : Int) : Int × Int :=
  if taxPaid ≤ 0 || !isHomeowner then (0, 0) else
  let waiver := taxPaid * 10 > income
  let stateAssetOk := waiver || nonExemptAssets ≤ wyAssetCapPerAdult25 * adults
  let (c125, c145, cHalfMedCents, hasCounty) :=
    match countyData with
    | some (m125, m145, halfCents) =>
      let hCents := if overrideCountyMedTaxCents > 0 then overrideCountyMedTaxCents / 2 else halfCents
      let m125' := if overrideCountyMhi125 > 0 then overrideCountyMhi125 else m125
      let m145' := if overrideCountyMhi145 > 0 then overrideCountyMhi145 else m145
      (m125', m145', hCents, true)
    | none =>
      if overrideCountyMedTaxCents > 0 || overrideCountyMhi125 > 0 || overrideCountyMhi145 > 0 then
        (overrideCountyMhi125, overrideCountyMhi145, overrideCountyMedTaxCents / 2, true)
      else (0, 0, 0, false)
  let effState125 := max wyStateMhi125_25 c125
  let effState145 := max wyStateMhi145_25 c145
  let stateTier := wyTierPct income effState125 effState145
  let stateRefund :=
    if resYears < 5 || occMonths < 9 || !stateAssetOk || stateTier == 0 then 0 else
    let pct75Cents := taxPaid * 75
    let capCents := if cHalfMedCents > 0 then min pct75Cents cHalfMedCents else pct75Cents
    divR .halfUp (capCents * stateTier) 10000
  let countyRefund :=
    if !countyOptEnabled || !hasCounty || occMonths ≤ 9 then 0 else
    let effCapPerAdult := if countyAssetCapPerAdult > 0 then min wyAssetCapPerAdult25 countyAssetCapPerAdult else wyAssetCapPerAdult25
    let countyAssetOk := waiver || nonExemptAssets ≤ effCapPerAdult * adults
    let cTier := if c125 > 0 && c145 > 0 then wyTierPct income c125 c145 else stateTier
    if !countyAssetOk || cTier == 0 then 0 else
    let maxPct := if countyMaxPct > 0 then min 75 countyMaxPct else 75
    let pctCents := taxPaid * maxPct
    let capCents := if cHalfMedCents > 0 then min pctCents cHalfMedCents else pctCents
    let rawCounty := divR .halfUp (capCents * cTier) 10000
    min rawCounty (pos (taxPaid - stateRefund))
  (stateRefund, countyRefund)

def wyPropertyRefundCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 || g.entity != .household then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "WY" || !TaxKernel.K.«propertyTaxPaid».hasEntry h then [] else
  let taxPaid := pos (TaxKernel.K.«propertyTaxPaid».int h)
  if taxPaid == 0 then [] else
  let isHomeowner := if TaxKernel.K.«homeowner».hasEntry h then TaxKernel.K.«homeowner».bool h else true
  let income := if TaxKernel.K.«householdIncome».hasEntry h then pos (TaxKernel.K.«householdIncome».int h) else pos (g.household.gross)
  let resYears := if TaxKernel.K.«wyResidencyYears».hasEntry h then TaxKernel.K.«wyResidencyYears».int h else 5
  let occMonths := if TaxKernel.K.«occupancyMonths».hasEntry h then TaxKernel.K.«occupancyMonths».int h else 12
  let adultsFromJson := Int.ofNat (g.household.adults.filter (fun a => a.age >= 18)).length
  let adultsDefault := max (if g.household.married then 2 else 1) adultsFromJson
  let adults := if TaxKernel.K.«adultCount».hasEntry h then max 1 (TaxKernel.K.«adultCount».int h) else adultsDefault
  let excludedAssets :=
    pos (TaxKernel.K.«primaryHomeValue».int h) + pos (TaxKernel.K.«personalVehicleValue».int h) +
    pos (TaxKernel.K.«householdFurnishingsValue».int h) + pos (TaxKernel.K.«retirementAccountValue».int h) +
    pos (TaxKernel.K.«lifeInsuranceCashValue».int h) + pos (TaxKernel.K.«medicalSavingsValue».int h)
  let nonExemptAssets :=
    if TaxKernel.K.«nonExemptAssets».hasEntry h then pos (TaxKernel.K.«nonExemptAssets».int h)
    else pos (pos (TaxKernel.K.«assets@amount».int h) - excludedAssets)
  let countyStr := TaxKernel.K.«county».str h
  let countyNorm := ((countyStr.toLower).replace " county" "").trimAscii.toString
  let countyData := wyCountyData25 countyStr
  let overrideMedTaxCents := pos (TaxKernel.K.«countyMedianPropertyTax».int h) * 100
  let overrideMedInc := pos (TaxKernel.K.«countyMedianIncome».int h)
  let overrideMhi125 := if overrideMedInc > 0 then divR .halfUp (overrideMedInc * 125) 100 else 0
  let overrideMhi145 := if overrideMedInc > 0 then divR .halfUp (overrideMedInc * 145) 100 else 0
  let countyOptEnabled :=
    if TaxKernel.K.«countyOptionalRefund».hasEntry h then TaxKernel.K.«countyOptionalRefund».bool h
    else countyNorm == "teton"
  let countyMaxPct := pos (TaxKernel.K.«countyMaxRefundPct».int h)
  let countyAssetCap := pos (TaxKernel.K.«countyAssetCapPerAdult».int h)
  let (stateRef, countyRef) :=
    wyComputeRefunds taxPaid income nonExemptAssets adults resYears occMonths isHomeowner
      countyData overrideMedTaxCents overrideMhi125 overrideMhi145
      countyOptEnabled countyMaxPct countyAssetCap
  let stateCh :=
    charge .propertyRecurrent "Wyoming state property tax refund" taxPaid id (fun _ => 0)
      (credit := stateRef) (refundable := true) (level := .state)
      (statute := s!"W.S. 39-13-109(c)(v)(A)-(C) (2025 HB0039 § 1; principal-residence refund up to 75% prior-year tax {taxPaid} capped at 1/2 county median residential tax, income <=145% median, assets <=$169,866/adult waived if tax >10% income); {g.year}")
  let countyCh :=
    if !countyOptEnabled then [] else
    [charge .propertyRecurrent "Wyoming county-optional property tax refund" taxPaid id (fun _ => 0)
      (credit := countyRef) (refundable := true) (level := .local)
      (statute := s!"W.S. 39-13-109(c)(vi)(A)-(E) (2025 HB0039 § 1; county-optional refund additional to state refund, combined state+county <=100% prior-year tax {taxPaid}); {g.year}")]
  [stateCh] ++ countyCh

def wyPropertyRefundFamily : Family :=
  { name := "1312 Wyoming state and county-optional property tax refunds (W.S. 39-13-109(c)(v)-(vi))",
    covers := [.propertyRecurrent],
    run := fun _ g _ => wyPropertyRefundCharges g }


/-! ## Nebraska property taxes & credits (Neb. Rev. Stat. §§ 77-120, 77-201, 77-4209 to 77-4212, 77-6201 to 77-6204, 77-7301 to 77-7305)

Official texts read (Nebraska Department of Revenue, fetched 2026-12-04):
1. Real Property Tax Credit & School District Property Tax Relief Credit (2026):
   - NE DOR PAD News Release (Sep 15, 2026), `NewsRelease_2026_Real_Property_Tax_Credit_and_School_Dist_Prop_Tax_Relief_Credit.pdf`
     (sha256 text `0a2be45a3a136ff71c71d3778b46e07b51e6d07912229501ee099f735dbc50e5`):
     "Real property (non-agland) tax credit rate is $118.87 per $100,000 of valuation. Agland tax credit rate is $142.64 per $100,000 of valuation."
     "For tax year 2026-2027, the School District Property Tax Relief Credit Fund (the School Credit) will provide $809,538,045 to directly reduce school taxes paid by Nebraska taxpayers."
     Total 2026 Real Property Tax Credit fund: $495,526,087 ($312,131,882 non-agland; $183,394,205 agland).
   - NE DOR PAD 2024 & 2025 Comparison of Value & Tax (`CompVT`, 94 STATE TOTAL COUNTY, sha256 text `60a19a7b2c7932c7c3b86f971b4e1a1a33ccd43d55702f84969a995b44406ef4`):
     2025 statewide residential avg rate = 1.7244%, agland avg rate = 1.0298%, Schools Total Non-bond = $2,976,438,667 (53.27% of $5,587,369,523 total property taxes).
   - Years in force: 2026 (2026 certified credit rates; guarded to `g.year == 2026`).
   - Conditions: Nebraska real property (`usState` == "NE" + `propertyTaxPaid`/`neRealPropertyValue`/`neAglandValue`/`schoolPropertyTax`) - modelled; agland classification (`isAgland` / `neAglandValue`) - input flag/value; parcel-level non-bond school district levy share (`schoolPropertyTax` / `sdpCreditRatePct`) - input overrides, defaulting to 2025 statewide CTL averages (53.27% non-bond school share, $809,538,045 / $2,976,438,667 = 27.1982% statewide school credit ratio); tax-statement credit cap <= property tax paid - modelled.
2. Tangible Personal Property Tax (2025-2026):
   - NE DOR Title 350 NAC Ch. 20, REG-20-001.05–001.07 (Neb. Rev. Stat. § 77-120, sha256 text `9d5bf520f0ec3cac2e2809f26f30b6c98acf9572a87d15b2d1482ff15c5acc94`):
     "Net book value shall be the Nebraska adjusted basis of tangible personal property multiplied by the appropriate Nebraska depreciation factor. Net book value as a percentage of Nebraska adjusted basis is premised upon the 150 percent declining balance method, switching to straight line, with a one-half-year convention."
   - NE DOR Personal Property Changes Guidance Bulletin (Rev. 9-2020, Neb. Laws 2020 LB 1107, sha256 text `ca51db5edfb155e4071154884c316b88b5e901826c9289c02f372a2ddbcc152a`):
     "This eliminates the personal property exemption for the first $10,000 of valuation of a taxpayer's tangible personal property in each tax district for tax year 2020 and each tax year thereafter."
   - NE DOR CompVT 2025 (94 STATE TOTAL COUNTY): Commercial Personal Property avg rate = 1.5970%; Agricultural Personal Property avg rate = 1.0478%.
   - Years in force: 2025 and 2026.
   - Conditions: Nebraska situs (`usState` == "NE" + `businessEquipment`/`neAdjustedBasis`) - modelled; § 77-120 recovery period & depreciation year (`recoveryPeriod`, `depreciationYear`) - optional input (when omitted, input is treated as net book value); Beginning Farmer exemption up to $100,000 under §§ 77-202(11), 77-5209.02 (`beginningFarmerExempt` + `isAg`) - input flag; local consolidated tax rate (`localRatePct`) - input override, defaulting to 2025 CTL statewide avg (1.5970% commercial, 1.0478% ag).
3. Nameplate Capacity Tax (2025-2026):
   - NE DOR Property Assessment Directive 24-3 (Sep 30, 2024, Neb. Rev. Stat. §§ 77-6201 to 77-6204, sha256 text `c393df5eee86daf32cf2c3b59735483c2f917dbc3e2ec8bf6d4988e6107bc424`):
     "If the total nameplate capacity for any facility is 100 kilowatts or greater, the facility is required to remit the nameplate capacity tax to the State of Nebraska."
   - NE DOR Form 424-AR (sha256 text `378c3d5905d5c75859f530661d5002d6a9e468e16a1b8d3dbb9558d7c6cea90d`):
     "Annual Nameplate Capacity Tax (Multiply line 1 by $3,518. Round to the nearest dollar)"
   - Years in force: 2025 and 2026.
   - Conditions: Nebraska renewable energy generation facility (`usState` == "NE" + `renewableCapacityMW`/`renewableCapacityKW`) - modelled; 100 kW statutory threshold (§ 77-6203) - modelled; customer-generator / public-power exemption (§ 77-6203(2)(a), `customerGenerator` / `exemptFacility`) - input flag; prorated first-year commercial operation date - not modelled unless adjusted in input capacity.
-/

/-- Parse a JSON number field scaled by `10^scalePow10` (half-up if input has more decimals than `scalePow10`). -/
def jsonScaled (j : Json) (k : String) (scalePow10 : Nat) : Int :=
  match (j.getObjVal? k).toOption with
  | some (.num n) =>
    if n.exponent ≤ scalePow10 then
      n.mantissa * ((10 : Int) ^ (scalePow10 - n.exponent))
    else
      divR .halfUp n.mantissa ((10 : Int) ^ (n.exponent - scalePow10))
  | _ => 0

/-- Neb. Rev. Stat. § 77-120 Nebraska depreciation factor in basis points (10000 = 100.00%). -/
def neDepFactorBps (recoveryPeriod yearIdx : Int) : Int :=
  let tbl : List Int :=
    match recoveryPeriod with
    | 3  => [7500, 3750, 1250]
    | 5  => [8500, 5950, 4165, 2499, 833]
    | 7  => [8929, 7016, 5513, 4288, 3063, 1838, 613]
    | 10 => [9250, 7862, 6683, 5681, 4807, 3933, 3059, 2185, 1311, 437]
    | 15 => [9500, 8550, 7695, 6925, 6232, 5609, 5019, 4429, 3838, 3248, 2657, 2067, 1476, 886, 295]
    | 20 => [9625, 8903, 8235, 7618, 7046, 6518, 6029, 5577, 5131, 4685, 4238, 3792, 3346, 2900, 2454, 2008, 1562, 1115, 669, 223]
    | _  => []
  if yearIdx ≤ 0 then 0 else
  match tbl[(yearIdx - 1).toNat]? with
  | some f => f
  | none => 0

/-- Nebraska 2026 Real Property Tax Credit (§§ 77-4209 to 77-4212) and School District Property Tax Relief Credit (§§ 77-7301 to 77-7305).
Returns `(realPropCredit, schoolPropCredit)`. -/
def neRealPropCredits26 (propTaxPaid nonAgValIn agValIn schoolTaxIn : Int) (isAgland : Bool) (sdpRateE8 : Int) : Int × Int :=
  let nonAgVal :=
    if nonAgValIn > 0 then nonAgValIn
    else if !isAgland && agValIn == 0 && propTaxPaid > 0 then divR .halfUp (propTaxPaid * 100000000) 1724400
    else 0
  let agVal :=
    if agValIn > 0 then agValIn
    else if isAgland && nonAgValIn == 0 && propTaxPaid > 0 then divR .halfUp (propTaxPaid * 100000000) 1029800
    else 0
  let rawRealCr := divR .halfUp (nonAgVal * 11887) 10000000 + divR .halfUp (agVal * 14264) 10000000
  let realCr := if propTaxPaid > 0 then min propTaxPaid rawRealCr else rawRealCr
  let eligSchool :=
    if schoolTaxIn > 0 then schoolTaxIn
    else if propTaxPaid > 0 then divR .halfUp (propTaxPaid * 5327) 10000
    else 0
  let rawSchoolCr :=
    if eligSchool ≤ 0 then 0
    else if sdpRateE8 > 0 then min eligSchool (divR .halfUp (eligSchool * sdpRateE8) 100000000)
    else min eligSchool (divR .halfUp (eligSchool * 809538045) 2976438667)
  let schoolCr :=
    if propTaxPaid > 0 then min rawSchoolCr (pos (propTaxPaid - realCr))
    else rawSchoolCr
  (realCr, schoolCr)

/-- Nebraska Tangible Personal Property Tax (§§ 77-120, 77-201(5), 77-202(11), LB 1107). Returns `(taxableVal, tax)`. -/
def nePersonalPropTax (basis recoveryPeriod depYear : Int) (isAg beginningFarmer : Bool) (rateE8Override : Int) : Int × Int :=
  let nbv :=
    if recoveryPeriod > 0 then divR .halfUp (basis * neDepFactorBps recoveryPeriod depYear) 10000
    else basis
  let taxable := if isAg && beginningFarmer then pos (nbv - 100000) else pos nbv
  let rateE8 :=
    if rateE8Override > 0 then rateE8Override
    else if isAg then 1047800
    else 1597000
  (taxable, divR .halfUp (taxable * rateE8) 100000000)

/-- Nebraska Nameplate Capacity Tax (§§ 77-6201 to 77-6204): $3,518/MW for facilities >= 100 kW, unless exempt. -/
def neNameplateTax (capKW : Int) (exempt : Bool) : Int :=
  if exempt || capKW < 100 then 0
  else divR .halfUp (capKW * 3518) 1000

def nePropertyCharges (g : CanonGlobal) : List Charge :=
  if !yearOk g then [] else
  let obj := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else hr g
  if TaxKernel.K.«usState».str obj != "NE" then [] else
  let realCrCharges :=
    if g.year != 2026 then [] else
    let hasReal := TaxKernel.K.«propertyTaxPaid».hasEntry obj || TaxKernel.K.«neRealPropertyValue».hasEntry obj || TaxKernel.K.«neAglandValue».hasEntry obj || TaxKernel.K.«schoolPropertyTax».hasEntry obj
    if !hasReal then [] else
    let propTaxPaid := pos (TaxKernel.K.«propertyTaxPaid».int obj)
    let nonAgValIn := pos (TaxKernel.K.«neRealPropertyValue».int obj)
    let agValIn := pos (TaxKernel.K.«neAglandValue».int obj)
    let schoolTaxIn := pos (TaxKernel.K.«schoolPropertyTax».int obj)
    let isAgland := TaxKernel.K.«isAgland».bool obj
    let sdpRateE8 := pos (jsonScaled obj "sdpCreditRatePct" 6)
    let (realCr, schoolCr) := neRealPropCredits26 propTaxPaid nonAgValIn agValIn schoolTaxIn isAgland sdpRateE8
    let baseReal := if propTaxPaid > 0 then propTaxPaid else nonAgValIn + agValIn
    let c1 :=
      if realCr == 0 && nonAgValIn == 0 && agValIn == 0 && propTaxPaid == 0 then [] else
      [charge .propertyRecurrent "Nebraska real property tax credit" baseReal id (fun _ => 0)
        (credit := realCr) (refundable := true) (level := .state)
        (statute := s!"Neb. Rev. Stat. §§ 77-4209 to 77-4212 (2026 NE DOR News Release Sep 15, 2026: $118.87 per $100,000 non-agland, $142.64 per $100,000 agland; $495,526,087 fund); 2026")]
    let c2 :=
      if schoolCr == 0 && schoolTaxIn == 0 && propTaxPaid == 0 then [] else
      let baseSch := if schoolTaxIn > 0 then schoolTaxIn else divR .halfUp (propTaxPaid * 5327) 10000
      [charge .propertyRecurrent "Nebraska school district property tax relief credit" baseSch id (fun _ => 0)
        (credit := schoolCr) (refundable := true) (level := .state)
        (statute := s!"Neb. Rev. Stat. §§ 77-7301 to 77-7305 (2026-2027 NE DOR News Release Sep 15, 2026: $809,538,045 fund reducing non-bond school property taxes; statewide CTL non-bond share 53.27%, credit ratio 27.20%); 2026")]
    c1 ++ c2
  let persPropCharges :=
    let hasPers := TaxKernel.K.«businessEquipment».hasEntry obj || TaxKernel.K.«neAdjustedBasis».hasEntry obj
    if !hasPers then [] else
    let basis := if TaxKernel.K.«neAdjustedBasis».hasEntry obj then pos (TaxKernel.K.«neAdjustedBasis».int obj) else pos (TaxKernel.K.«businessEquipment».int obj)
    let recPer := pos (TaxKernel.K.«recoveryPeriod».int obj)
    let depYr := if TaxKernel.K.«depreciationYear».hasEntry obj then TaxKernel.K.«depreciationYear».int obj else 1
    let isAg := TaxKernel.K.«isAg».bool obj || TaxKernel.K.«isAgricultural».bool obj
    let begFarm := TaxKernel.K.«beginningFarmerExempt».bool obj
    let rateE8Override := pos (jsonScaled obj "localRatePct" 6)
    let (taxable, tax) := nePersonalPropTax basis recPer depYr isAg begFarm rateE8Override
    [flatCharge .propertyRecurrent "Nebraska tangible personal property tax" tax (level := .local) (base := taxable)
      (statute := s!"Neb. Rev. Stat. §§ 77-120, 77-201(5), 77-1201; 350 NAC Ch. 20; LB 1107 ($10,000 exemption repealed post-2019; 2025 CTL avg rate 1.5970% commercial / 1.0478% ag; taxable net book value {taxable}); {g.year}")]
  let nameplateCharges :=
    let hasNp := TaxKernel.K.«renewableCapacityMW».hasEntry obj || TaxKernel.K.«renewableCapacityKW».hasEntry obj
    if !hasNp then [] else
    let capKW :=
      if TaxKernel.K.«renewableCapacityKW».hasEntry obj then pos (jsonScaled obj "renewableCapacityKW" 0)
      else pos (jsonScaled obj "renewableCapacityMW" 3)
    let exempt := TaxKernel.K.«customerGenerator».bool obj || TaxKernel.K.«exemptFacility».bool obj
    let tax := neNameplateTax capKW exempt
    [flatCharge .propertyRecurrent "Nebraska nameplate capacity tax" tax (level := .state) (base := capKW)
      (statute := s!"Neb. Rev. Stat. §§ 77-6201 to 77-6204; NE DOR Directive 24-3 & Form 424-AR ($3,518 per MW for facilities >= 100 kW; capacity {capKW} kW, exempt={exempt}); {g.year}")]
  realCrCharges ++ persPropCharges ++ nameplateCharges

def nePropertyFamily : Family :=
  { name := "1313 Nebraska property tax credits, personal property tax & nameplate capacity tax (Neb. Rev. Stat. §§ 77-120, 77-4209, 77-6203, 77-7301)",
    covers := [.propertyRecurrent],
    run := fun _ g _ => nePropertyCharges g }


/-!
### Nebraska Corporate Income Tax, Local Option Sales Tax, Municipal Occupation Taxes, and Remote Seller / MMP Sales Tax (2026)

Official Nebraska Department of Revenue (DOR) texts read and verified (2026-12-04):
1. Corporate Income Tax (USC-NE-2f58f9ef):
   - 2026 Nebraska Corporation Estimated Income Tax Payment Voucher & Worksheet, Form 1120N-ES (Rev. 1/2026),
     `https://revenue.nebraska.gov/sites/default/files/doc/tax-forms/2025/f_1120N-ES.pdf`:
     "2026 Nebraska Estimated Income Tax Rate. The tax rate for corporate taxpayers and S corporations electing
     to be subject to tax is 4.55% on all Nebraska taxable income." (Neb. Rev. Stat. § 77-2734.02; LB 754 (2023)).
   - 2025 Nebraska Corporation Income Tax Booklet (Form 1120N),
     `https://revenue.nebraska.gov/sites/default/files/doc/tax-forms/2025/f_Corp_Booklet.pdf`:
     Schedule I single-sales-factor apportionment rounded to six decimal places with market-based sourcing
     ("For additional information, see Neb. Rev. Stat. § 77-2734.14"), Form 1120N Line 16 Form 3800N Nonrefundable
     Credit and Line 24 Form 3800N Refundable Credit.
   - Nebraska Incentives Credit Computation, Form 3800N (Tax Year 2025),
     `https://revenue.nebraska.gov/sites/default/files/doc/incentives/f_3800N_Tax_Year_2025.pdf`:
     Line 4 nonrefundable incentive credits (incl. Line 11 NHTC, Line 14 NMTC, Line 15 AHTC; cannot exceed tax
     liability); Line 5 refundable incentive credits.
   - Year in force: 2026 (guarded strictly to `g.year == 2026`).
   - Conditions: `usState == "NE"` and `corporateIncome` present (without legacy `neCorpIncomeTax`/`neCorporateIncome`
     object) - modelled; C corporation or electing S corporation (`isSCorp`, `ptetElection`/`electTaxable`) - input flags;
     single-sales-factor market-based apportionment (`neSales`, `totalSales`, default 100% NE if omitted) - modelled;
     Form 3800N nonrefundable credits (`form3800nNonrefundable`, `historicCredit`, `newMarketsCredit`,
     `affordableHousingCredit`, `otherNonrefundableCredits`) capped at gross tax - modelled; Form 3800N refundable
     credits (`form3800nRefundable`) - modelled; unitary combined group elimination and credit carryforwards - not modelled.

2. Local Option Revenue Act Local Sales & Use Tax (USC-NE-b4915985):
   - Nebraska Jurisdictions with Local Sales and Use Tax Rates, Effective July 1, 2026,
     `https://revenue.nebraska.gov/sites/default/files/doc/tax-forms/2026/salestax/slstax_rates_07-01-2026.pdf`;
     Local Sales and Use Tax Information,
     `https://revenue.nebraska.gov/businesses/sales-and-use-tax/local-sales-and-use-tax-information`
     (Neb. Rev. Stat. §§ 77-27,142 to 77-27,143; §§ 13-319, 13-324):
     municipalities and counties impose local option sales & use tax atop the 5.5% state rate (§ 77-2703):
     e.g., Omaha 1.5% (7.0% total), Lincoln 1.75% (7.25% total), Bellevue/Fremont/Kearney/Scottsbluff 1.5% (7.0%),
     Beatrice/Grand Island/Norfolk/Waterloo 2.0% (7.5%), Auburn/Dakota City 1.0% (6.5%), Dakota County 0.5% (6.0%,
     "only added to the state rate for sales made in Dakota County when the location is outside of a municipality
     that imposes a local sales and use tax rate").
   - Year in force: 2026 (`g.year == 2026`).
   - Conditions: input key `neLocalOptionSales` (`taxableSales`, `jurisdiction` or `localRateBp` capped at 200 bp,
     `inImposingMunicipality` flag for Dakota County, optional `includeStateTax` flag) - modelled; Good Life District
     special state rate reductions - not modelled.

3. Municipal Occupation Taxes & Sales Tax Base Inclusion (USC-NE-45deaff0):
   - Nebraska DOR Occupation Taxes Guidance, `https://revenue.nebraska.gov/government/occupation-taxes`:
     Metropolitan (§§ 14-109, 18-1208), Primary (§§ 15-202, 18-1208), First (§§ 16-205, 18-1208), and Second
     (§§ 17-525, 18-1208) class cities may levy municipal occupation taxes ("The occupation tax rate is set by the
     city imposing it. The rate may vary from city to city, and by type of occupation or business activity within
     the city."). Under Neb. Rev. Stat. § 77-2701.35(3)(c) and 316 NAC 1-007.01: "If a retailer selling items or
     services subject to sales tax chooses to show the occupation tax on the customer's bill, the occupation tax is
     part of gross receipts. In this case, the occupation tax must be included in the sales price before calculating
     the state and any applicable local sales tax."
   - Year in force: 2026 (`g.year == 2026`).
   - Conditions: input key `neLocalOccupationTax` (`grossReceipts`, city-set `occupationTaxRateBp`, optional
     `subjectToSalesTax`, `itemizedOnBill` [default true], `localSalesRateBp`) - modelled.

4. Remote Seller & Multivendor Marketplace Platform Sales Tax (USC-NE-5e5f1d48):
   - LB 284 (2019), `https://revenue.nebraska.gov/sites/revenue.nebraska.gov/files/doc/info/legislation/2019/LB284.pdf`,
     enacting Neb. Rev. Stat. § 77-2701.13(2)-(3), and DOR Notice to Remote Sellers and Marketplace Facilitators,
     `https://revenue.nebraska.gov/businesses/sales-and-use-tax/notice-remote-sellers-and-marketplace-facilitators`:
     engaged in business if "(a) Such retailer made total retail sales of property in this state that exceeded one
     hundred thousand dollars in the previous or current calendar year; or (b) Such retailer made retail sales in
     this state in two hundred or more separate transactions in the previous or current calendar year." Same nexus
     test applies to multivendor marketplace platforms; remote seller relieved of collection on sales facilitated
     by an MMP collecting and remitting Nebraska sales tax. State rate 5.5% (§ 77-2703) plus applicable local rate.
   - Year in force: 2026 (`g.year == 2026`).
   - Conditions: input key `neRemoteSellerSales` (`taxableSales`, `priorYearSales`, `currentYearSales` [defaults to
     `taxableSales`], `priorYearTransactions`, `currentYearTransactions`, `marketplaceCollectedSales`,
     `localRateBp`) - modelled; physical nexus and product-specific exemptions - not modelled.
-/

def neInput (g : CanonGlobal) (k : String) : Option Json :=
  if has (hr g) k then some ((hr g).getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- NE 2026 corporate income tax (Neb. Rev. Stat. §§ 77-2734.02, 77-2734.14; Form 1120N-ES 2026; Form 3800N).
    Returns `(apportionBase, grossTax, appliedTotalCredit)`. -/
def neCorpTax26 (corpInc neSales totalSales nonrefCr refCr : Int) (isSCorp electTax : Bool) : Int × Int × Int :=
  if isSCorp && !electTax then (0, 0, 0)
  else
    let inc := pos corpInc
    let apportionBase :=
      if totalSales > 0 then
        let factorE6 := min 1000000 (divR .halfUp (pos neSales * 1000000) totalSales)
        divR .halfUp (inc * factorE6) 1000000
      else inc
    let grossTax := divR .halfUp (apportionBase * 455) 10000
    let appliedNonref := min grossTax (pos nonrefCr)
    (apportionBase, grossTax, appliedNonref + pos refCr)

/-- NE 2026 Local Option Revenue Act local sales tax rate in basis points (DOR schedule eff. 2026-07-01). -/
def neLocalSalesRateBp26 (jur : String) (overrideBp : Int) (inImposingMuni : Bool) : Int :=
  if overrideBp > 0 then min (pos overrideBp) 200
  else
    match jur.trimAscii.toString.toLower with
    | "omaha" | "bellevue" | "fremont" | "kearney" | "scottsbluff" => 150
    | "lincoln" => 175
    | "beatrice" | "grand island" | "norfolk" | "waterloo" => 200
    | "auburn" | "dakota city" => 100
    | "dakota county" => if inImposingMuni then 0 else 50
    | _ => 0

/-- NE 2026 municipal occupation tax & sales tax gross-receipts inclusion (Neb. Rev. Stat. § 77-2701.35(3)(c)).
    Returns `(occTax, salesBase, salesTax)`. -/
def neOccupationTaxes26 (grossReceipts occRateBp localSalesRateBp : Int) (subjectToSalesTax itemizedOnBill : Bool) :
    Int × Int × Int :=
  let base := pos grossReceipts
  let occTax := divR .halfUp (base * pos occRateBp) 10000
  let salesBase := if itemizedOnBill then base + occTax else base
  let salesTax :=
    if subjectToSalesTax then divR .halfUp (salesBase * (550 + pos localSalesRateBp)) 10000 else 0
  (occTax, salesBase, salesTax)

/-- NE 2026 remote seller & multivendor marketplace platform sales tax (Neb. Rev. Stat. §§ 77-2701.13(2)-(3), 77-2703).
    Returns `(hasNexus, collectBase, stateTax, localTax)`. -/
def neRemoteSellerTax26 (taxableSales priorSales currSales priorTxns currTxns mmpCollected localRateBp : Int) :
    Bool × Int × Int × Int :=
  let hasNexus := priorSales > 100000 || currSales > 100000 || priorTxns >= 200 || currTxns >= 200
  let collectBase := if hasNexus then pos (pos taxableSales - pos mmpCollected) else 0
  let stateTax := divR .halfUp (collectBase * 550) 10000
  let localTax := divR .halfUp (collectBase * pos localRateBp) 10000
  (hasNexus, collectBase, stateTax, localTax)

def neCorpSalesCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let obj := if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else hr g
  let corpCharges :=
    if TaxKernel.K.«usState».str obj != "NE" || !TaxKernel.K.«corporateIncome».hasEntry obj
        || TaxKernel.K.«neCorpIncomeTax».hasEntry obj || TaxKernel.K.«neCorporateIncome».hasEntry obj then []
    else
      let corpInc := pos (TaxKernel.K.«corporateIncome».int obj)
      let neSales := pos (TaxKernel.K.«neSales».int obj)
      let totalSales := pos (TaxKernel.K.«totalSales».int obj)
      let isSCorp := TaxKernel.K.«isSCorp».bool obj
      let electTax := TaxKernel.K.«ptetElection».bool obj || TaxKernel.K.«electTaxable».bool obj
      let nonrefCr :=
        pos (TaxKernel.K.«form3800nNonrefundable».int obj) + pos (TaxKernel.K.«nonrefundableCredits».int obj) +
        pos (TaxKernel.K.«historicCredit».int obj) + pos (TaxKernel.K.«newMarketsCredit».int obj) +
        pos (TaxKernel.K.«affordableHousingCredit».int obj) + pos (TaxKernel.K.«otherNonrefundableCredits».int obj)
      let refCr := pos (TaxKernel.K.«form3800nRefundable».int obj) + pos (TaxKernel.K.«refundableCredits».int obj)
      let (apportionBase, grossTax, appliedCr) :=
        neCorpTax26 corpInc neSales totalSales nonrefCr refCr isSCorp electTax
      [charge .cit "Nebraska corporate income tax" apportionBase id (fun _ => grossTax)
        (credit := appliedCr) (refundable := (refCr > 0)) (level := .state)
        (statute := s!"Neb. Rev. Stat. §§ 77-2734.02, 77-2734.14; 2026 Form 1120N-ES (4.55% flat rate, LB 754); Form 3800N credits; 2026")]
  let localOptCharges :=
    match neInput g "neLocalOptionSales" with
    | none => []
    | some o =>
      let sales := pos (TaxKernel.K.«taxableSales».int o)
      let jur := TaxKernel.K.«jurisdiction».str o
      let overrideBp := pos (TaxKernel.K.«localRateBp».int o)
      let inMuni := TaxKernel.K.«inImposingMunicipality».bool o
      let rateBp := neLocalSalesRateBp26 jur overrideBp inMuni
      let locTax := divR .halfUp (sales * rateBp) 10000
      let locCh :=
        [charge .salesTax "Nebraska local option sales and use tax" sales id (fun _ => locTax)
          (level := .local)
          (statute := s!"Neb. Rev. Stat. §§ 77-27,142 to 77-27,143, 13-319, 13-324; NE DOR Local Sales & Use Tax Rates eff. 2026-07-01 ({rateBp} bp); 2026")]
      let stCh :=
        if TaxKernel.K.«includeStateTax».bool o then
          let stTax := divR .halfUp (sales * 550) 10000
          [charge .salesTax "Nebraska state sales and use tax" sales id (fun _ => stTax)
            (level := .state)
            (statute := "Neb. Rev. Stat. § 77-2703 (5.5% state sales and use tax); 2026")]
        else []
      stCh ++ locCh
  let occCharges :=
    match neInput g "neLocalOccupationTax" with
    | none => []
    | some o =>
      let gr := pos (TaxKernel.K.«grossReceipts».int o)
      let occRateBp := pos (TaxKernel.K.«occupationTaxRateBp».int o)
      let subj := TaxKernel.K.«subjectToSalesTax».bool o
      let item := if TaxKernel.K.«itemizedOnBill».hasEntry o then TaxKernel.K.«itemizedOnBill».bool o else true
      let locSalesBp := pos (TaxKernel.K.«localSalesRateBp».int o)
      let (occTax, salesBase, salesTax) := neOccupationTaxes26 gr occRateBp locSalesBp subj item
      let c1 :=
        [charge .other "Nebraska municipal occupation tax" gr id (fun _ => occTax)
          (level := .local)
          (statute := s!"Neb. Rev. Stat. §§ 14-109, 15-202, 16-205, 17-525, 18-1208; NE DOR Occupation Taxes Guidance ({occRateBp} bp city-set rate); 2026")]
      let c2 :=
        if subj then
          [charge .salesTax "Nebraska occupation-tax gross receipts sales tax" salesBase id (fun _ => salesTax)
            (level := .state)
            (statute := s!"Neb. Rev. Stat. §§ 77-2701.35(3)(c), 77-2703; 316 NAC 1-007.01 (occupation tax itemized on bill included in gross receipts subject to 5.5% state + {locSalesBp} bp local sales tax); 2026")]
        else []
      c1 ++ c2
  let remoteCharges :=
    match neInput g "neRemoteSellerSales" with
    | none => []
    | some o =>
      let sales := pos (TaxKernel.K.«taxableSales».int o)
      let priorSales := pos (TaxKernel.K.«priorYearSales».int o)
      let currSales := if TaxKernel.K.«currentYearSales».hasEntry o then pos (TaxKernel.K.«currentYearSales».int o) else sales
      let priorTxns := pos (TaxKernel.K.«priorYearTransactions».int o)
      let currTxns := pos (TaxKernel.K.«currentYearTransactions».int o)
      let mmp := pos (TaxKernel.K.«marketplaceCollectedSales».int o)
      let locBp := pos (TaxKernel.K.«localRateBp».int o)
      let (hasNexus, collectBase, stTax, locTax) :=
        neRemoteSellerTax26 sales priorSales currSales priorTxns currTxns mmp locBp
      let cSt :=
        [charge .salesTax "Nebraska remote seller state sales tax" collectBase id (fun _ => stTax)
          (level := .state)
          (statute := s!"Neb. Rev. Stat. §§ 77-2701.13(2)-(3), 77-2703; LB 284 (2019) (economic nexus >$100,000 or >=200 transactions; nexus={hasNexus}; 5.5% state rate); 2026")]
      let cLoc :=
        if locBp > 0 then
          [charge .salesTax "Nebraska remote seller local sales tax" collectBase id (fun _ => locTax)
            (level := .local)
            (statute := s!"Neb. Rev. Stat. §§ 77-2701.13(2)-(3), 77-27,142; LB 284 (2019) (nexus={hasNexus}; {locBp} bp local rate); 2026")]
        else []
      cSt ++ cLoc
  corpCharges ++ localOptCharges ++ occCharges ++ remoteCharges

def neCorpSalesFamily : Family :=
  { name := "1314 Nebraska 2026 corporate income, local option sales, municipal occupation & remote seller taxes (Neb. Rev. Stat. §§ 77-2734.02, 77-27,142, 18-1208, 77-2701.13)",
    covers := [.cit, .salesTax, .other],
    run := fun _ g _ => neCorpSalesCharges g }

def families : List Family := [family, orPteFamily, wyPropertyRefundFamily, nePropertyFamily, neCorpSalesFamily]


-- hand figure (2051e266): min(3100, 4936 × 70000 / 90320 = 3825) = 3100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vaCredit 3100 70000 4936 90320 == 3100
#guard vaCredit 5000 70000 4936 90320 == 3825
-- DE hand figure: wages 100000, taxable 96750, regular 5369 (numerator 53690000/10000 half-up), due 5259;
-- min(2149, 5259 × 70000 / 96750 = 3804) = 2149
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard propCredit 2149 70000 5259 96750 == 2149
#guard propCredit 9000 70000 5259 96750 == 3804
-- ND 2026 bracket & subtraction hand checks (2026 Form ND-1ES p. 2)
#guard ndBracketTax26 false false false 83900 == 669
#guard ndBracketTax26 false false false 103900 == 1059
#guard ndBracketTax26 false false false 78900 == 572
#guard ndBracketTax26 false false false 183900 == 2619
#guard ndBracketTax26 false false false 283900 == 4754
#guard ndBracketTax26 false false false 50590 == 20
-- OR unit checks (hand figures)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard divR .halfUp (4000 * 9863) 100000 == 395
#guard orKidsCreditAmt 1 25000 == 1050
#guard orKidsCreditAmt 1 30000 == 326
#guard orKidsCreditAmt 1 31550 == 0
#guard orRetCreditAmt false 65 20000 20000 0 == 225
#guard orRetCreditAmt false 61 20000 20000 0 == 0
#guard orFthbsaCap false 60000 == 6125
#guard orFthbsaCap true 150000 == 9795
#guard orTax26 false 57100 - orTax26 false 52100 == 437
#guard orQbirtrTax 100000 == 7000
#guard orQbirtrTax 600000 == 42500
#guard orPteTaxAmt 300000 == 27450

-- WY 2026 refund cycle hand checks (W.S. 39-13-109(c)(v)-(vi); 2025 HB0039 § 1)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wyComputeRefunds 3000 70000 0 1 5 12 true none 0 0 0 false 0 0 == (2250, 0)
#guard wyComputeRefunds 3000 115000 0 1 5 12 true (wyCountyData25 "Laramie") 0 0 0 false 0 0 == (518, 0)
#guard wyComputeRefunds 3000 125000 0 1 5 12 true (wyCountyData25 "Laramie") 0 0 0 false 0 0 == (0, 0)
#guard wyComputeRefunds 3000 70000 200000 1 5 12 true none 0 0 0 false 0 0 == (0, 0)
#guard wyComputeRefunds 3000 25000 200000 1 5 12 true none 0 0 0 false 0 0 == (2250, 0)
#guard wyComputeRefunds 3000 70000 200000 2 5 12 true none 0 0 0 false 0 0 == (2250, 0)
#guard wyComputeRefunds 6000 110000 0 1 5 12 true (wyCountyData25 "Teton") 0 0 0 true 0 0 == (4370, 1630)
#guard wyComputeRefunds 6000 190000 0 1 5 12 true (wyCountyData25 "Teton") 0 0 0 true 0 0 == (2840, 2840)
-- NE property hand checks (Neb. Rev. Stat. §§ 77-120, 77-4209, 77-6203, 77-7301)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard neNameplateTax 10000 false == 35180
#guard neNameplateTax 50 false == 0
#guard neNameplateTax 2000 true == 0
#guard nePersonalPropTax 50000 0 1 false false 0 == (50000, 799)
#guard nePersonalPropTax 50000 7 1 false false 0 == (44645, 713)
#guard nePersonalPropTax 50000 5 3 false false 0 == (20825, 333)
#guard nePersonalPropTax 150000 0 1 true true 0 == (50000, 524)
#guard neRealPropCredits26 4000 0 0 0 false 0 == (276, 580)
#guard neRealPropCredits26 0 300000 0 0 false 0 == (357, 0)
#guard neRealPropCredits26 0 0 500000 0 true 0 == (713, 0)

-- NE 2026 corporate, local option sales, municipal occupation & remote seller hand checks
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard neCorpTax26 200000 0 0 0 0 false false == (200000, 9100, 0)
#guard neCorpTax26 500000 250000 1000000 3000 0 false false == (125000, 5688, 3000)
#guard neCorpTax26 100000 0 0 10000 0 false false == (100000, 4550, 4550)
#guard neCorpTax26 100000 0 0 5000 1000 false false == (100000, 4550, 5550)
#guard neCorpTax26 200000 0 0 0 0 true false == (0, 0, 0)
#guard neCorpTax26 200000 0 0 0 0 true true == (200000, 9100, 0)
#guard neLocalSalesRateBp26 "Omaha" 0 false == 150
#guard neLocalSalesRateBp26 "Lincoln" 0 false == 175
#guard neLocalSalesRateBp26 "Beatrice" 0 false == 200
#guard neLocalSalesRateBp26 "Dakota County" 0 false == 50
#guard neLocalSalesRateBp26 "Dakota County" 0 true == 0
#guard neOccupationTaxes26 100000 250 0 false true == (2500, 102500, 0)
#guard neOccupationTaxes26 10000 550 150 true true == (550, 10550, 739)
#guard neRemoteSellerTax26 150000 0 150000 0 0 50000 0 == (true, 100000, 5500, 0)
#guard neRemoteSellerTax26 100000 0 100000 0 199 0 0 == (false, 0, 0, 0)
#guard neRemoteSellerTax26 40000 0 40000 0 200 0 150 == (true, 40000, 2200, 600)

end UsGlobal.StateCredits
