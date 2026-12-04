import UsGlobal.Pit
import UsGlobal.StatePitUsbA2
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
  if !yearOk g || strField h "usState" != "VA" then [] else
  if boolField h "otherStateGrantsReverseCredit" then [] else
  match prev.find? (fun c => c.tax == "Virginia income tax") with
  | none => []
  | some c =>
    -- § 58.1-332 C 2: pass-through entity tax paid under a law of another state substantially similar to
    -- § 58.1-390.3 is deemed paid by the owners in proportion to ownership (input: the owner's share).
    let ptet := if boolField h "otherStatePtetNotSimilar" then 0 else pos (intField h "otherStatePtetPaid")
    let paid := pos (intField h "otherStateTaxPaid") + ptet
    let inc := pos (intField h "otherStateIncome") + (if has h "otherStateIncome" then 0 else pos (intField h "otherStateSourceIncome"))
    let cr := vaCredit paid inc (pos c.due) c.relieved
    -- § 58.1-390.3 E: owner's pro rata share of the Virginia entity tax, credited and refundable (§ 58.1-499)
    let own := pos (intField h "vaPtetCreditShare")
    (if cr == 0 then [] else
    [flatCharge .pit "Virginia credit for income tax paid to another state" (0 - cr) (level := .state) (base := inc)
      (statute := s!"Va. Code § 58.1-332 A, C 2 (min of tax paid {paid}, of which pass-through entity tax {ptet}, and Virginia tax {c.due} × {inc} / Virginia taxable income {c.relieved}); {g.year}")]) ++
    (if own == 0 then [] else
    [flatCharge .pit "Virginia pass-through entity tax owner credit" (0 - own) (level := .state) (base := own)
      (statute := s!"Va. Code § 58.1-390.3 E (owner's pro rata share {own} of the 5.75 % entity tax; excess over the § 58.1-320 tax refundable under § 58.1-499); {g.year}")])

/-- Shared inputs: tax paid to the other state (plus an entity-level share where the statute deems it paid) and the
income on which it was computed (`otherStateIncome`, else `otherStateSourceIncome`). -/
def otherInc (h : Json) : Int :=
  pos (intField h "otherStateIncome") + (if has h "otherStateIncome" then 0 else pos (intField h "otherStateSourceIncome"))

/-- Proportional limit used by DE § 1111(b), IA § 422.8(1)(a), IL 5/601(b)(3): min(paid, tax × inc / total), at most the
tax; `inc` is capped at `total`. -/
def propCredit (paid inc tax total : Int) : Int :=
  if paid ≤ 0 || inc ≤ 0 || tax ≤ 0 || total ≤ 0 then 0 else
  min tax (min paid (divR .down (tax * min inc total) total))

/-! ## Delaware, 30 Del. C. § 1111 (copy, sha256 7a336a49f12f9deb...)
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
  if !yearOk g || strField h "usState" != "DE" then [] else
  match prev.find? (fun c => c.tax == "Delaware resident single regular income tax" || c.tax == "Delaware income tax") with
  | none => []
  | some c =>
    let paid := pos (intField h "otherStateTaxPaid")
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
  if !yearOk g || strField h "usState" != "IA" then [] else
  match prev.find? (fun c => c.tax == "Iowa resident single regular income tax" || c.tax == "Iowa income tax") with
  | none => []
  | some c =>
    let ptet := if boolField h "otherStatePtetStatement" then pos (intField h "otherStatePtetPaid") else 0
    let paid := pos (intField h "otherStateTaxPaid") + ptet
    let inc := otherInc h
    let cr := propCredit paid inc (pos c.due) c.base
    if cr == 0 then [] else
    [flatCharge .pit "Iowa credit for income tax paid to another state" (0 - cr) (level := .state) (base := inc)
      (statute := s!"Iowa Code § 422.8(1)(a),(b)(1) (min of tax paid {paid}, of which entity-level share {ptet}, and net Iowa tax {c.due} × outside income {inc} / total income {c.base}); {g.year}")]

/-! ## Illinois, 35 ILCS 5/601(b)(3) (archived copy of ilga.gov fulltext 003500050K601, Source P.A. 101-585)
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
  if !yearOk g || strField h "usState" != "IL" then [] else
  if (h.getObjValD "resident") == Json.bool false || boolField h "otherStateTaxDeducted" then [] else
  match prev.find? (fun c => c.tax == "Illinois income tax") with
  | none => []
  | some c =>
    -- 35 ILCS 5/201(p)(7) (ilga.gov via copy of 2025-04-21, tax years beginning prior to Jan 1, 2026 -> year 2025):
    -- "tax paid by a partnership or Subchapter S corporation to another state which, as determined by the Department,
    -- is substantially similar to the tax imposed under this subsection, shall be considered tax paid by the partner
    -- or shareholder" for purposes of the Section 601(b)(3) credit.
    let pteSim := (h.getObjValD "otherStatePtetSubstantiallySimilar") != Json.bool false
    let ptePaid := if g.year == 2025 && pteSim then
      pos (intField h "otherStatePteTax") + pos (intField h "otherStatePtetPaid") else 0
    let paid := pos (intField h "otherStateTaxPaid") + ptePaid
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
  if !yearOk g || strField h "usState" != "MD" then [] else
  if (h.getObjValD "resident") == Json.bool false || boolField h "nonresident" || boolField h "partYear"
    || boolField h "otherStateGrantsReverseCredit" then [] else
  match prev.find? (fun c => c.tax == "Maryland income tax") with
  | none => []
  | some c =>
    let married := g.household.married
    let mfs := married && boolField h "marriedFilingSeparately"
    let jointLike := (married && !mfs) || (!married && !g.household.children.isEmpty)
    let sched := if jointLike then UsGlobal.StatePitA2.rateJoint else UsGlobal.StatePitA2.rateSingle
    let st : Int → Int := fun b => sched.tax {} (pos b)
    let paid := pos (intField h "otherStateTaxPaid") + pos (intField h "otherStatePteTax") + pos (intField h "otherStatePtetPaid")
    let ti := pos c.relieved
    let x := min ti (otherInc h)
    let cr := if paid == 0 || x == 0 then 0 else min (pos c.due) (min paid (st ti - st (ti - x)))
    if cr == 0 then [] else
    [flatCharge .pit "Maryland credit for income tax paid to another state (State part)" (0 - cr) (level := .state) (base := x)
      (statute := s!"Md. Tax-General § 10-703(b),(d)(1),(e)(1) (min of tax paid {paid} and State-rate tax on taxable income {ti} less State-rate tax without other-state income {x}); {g.year}")]

def family : Family :=
  { name := "1310 US rules between states (VA § 58.1-332, DE § 1111, IA § 422.8(1), IL 5/601(b)(3), MD § 10-703 credits)",
    covers := [.pit],
    run := fun _ g prev => vaCharges g prev ++ deCharges g prev ++ iaCharges g prev ++ ilCharges g prev ++ mdCharges g prev }

def families : List Family := [family]

-- hand figure (2051e266): min(3100, 4936 × 70000 / 90320 = 3825) = 3100
#guard vaCredit 3100 70000 4936 90320 == 3100
#guard vaCredit 5000 70000 4936 90320 == 3825
-- DE hand figure: wages 100000, taxable 96750, regular 5369 (numerator 53690000/10000 half-up), due 5259;
-- min(2149, 5259 × 70000 / 96750 = 3804) = 2149
#guard propCredit 2149 70000 5259 96750 == 2149
#guard propCredit 9000 70000 5259 96750 == 3804
end UsGlobal.StateCredits
