import UsGlobal.Pit
import UsGlobal.StatePitUsbA2
/-!
# Maryland county income tax (usbaws1, 30 Nov 2026)

Official text read (mgaleg.maryland.gov, Statutes Text, Tax-General, fetched 2026-11-30; sha256 first 8 hex):
- § 10-103 (a): "a county shall impose" the county income tax on the Maryland taxable income of (1) a resident
  domiciled in or keeping a place of abode in the county on the last day of the year, (2) an estate of a decedent
  domiciled in the county, (3) a resident fiduciary of a trust administered in the county, (4) a nonresident with
  wages for employment in the county (subject to § 10-806(c)). (b): no other county income, earnings or payroll tax.
- § 10-106 (4ab8ad4a): rate "at least 2.25% but not more than 3.30% of an individual's Maryland taxable income";
  (c) brackets allowed, the lowest rate at least 2.25 %.
- § 10-106.1 (e2bb9e03): a nonresident subject to the State tax pays "the lowest county income tax rate set by any
  Maryland county" (rate given as input `mdLowestCountyRateBp`; the current figure was not read).
- § 10-703 (851297c2): (d)(1) credit "the lesser of" the tax paid to another state and "an amount that does not
  reduce the income tax to an amount less than would be payable if the income subjected to tax in the other state
  were disregarded"; (e)(1) the State part uses "the State income tax rate as the only applicable rate"; (e)(2) the
  county part is the (d) amount "less the amount calculated under paragraph (1)"; (d)(2) a pass-through member's
  credit "may not exceed that member's pro rata share of the tax".
- § 10-704 (5a5248af): (d)(1) county EIC "the lesser of" the federal § 32 credit "multiplied by 10 times the
  applicable county income tax rate" and "the county income tax"; (d)(2)(iii) where the county provides it by law, a
  refund of the amount by which the § 32 credit "by 5 times the applicable county income tax rate exceeds the county
  income tax"; (e) part-year residents: federal EIC times Maryland AGI / federal AGI.
- § 10-709 (f0b091d0): (d) poverty credit against county tax, the lesser of the county tax after the EIC and the
  county rate times earned income; (b) eligibility (federal AGI and earned income at most the poverty income
  guideline) is an input flag; (e) part-year and nonresident proration by Maryland AGI / federal AGI.
- Baltimore City Code art. 28 § 18-2 (codes.baltimorecity.gov):
  "For each calendar year, the tax rate is 3.2% of an individual's Maryland taxable income" (2025 and 2026).
  Other county rates were not reachable (marylandtaxes.gov rate tables 404 / script only): input `mdCountyRateBp`.

Maryland taxable income: input `mdTaxableIncome`; otherwise, for a resident in 2025 or 2026, the taxable income of
UsGlobal/StatePitUsbA2.lean (all filing statuses; usbaws3, 30 Nov 2026); otherwise, for 2025 only and a single filer without dependants,
federal AGI - 3,350 (§ 10-217(b)(1)) - the § 10-211 exemption (3,200, phased 1,600 / 800 / 0 above 100,000 /
125,000 / 150,000), as UsGlobal/States.lean mdCharges. The 2026 standard deduction is indexed (§ 10-217(c)) and not read.

| Key (household) | Meaning |
|---|---|
| `usState` = "MD", `county` | county (or Baltimore City) of residence / employment |
| `mdCountyRateBp` | county rate in basis points (Baltimore City 320 by default) |
| `resident` (default true); `mdLowestCountyRateBp` | nonresident with county wages: § 10-106.1 rate |
| `mdTaxableIncome` | Maryland taxable income (else computed as above) |
| `federalEic`, `mdCountyRefundableEic` | § 32 credit; county has enacted the § 10-704(d)(2) refund |
| `partYear`, `mdAgi` | part-year: Maryland AGI for the § 10-704(e), § 10-709(e) fraction |
| `mdPovertyEligible` | § 10-709(b) eligibility |
| `otherStateTaxPaid`, `otherStateIncome` | § 10-703 tax paid to another state and the income it taxed (or `otherStatePteTax`, the member's pro rata share) |
-/
namespace UsGlobal.MdCountyTaxes
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def agiOf (g : CanonGlobal) : Int :=
  g.household.gross + pos (intField (hr g) "retirementIncome") + isum (g.incomes.map (·.amount))

/-- § 10-105(a)(1) single schedule as in UsGlobal/States.lean (2025 Ch. 604). -/
def mdStateRate : Schedule := Schedule.ofList
  [(0, 200), (1000, 300), (2000, 400), (3000, 475), (100000, 500),
   (125000, 525), (150000, 550), (250000, 575), (500000, 625), (1000000, 650)]

def mdExemption (agi : Int) : Int :=
  if agi > 150000 then 0 else if agi > 125000 then 800 else if agi > 100000 then 1600 else 3200

def isBaltCity (c : String) : Bool := (["Baltimore City", "Baltimore city", "City of Baltimore"] : List String).contains c

def single (g : CanonGlobal) : Bool := !g.household.married && g.household.children.isEmpty

/-- Comptroller of Maryland, Tax Alert "Changes to Standard and Itemized Deductions and to State and Local
Income Tax Rates from the 2025 Legislative Session" (revised December 22, 2025; marylandcomptroller.gov
/content/dam/mdcomp/tax/legal-publications/alerts/tax-alert-changes-to-standard-and-itemized-deductions-and-
to-state-and-local-income-tax-rates-from-the-2025-legislative-session.pdf, sha256 55c38bf15260bd5c...):
II.A "counties with changed local income tax rates for tax years beginning after December 31, 2024":
Calvert 3.20%, Cecil 2.74%, Dorchester 3.30%, St. Mary's 3.20% (Anne Arundel is bracketed: input);
II.B for tax years beginning after December 31, 2025: "Allegany 3.03% (TY 2025) 3.20% (TY 2026)",
"Kent 3.20% (TY 2025) 3.30% (TY 2026)". Counties not listed: input `mdCountyRateBp`. -/
def alertRateBp (year : Int) (c : String) : Option Int :=
  if c == "Calvert" || c == "Calvert County" then some 320
  else if c == "Cecil" || c == "Cecil County" then some 274
  else if c == "Dorchester" || c == "Dorchester County" then some 330
  else if c == "St. Mary's" || c == "St. Mary's County" || c == "Saint Mary's" then some 320
  else if c == "Allegany" || c == "Allegany County" then some (if year == 2026 then 320 else 303)
  else if c == "Kent" || c == "Kent County" then some (if year == 2026 then 330 else 320)
  else none

/-- § 10-106.1 lowest county rate. Same Tax Alert III.C: PTE rate for individual members "is the sum of
the highest marginal State income tax rate and the lowest county income tax rate" = "8.75 percent", the top
State rate being "6.50%" (> $1,000,000): lowest county rate 8.75 - 6.50 = 2.25% (2025, 2026). -/
def lowestCountyBp : Int := 225

def rateBp (g : CanonGlobal) (resident : Bool) : Option Int :=
  let h := hr g
  if !resident then some (intField h "mdLowestCountyRateBp" lowestCountyBp)
  -- § 10-106 (a): "at least 2.25% but not more than 3.30%"
  else if has h "mdCountyRateBp" then some (max 225 (min 330 (intField h "mdCountyRateBp")))
  else if isBaltCity (strField h "county") then some 320
  else alertRateBp g.year (strField h "county")

def taxableIncome (g : CanonGlobal) (agi : Int) : Option Int :=
  let h := hr g
  if has h "mdTaxableIncome" then some (pos (intField h "mdTaxableIncome"))
  else match UsGlobal.StatePitA2.compute g with
    -- resident, 2025 or 2026, any filing status: the State model's Maryland taxable income (§ 10-103 base)
    | some r => some r.taxable
    | none => if g.year == 2025 && single g then some (pos (agi - 3350 - mdExemption agi)) else none

def mulR (x r : Int) : Int := divR .down (x * r) 10000

def countyCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if (g.year != 2025 && g.year != 2026) || strField h "usState" != "MD" || strField h "county" == "" then [] else
  let resident := boolField h "resident" true
  match rateBp g resident, taxableIncome g (agiOf g) with
  | some r, some ti =>
    let agi := agiOf g
    let tax := mulR ti r
    let frac : Int → Int := fun x =>
      if boolField h "partYear" && agi > 0 then divR .down (x * pos (intField h "mdAgi" agi)) agi else x
    let eic := frac (pos (intField h "federalEic"))
    -- § 10-704(d)(1); (d)(2) refund where enacted
    let eicCr := if resident then min tax (divR .down (eic * 10 * r) 10000) else 0
    let eicRef := if resident && boolField h "mdCountyRefundableEic" then pos (divR .down (eic * 5 * r) 10000 - tax) else 0
    -- § 10-709(d)
    let earned := g.household.gross
    let fracNr : Int → Int := fun x =>
      if (boolField h "partYear" || !resident) && agi > 0 then divR .down (x * pos (intField h "mdAgi" agi)) agi else x
    let pov := if boolField h "mdPovertyEligible" then min (tax - eicCr) (fracNr (mulR earned r)) else 0
    -- § 10-703(d),(e): county part = credit at state + county rates less credit at the state rate only
    -- § 10-703(d)(2): a member's pro rata share of pass-through entity tax paid to another state
    -- (`otherStatePteTax`, alias `otherStatePtetPaid`)
    let paid := pos (intField h "otherStateTaxPaid") + pos (intField h "otherStatePteTax") + pos (intField h "otherStatePtetPaid")
    let x := min ti (if has h "otherStateIncome" then pos (intField h "otherStateIncome") else pos (intField h "otherStateSourceIncome"))
    let oth :=
      if !resident || paid == 0 || x == 0 || !(single g || has h "mdTaxableIncome") then 0 else
      let st : Int → Int := fun b => mdStateRate.tax {} b
      let statePart := min paid (st ti - st (ti - x))
      let total := min paid (st ti + mulR ti r - st (ti - x) - mulR (ti - x) r)
      min (tax - eicCr - pov) (pos (total - statePart))
    [charge .pit "Maryland county income tax" ti id (fun _ => tax)
      (credit := eicCr + pov + oth + eicRef) (refundable := true) (level := .local)
      (statute := s!"Md. Tax-General §§ 10-103, 10-106 (rate {r} bp of Maryland taxable income{if isBaltCity (strField h "county") then "; Baltimore City Code art. 28 § 18-2, 3.2 %" else ""}){if resident then "" else ", § 10-106.1 nonresident"}; credits § 10-704(d),(e) county EIC, § 10-709 poverty credit, § 10-703(d),(e)(2) other-state credit, county part; {g.year}")]
  | _, _ => []

def family : Family :=
  { name := "1310 Maryland county income tax",
    covers := [.pit],
    run := fun _ g _ => countyCharges g }

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- Maryland pass-through entity tax (mandatory nonresident & elective all-member), Md. Code, Tax-Gen. § 10-102.1.
Sources:
  - Md. Code, Tax-Gen. § 10-102.1 (mgaleg.maryland.gov, fetched 2026-12-04):
    (b)(2): "Each pass-through entity: (i) shall pay the tax imposed under paragraph (1) of this subsection with respect
    to the distributive shares or pro rata shares of the nonresident and nonresident entity members-through
    entity; or (ii) may elect to pay the tax imposed under paragraph (1) of this subsection with respect to the
    distributive shares or pro rata shares of all members-through entity."
    (d)(1)/(3)/(5): individual members taxed at "a rate equal to the sum of the rate of the tax imposed under § 10-106.1
    of this subtitle and the top marginal State tax rate for individuals under § 10-105(a) of this subtitle"; entity
    members taxed at "the rate of the tax for a corporation under § 10-105(b) of this subtitle".
    (d)(7): tax "may not exceed ... the sum of all of the [applicable] members' shares-through entity's
    distributable cash flow."
    (f)(1)-(2), (j): mandatory nonresident tax exempts MD-formed/qualified PTE members, REITs (§ 856), § 501 exempt
    entities, and complying PTPs.
  - Md. Code, Tax-Gen. § 10-105(a)-(b) (Ch. 604 of 2025 / HB 352, held md_gtg_10-105.body): top individual rate 6.50%
    for tax years beginning after Dec 31, 2024; corporate rate 8.25%.
  - Md. Code, Tax-Gen. § 10-106.1(b) & § 10-106(a)(1) (mgaleg.maryland.gov, fetched 2026-12-04): lowest county rate >= 2.25%.
  - Comptroller of Maryland Tax Alert (revised Dec. 22, 2025, marylandcomptroller.gov):
    "For periods beginning after December 31, 2024, PTE tax rates are as follows: 8.75 percent on individual and fiduciary
    members' shares, and 8.25 percent on entity members' shares. See Tax-General Article, § 10-102.1."
Conditions: tax year >= 2025 (modelled); eligible PTE under § 10-102.1(a)(7) (input flag, C corp excluded);
election under (b)(2)(ii) vs mandatory nonresident under (b)(2)(i) (input flag); individual vs entity member shares
(input); DCF cap under (d)(7) (optional input); statutory exemptions under (f)/(j) (input flags). -/
def mdPtetCharges (g : CanonGlobal) : List Charge :=
  if g.year < 2025 then [] else
  let ptetKeys := ["ptetElection", "mdPtetElected", "ptetTaxableIncome",
    "nonresidentIndividualShare", "nonresidentEntityShare", "nonresidentTaxableIncome"]
  let c := g.raw.getObjValD "company"
  let mOpt : Option Json :=
    match c.getObjVal? "mdPtet" with
    | .ok m => some m
    | _ =>
      match g.raw.getObjVal? "mdPtet" with
      | .ok m => some m
      | _ =>
        if strField c "usState" == "MD" && ptetKeys.any (hasKey c ·) then some c
        else if strField g.raw "usState" == "MD" && ptetKeys.any (hasKey g.raw ·) then some g.raw
        else none
  match mOpt with
  | none => []
  | some m =>
    let et := (if strField m "entityType" != "" then strField m "entityType" else strField m "entity").toLower
    let badEntity := et == "c_corp" || et == "corporation" || et == "c_corporation"
    if badEntity then [] else
    let elected := boolField m "elected" || boolField m "ptetElection" || boolField m "mdPtetElected"
    if !elected && (boolField m "isPtp" || boolField m "isReit" || boolField m "isTaxExempt" || boolField m "isMdPteMember") then [] else
    let indivBase :=
      if elected then
        pos (intField m "individualShare") + pos (intField m "residentIndividualShare")
        + pos (intField m "nonresidentIndividualShare") + pos (intField m "ptetTaxableIncome")
        + pos (intField m "passThroughIncome") + pos (intField m "taxableIncome")
      else
        pos (intField m "nonresidentIndividualShare") + pos (intField m "nonresidentTaxableIncome")
    let entityBase :=
      if elected then
        pos (intField m "entityShare") + pos (intField m "residentEntityShare")
        + pos (intField m "nonresidentEntityShare") + pos (intField m "entityMemberIncome")
        + pos (intField m "corporateMemberShare")
      else
        pos (intField m "nonresidentEntityShare")
    let totalBase := indivBase + entityBase
    if totalBase == 0 then [] else
    let lowestCountyBp := if hasKey m "mdLowestCountyRateBp" then pos (intField m "mdLowestCountyRateBp") else 225
    let indivRateBp := 650 + lowestCountyBp
    let entityRateBp := 825
    let gross := divR .halfUp (indivBase * indivRateBp + entityBase * entityRateBp) 10000
    let due :=
      if hasKey m "distributableCashFlow" then min gross (pos (intField m "distributableCashFlow"))
      else if hasKey m "dcf" then min gross (pos (intField m "dcf"))
      else if !elected && hasKey m "nonresidentDcf" then min gross (pos (intField m "nonresidentDcf"))
      else gross
    let modeNote := if elected then "elective all-member § 10-102.1(b)(2)(ii)" else "mandatory nonresident § 10-102.1(b)(2)(i)"
    [flatCharge .cit "Maryland pass-through entity tax" due (level := .state) (base := totalBase)
      (statute := s!"Md. Code, Tax-Gen. § 10-102.1(d) ({modeNote}; {indivRateBp} bp on individual share {indivBase}, {entityRateBp} bp on entity share {entityBase}); tax year {g.year}")]

def ptetFamily : Family :=
  { name := "1311 Maryland pass-through entity tax (Tax-Gen. § 10-102.1)",
    covers := [],
    run := fun _ g _ => mdPtetCharges g }


/-- Md. Code, Tax-Prop. §§ 8-103(a)(3), 8-104(b)-(c) (fetched mgaleg.maryland.gov 2026-12-04):
- § 8-103(a)(3): "Phased in value" means for the 1st, 2nd, or 3rd year of a 3-year cycle:
  (i) the prior value increased by 1/3, 2/3, or the full amount of the increase;
  (ii) if the value has not increased, the most recent valuation.
- § 8-104(c)(1)(iii): mid-cycle revaluation when "substantially completed improvements are made
  which add at least $100,000 in value to the property". -/
def mdPhasedValue (fullVal : Int) (hasPrior : Bool) (priorVal phaseYear improvements : Int) : Int :=
  let phased0 :=
    if !hasPrior then fullVal
    else if fullVal ≤ priorVal then fullVal
    else if phaseYear == 1 then priorVal + divR .halfUp (fullVal - priorVal) 3
    else if phaseYear == 2 then priorVal + divR .halfUp ((fullVal - priorVal) * 2) 3
    else fullVal
  phased0 + (if improvements ≥ 100000 then improvements else 0)

/-- Md. Code, Tax-Prop. §§ 8-103, 8-104, 9-105, 6-301, 6-302 (fetched mgaleg.maryland.gov 2026-12-04):
Triennial phased reassessment and mandatory Homestead Property Tax Credit (§ 9-105(a)(5), (e)(1)-(5), (k):
principal dwelling occupied > 6 months; State homestead cap 110%; county cap 100%-110%, default 110%).
County and State rates (cents per $100 = basis points) are supplied via countyRateBp / stateRateBp
(county rate schedules/404; no unverified rate is defaulted).
Guarded to tax year 2026. -/
def mdCountyPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if strField h "usState" != "MD" || !has h "county" then [] else
  if !(has h "assessedValue" || has h "marketValue") then [] else
  if !(has h "countyRateBp" || has h "stateRateBp") then [] else
  let fullVal := if has h "assessedValue" then pos (intField h "assessedValue") else pos (intField h "marketValue")
  let hasPrior := has h "priorValue"
  let priorVal := pos (intField h "priorValue")
  let phaseYear := intField h "phaseYear" 3
  let improvements := pos (intField h "improvements")
  let phased := mdPhasedValue fullVal hasPrior priorVal phaseYear improvements
  let homesteadQual := boolField h "homestead" && (if has h "monthsOccupied" then intField h "monthsOccupied" > 6 else true)
  let priorTaxable :=
    if has h "priorTaxableAssessment" then pos (intField h "priorTaxableAssessment")
    else if hasPrior then priorVal
    else 0
  let cCapPct := max 100 (min 110 (if has h "homesteadCapPct" then intField h "homesteadCapPct" else 110))
  let countyTaxable :=
    if homesteadQual && priorTaxable > 0 then min phased (divR .halfUp (priorTaxable * cCapPct) 100)
    else phased
  let stateTaxable :=
    if homesteadQual && priorTaxable > 0 then min phased (divR .halfUp (priorTaxable * 110) 100)
    else phased
  let cRate := pos (intField h "countyRateBp")
  let sRate := pos (intField h "stateRateBp")
  let countyName := strField h "county"
  let cCharge :=
    if cRate ≤ 0 then [] else
    [flatCharge .propertyRecurrent s!"Maryland county real property tax ({countyName})"
      (divR .halfUp (countyTaxable * cRate) 10000) (level := .local) (base := countyTaxable)
      (statute := s!"Md. Code, Tax-Prop. §§ 8-103(a)(3), 8-104(b)-(c), 9-105(a)(5),(e),(k), 6-302 ({countyName}; phased {phased}, taxable {countyTaxable}, county rate {cRate} bp, homestead cap {cCapPct}%); 2026")]
  let sCharge :=
    if sRate ≤ 0 then [] else
    [flatCharge .propertyRecurrent "Maryland state real property tax"
      (divR .halfUp (stateTaxable * sRate) 10000) (level := .state) (base := stateTaxable)
      (statute := s!"Md. Code, Tax-Prop. §§ 8-103(a)(3), 8-104(b)-(c), 9-105(e)(2)(i), 6-301 (phased {phased}, state taxable {stateTaxable}, state rate {sRate} bp, state homestead cap 110%); 2026")]
  cCharge ++ sCharge

def mdPropertyFamily : Family :=
  { name := "4110 Maryland county real property tax (Tax-Prop. §§ 8-103, 8-104, 9-105)",
    covers := [],
    run := fun _ g _ => mdCountyPropertyCharges g }

#guard mdPhasedValue 420000 true 360000 1 0 == 380000
#guard mdPhasedValue 420000 true 360000 2 0 == 400000
#guard mdPhasedValue 420000 true 360000 3 0 == 420000
#guard mdPhasedValue 330000 true 360000 1 0 == 330000
#guard mdPhasedValue 420000 true 360000 1 120000 == 500000
#guard mdPhasedValue 420000 true 360000 1 80000 == 380000

def families : List Family := [family, ptetFamily, mdPropertyFamily]

-- hand figures: Baltimore City single wages 60,000 (2025): TI 53,450, tax 1,710
#guard mulR 53450 320 == 1710
#guard alertRateBp 2026 "Kent" == some 330
#guard alertRateBp 2025 "Allegany" == some 303
end UsGlobal.MdCountyTaxes
