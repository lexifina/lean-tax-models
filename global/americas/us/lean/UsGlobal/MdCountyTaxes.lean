import UsGlobal.Pit
import UsGlobal.StatePitUsbA2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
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
- Baltimore City Code art. 28 § 18-2 (codes.baltimorecity.gov, held exchange/law/US/md_baltimore_18_2.body):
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
  g.household.gross + pos (TaxKernel.K.«retirementIncome».int (hr g)) + isum (g.incomes.map (·.amount))

/-- § 10-105(a)(1) single schedule as in UsGlobal/States.lean (2025 Ch. 604). -/
def mdStateRate : Schedule := Schedule.ofList
  [(0, 200), (1000, 300), (2000, 400), (3000, 475), (100000, 500),
   (125000, 525), (150000, 550), (250000, 575), (500000, 625), (1000000, 650)]

-- provenance: property (well-formedness of the parameter record)
theorem mdStateRate_valid : TaxKernel.Schedule.wf mdStateRate = true := by decide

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
  if !resident then some (TaxKernel.K.«mdLowestCountyRateBp».int h lowestCountyBp)
  -- § 10-106 (a): "at least 2.25% but not more than 3.30%"
  else if TaxKernel.K.«mdCountyRateBp».has h then some (max 225 (min 330 (TaxKernel.K.«mdCountyRateBp».int h)))
  else if isBaltCity (TaxKernel.K.«county».str h) then some 320
  else alertRateBp g.year (TaxKernel.K.«county».str h)

def taxableIncome (g : CanonGlobal) (agi : Int) : Option Int :=
  let h := hr g
  if TaxKernel.K.«mdTaxableIncome».has h then some (pos (TaxKernel.K.«mdTaxableIncome».int h))
  else match UsGlobal.StatePitA2.compute g with
    -- resident, 2025 or 2026, any filing status: the State model's Maryland taxable income (§ 10-103 base)
    | some r => some r.taxable
    | none => if g.year == 2025 && single g then some (pos (agi - 3350 - mdExemption agi)) else none

def mulR (x r : Int) : Int := divR .down (x * r) 10000


/-- Full 2026 Maryland local income tax flat rates (22 flat-rate jurisdictions) from Maryland Resident Tax Booklet
2025 p. 20 (marylandcomptroller.gov, fetched 2026-12-03) and Comptroller Tax Alert revised Dec 22, 2025
(Allegany 3.20% TY 2026, Kent 3.30% TY 2026). Anne Arundel (progressive) and Frederick (4-tier) handled below.
Guarded to tax year 2026. -/
def normCountyName (c : String) : String :=
  let s := c.toLower.replace " county" ""
  s

def isAnneArundel (c : String) : Bool := normCountyName c == "anne arundel"
def isFrederick (c : String) : Bool := normCountyName c == "frederick"

def countyRate2026Bp (c : String) : Option Int :=
  match normCountyName c with
  | "allegany" => some 320
  | "baltimore city" | "city of baltimore" => some 320
  | "baltimore" => some 320
  | "calvert" => some 320
  | "caroline" => some 320
  | "carroll" => some 303
  | "cecil" => some 274
  | "charles" => some 303
  | "dorchester" => some 330
  | "garrett" => some 265
  | "harford" => some 306
  | "howard" => some 320
  | "kent" => some 330
  | "montgomery" => some 320
  | "prince george's" | "prince georges" => some 320
  | "queen anne's" | "queen annes" => some 320
  | "st. mary's" | "st mary's" | "st marys" | "saint mary's" | "saint marys" => some 320
  | "somerset" => some 320
  | "talbot" => some 240
  | "washington" => some 295
  | "wicomico" => some 320
  | "worcester" => some 225
  | _ => none

/-- Anne Arundel County 2026 progressive local income tax (Md. Code, Tax-Gen. § 10-106(c); 2025 MD Resident Booklet
p. i & Comptroller Tax Alert II.A): single/MFS 2.70% <= $50k, 2.94% $50k-$400k, 3.20% > $400k;
joint/HoH 2.70% <= $75k, 2.94% $75k-$480k, 3.20% > $480k. -/
def anneArundelSched (jointLike : Bool) : Schedule :=
  if jointLike then Schedule.ofList [(0, 270), (75000, 294), (480000, 320)]
  else Schedule.ofList [(0, 270), (50000, 294), (400000, 320)]

def anneArundelTax (jointLike : Bool) (ti : Int) : Int :=
  (anneArundelSched jointLike).tax {} (pos ti)

/-- Frederick County 2026 4-tier local income tax (Md. Code, Tax-Gen. § 10-106(c); 2025 MD Resident Booklet p. 20):
single/MFS: <=$25k 2.25%, <=$50k 2.75%, <=$150k 2.96%, >$150k 3.20%;
joint/HoH: <=$25k 2.25%, <=$100k 2.75%, <=$250k 2.96%, >$250k 3.20%. -/
def frederickRate2026Bp (jointLike : Bool) (ti : Int) : Int :=
  if jointLike then
    if ti ≤ 25000 then 225 else if ti ≤ 100000 then 275 else if ti ≤ 250000 then 296 else 320
  else
    if ti ≤ 25000 then 225 else if ti ≤ 50000 then 275 else if ti ≤ 150000 then 296 else 320

def countyCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  let milDom : String :=
    if g.year == 2026 && (TaxKernel.K.«militarySpouse».bool h || TaxKernel.K.«activeDutyMilitary».bool h) then
      let el := (TaxKernel.K.«electedTaxState».str h).toUpper
      if el != "" then el else (TaxKernel.K.«domicileState».str h).toUpper
    else ""
  let effMdSt : String := if milDom != "" then milDom else TaxKernel.K.«usState».str h
  if (g.year != 2025 && g.year != 2026) || effMdSt != "MD" || TaxKernel.K.«county».str h == "" then [] else
  let isMdExemptEntityLocal : Bool :=
    if g.year != 2026 then false else
    let e1 := (TaxKernel.K.«entity».str h).toLower
    let e2 := (TaxKernel.K.«entityType».str h).toLower
    let e3 := (TaxKernel.K.«entity».str g.raw).toLower
    let e4 := (TaxKernel.K.«entityType».str g.raw).toLower
    let exempts : List String :=
      ["irc501c3", "irc501", "501c3", "exempttrust", "exempt_trust",
       "commontrustfund", "common_trust_fund", "mutualfund", "mutual_fund", "ric"]
    exempts.contains e1 || exempts.contains e2 || exempts.contains e3 || exempts.contains e4
  if isMdExemptEntityLocal then [] else
  let resident := TaxKernel.K.«resident».bool h true
  let married := g.household.married
  let mfs := married && TaxKernel.K.«marriedFilingSeparately».bool h
  let jointLike := (married && !mfs) || (!married && !g.household.children.isEmpty)
  let cName := TaxKernel.K.«county».str h
  if g.year == 2026 && resident && !TaxKernel.K.«mdCountyRateBp».has h && isAnneArundel cName then
    match taxableIncome g (agiOf g) with
    | some ti =>
      let tax := anneArundelTax jointLike ti
      let effBp := if ti > 0 then divR .down (tax * 10000) ti else 270
      let agi := agiOf g
      let frac : Int → Int := fun x =>
        if TaxKernel.K.«partYear».bool h && agi > 0 then divR .down (x * pos (TaxKernel.K.«mdAgi».int h agi)) agi else x
      let eic := frac (pos (TaxKernel.K.«federalEic».int h))
      let eicCr := min tax (divR .down (eic * 10 * effBp) 10000)
      let eicRef := if TaxKernel.K.«mdCountyRefundableEic».bool h then pos (divR .down (eic * 5 * effBp) 10000 - tax) else 0
      let earned := g.household.gross
      let pov := if TaxKernel.K.«mdPovertyEligible».bool h then min (tax - eicCr) (frac (mulR earned effBp)) else 0
      let paid := pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStatePteTax».int h) + pos (TaxKernel.K.«otherStatePtetPaid».int h)
      let rawOth := if TaxKernel.K.«otherStateIncome».has h then pos (TaxKernel.K.«otherStateIncome».int h) else pos (TaxKernel.K.«otherStateSourceIncome».int h)
      let x := min ti (if g.year ≥ 2026 && TaxKernel.K.«otherState».str h != "" && paid > 0 && rawOth == 0 then ti else rawOth)
      let oth :=
        if paid == 0 || x == 0 || !(single g || TaxKernel.K.«mdTaxableIncome».has h) then 0 else
        let st : Int → Int := fun b => mdStateRate.tax {} b
        let statePart := min paid (st ti - st (ti - x))
        let total := min paid (st ti + anneArundelTax jointLike ti - st (ti - x) - anneArundelTax jointLike (ti - x))
        min (tax - eicCr - pov) (pos (total - statePart))
      [charge .pit "Maryland county income tax" ti id (fun _ => tax)
        (credit := eicCr + pov + oth + eicRef) (refundable := true) (level := .local)
        (statute := s!"Md. Tax-General §§ 10-103, 10-106(a),(c) (Anne Arundel County 2026 progressive brackets 2.70%/2.94%/3.20% on Maryland taxable income {ti}); 2026")]
    | none => []
  else
  let effRateOpt : Option Int :=
    if g.year == 2026 && resident && !TaxKernel.K.«mdCountyRateBp».has h then
      if isFrederick cName then
        (taxableIncome g (agiOf g)).map (fun ti => frederickRate2026Bp jointLike ti)
      else match countyRate2026Bp cName with
        | some r => some r
        | none => rateBp g resident
    else rateBp g resident
  match effRateOpt, taxableIncome g (agiOf g) with
  | some r, some ti =>
    let agi := agiOf g
    let tax := mulR ti r
    let frac : Int → Int := fun x =>
      if TaxKernel.K.«partYear».bool h && agi > 0 then divR .down (x * pos (TaxKernel.K.«mdAgi».int h agi)) agi else x
    let eic := frac (pos (TaxKernel.K.«federalEic».int h))
    -- § 10-704(d)(1); (d)(2) refund where enacted
    let eicCr := if resident then min tax (divR .down (eic * 10 * r) 10000) else 0
    let eicRef := if resident && TaxKernel.K.«mdCountyRefundableEic».bool h then pos (divR .down (eic * 5 * r) 10000 - tax) else 0
    -- § 10-709(d)
    let earned := g.household.gross
    let fracNr : Int → Int := fun x =>
      if (TaxKernel.K.«partYear».bool h || !resident) && agi > 0 then divR .down (x * pos (TaxKernel.K.«mdAgi».int h agi)) agi else x
    let pov := if TaxKernel.K.«mdPovertyEligible».bool h then min (tax - eicCr) (fracNr (mulR earned r)) else 0
    -- § 10-703(d),(e): county part = credit at state + county rates less credit at the state rate only
    -- § 10-703(d)(2): a member's pro rata share of pass-through entity tax paid to another state
    -- (`otherStatePteTax`, alias `otherStatePtetPaid`)
    let paid := pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStatePteTax».int h) + pos (TaxKernel.K.«otherStatePtetPaid».int h)
    let rawOth := if TaxKernel.K.«otherStateIncome».has h then pos (TaxKernel.K.«otherStateIncome».int h) else pos (TaxKernel.K.«otherStateSourceIncome».int h)
    let x := min ti (if g.year ≥ 2026 && TaxKernel.K.«otherState».str h != "" && paid > 0 && rawOth == 0 then ti else rawOth)
    let oth :=
      if !resident || paid == 0 || x == 0 || !(single g || TaxKernel.K.«mdTaxableIncome».has h) then 0 else
      let st : Int → Int := fun b => mdStateRate.tax {} b
      let statePart := min paid (st ti - st (ti - x))
      let total := min paid (st ti + mulR ti r - st (ti - x) - mulR (ti - x) r)
      min (tax - eicCr - pov) (pos (total - statePart))
    [charge .pit "Maryland county income tax" ti id (fun _ => tax)
      (credit := eicCr + pov + oth + eicRef) (refundable := true) (level := .local)
      (statute := s!"Md. Tax-General §§ 10-103, 10-106 (rate {r} bp of Maryland taxable income{if isBaltCity (TaxKernel.K.«county».str h) then "; Baltimore City Code art. 28 § 18-2, 3.2 %" else ""}){if resident then "" else ", § 10-106.1 nonresident"}; credits § 10-704(d),(e) county EIC, § 10-709 poverty credit, § 10-703(d),(e)(2) other-state credit, county part; {g.year}")]
  | _, _ => []

/-- Md. Code, Tax-Gen. § 10-103(a)(2)-(3) (mgaleg.maryland.gov, fetched 2026-12-04):
"(a) Each county shall have a county income tax on the Maryland taxable income of: ...
(2) each personal representative of an estate if the decedent was domiciled in the county on the date of the decedent's death;
(3) each resident fiduciary of: (i) a trust that is principally administered in the county; or (ii) a trust that is otherwise
principally connected to the county and is not principally administered in the State".
Conditions: Maryland county (`usState = "MD"`, `county`), estate/trust Maryland taxable income (`estateIncome`,
`fiduciaryIncome`, or `trustIncome` input flag), county rate (`alertRateBp`, Baltimore City 320 bp, or `mdCountyRateBp`).
Guarded to tax year 2026. -/
def fiduciaryCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "MD" || TaxKernel.K.«county».str h == "" then [] else
  let finc := pos (TaxKernel.K.«estateIncome».int h) + pos (TaxKernel.K.«fiduciaryIncome».int h) + pos (TaxKernel.K.«trustIncome».int h)
  if finc ≤ 0 then [] else
  match rateBp g true with
  | some r =>
    let tax := mulR finc r
    [charge .pit "Maryland county fiduciary income tax" finc id (fun _ => tax)
      (level := .local)
      (statute := s!"Md. Code, Tax-Gen. §§ 10-103(a)(2)-(3), 10-106 (estate of county decedent or resident fiduciary trust; rate {r} bp of Maryland taxable income); 2026")]
  | none => []

def family : Family :=
  { name := "1310 Maryland county income tax",
    covers := [.pit],
    run := fun _ g _ => countyCharges g ++ fiduciaryCharges g }

private def hasKey (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

/-- Maryland pass-through entity tax (mandatory nonresident & elective all-member), Md. Code, Tax-Gen. § 10-102.1.
Sources:
  - Md. Code, Tax-Gen. § 10-102.1 (mgaleg.maryland.gov, fetched 2026-12-04):
    (b)(2): "Each pass-through entity: (i) shall pay the tax imposed under paragraph (1) of this subsection with respect
    to the distributive shares or pro rata shares of the nonresident and nonresident entity members of the pass-through
    entity; or (ii) may elect to pay the tax imposed under paragraph (1) of this subsection with respect to the
    distributive shares or pro rata shares of all members of the pass-through entity."
    (d)(1)/(3)/(5): individual members taxed at "a rate equal to the sum of the rate of the tax imposed under § 10-106.1
    of this subtitle and the top marginal State tax rate for individuals under § 10-105(a) of this subtitle"; entity
    members taxed at "the rate of the tax for a corporation under § 10-105(b) of this subtitle".
    (d)(7): tax "may not exceed ... the sum of all of the [applicable] members' shares of the pass-through entity's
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
  -- USC-MD-99fdd042 (mandatory nonresident PTE tax, § 10-102.1(b)(2)(i), (d)) &
  -- USC-MD-c5801eab (2025 Md. Laws Ch. 604 §§ 5, 35, eff. Jan. 1, 2026: elective resident base includes non-MD-source share)
  let ptetKeys := ["ptetElection", "mdPtetElected", "ptetTaxableIncome",
    "nonresidentIndividualShare", "nonresidentEntityShare", "nonresidentTaxableIncome",
    "nonresidentDistributiveShare", "residentDistributiveShare", "nonMdSourceShare",
    "nonresidentEntityDistributiveShare", "residentEntityDistributiveShare"]
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let mOpt : Option Json :=
    match c.getObjVal? TaxKernel.K.«mdPtet».name with
    | .ok m => some m
    | _ =>
      match g.raw.getObjVal? TaxKernel.K.«mdPtet».name with
      | .ok m => some m
      | _ =>
        if TaxKernel.K.«usState».str c == "MD" && ptetKeys.any (hasKey c ·) then some c
        else if TaxKernel.K.«usState».str g.raw == "MD" && ptetKeys.any (hasKey g.raw ·) then some g.raw
        else none
  match mOpt with
  | none => []
  | some m =>
    let et := (if TaxKernel.K.«entityType».str m != "" then TaxKernel.K.«entityType».str m else TaxKernel.K.«entity».str m).toLower
    let badEntity := et == "c_corp" || et == "corporation" || et == "c_corporation"
    if badEntity then [] else
    let elected := TaxKernel.K.«elected».bool m || TaxKernel.K.«ptetElection».bool m || TaxKernel.K.«mdPtetElected».bool m
    if !elected && (TaxKernel.K.«isPtp».bool m || TaxKernel.K.«isReit».bool m || TaxKernel.K.«isTaxExempt».bool m || TaxKernel.K.«isMdPteMember».bool m) then [] else
    let indivBase :=
      if elected then
        pos (TaxKernel.K.«individualShare».int m) + pos (TaxKernel.K.«residentIndividualShare».int m)
        + pos (TaxKernel.K.«nonresidentIndividualShare».int m) + pos (TaxKernel.K.«ptetTaxableIncome».int m)
        + pos (TaxKernel.K.«passThroughIncome».int m) + pos (TaxKernel.K.«taxableIncome».int m)
        + pos (TaxKernel.K.«residentDistributiveShare».int m) + pos (TaxKernel.K.«nonresidentDistributiveShare».int m)
        + (if g.year >= 2026 then pos (TaxKernel.K.«nonMdSourceShare».int m) else 0)
      else
        pos (TaxKernel.K.«nonresidentIndividualShare».int m) + pos (TaxKernel.K.«nonresidentTaxableIncome».int m)
        + pos (TaxKernel.K.«nonresidentDistributiveShare».int m)
    let entityBase :=
      if elected then
        pos (TaxKernel.K.«entityShare».int m) + pos (TaxKernel.K.«residentEntityShare».int m)
        + pos (TaxKernel.K.«nonresidentEntityShare».int m) + pos (TaxKernel.K.«entityMemberIncome».int m)
        + pos (TaxKernel.K.«corporateMemberShare».int m)
        + pos (TaxKernel.K.«residentEntityDistributiveShare».int m) + pos (TaxKernel.K.«nonresidentEntityDistributiveShare».int m)
      else
        pos (TaxKernel.K.«nonresidentEntityShare».int m) + pos (TaxKernel.K.«nonresidentEntityDistributiveShare».int m)
    let totalBase := indivBase + entityBase
    if totalBase == 0 then [] else
    let lowestCountyBp := if TaxKernel.K.«mdLowestCountyRateBp».has m then pos (TaxKernel.K.«mdLowestCountyRateBp».int m) else 225
    let indivRateBp := 650 + lowestCountyBp
    let entityRateBp := 825
    let gross := divR .halfUp (indivBase * indivRateBp + entityBase * entityRateBp) 10000
    let due :=
      if TaxKernel.K.«distributableCashFlow».has m then min gross (pos (TaxKernel.K.«distributableCashFlow».int m))
      else if TaxKernel.K.«dcf».has m then min gross (pos (TaxKernel.K.«dcf».int m))
      else if !elected && TaxKernel.K.«nonresidentDcf».has m then min gross (pos (TaxKernel.K.«nonresidentDcf».int m))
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

/-- Md. Code, Tax-Prop. § 9-103(d)(1),(5) (mgaleg.maryland.gov, fetched 2026-12-04,
sha256 c5591a6be589f93062c7f391d7a48747e02a757747acb9ec85645c480d953cef):
Enterprise zone property tax credit percentage on eligible assessment:
- Focus area (§ 9-103(d)(5)(ii)): 80% for each of the 10 taxable years.
- Standard enterprise zone (§ 9-103(d)(1)(i)-(vi)): 80% in years 1-5, 70% year 6,
  60% year 7, 50% year 8, 40% year 9, 30% year 10; 0% after year 10.
State property tax is not affected (§ 9-103(e)(4)). -/
def mdEnterpriseZonePct (yr : Int) (focusArea : Bool) : Int :=
  if yr < 1 || yr > 10 then 0
  else if focusArea then 80
  else if yr ≤ 5 then 80
  else if yr == 6 then 70
  else if yr == 7 then 60
  else if yr == 8 then 50
  else if yr == 9 then 40
  else 30

/-- Md. Code, Tax-Prop. §§ 8-103, 8-104, 9-105, 6-301, 6-302 (fetched mgaleg.maryland.gov 2026-12-04):
Triennial phased reassessment and mandatory Homestead Property Tax Credit (§ 9-105(a)(5), (e)(1)-(5), (k):
principal dwelling occupied > 6 months; State homestead cap 110%; county cap 100%-110%, default 110%).
County and State rates (cents per $100 = basis points) are supplied via countyRateBp / stateRateBp
(county rate schedules and BPW rate pages returned 403/404; no unverified rate is defaulted).
Guarded to tax year 2026. -/
def mdCountyPropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "MD" || !TaxKernel.K.«county».has h then [] else
  if !(TaxKernel.K.«assessedValue».has h || TaxKernel.K.«marketValue».has h || TaxKernel.K.«principalResidenceAssessedValue».has h) then [] else
  if !(TaxKernel.K.«countyRateBp».has h || TaxKernel.K.«stateRateBp».has h) then [] else
  let fullVal :=
    if TaxKernel.K.«assessedValue».has h then pos (TaxKernel.K.«assessedValue».int h)
    else if TaxKernel.K.«principalResidenceAssessedValue».has h then pos (TaxKernel.K.«principalResidenceAssessedValue».int h)
    else pos (TaxKernel.K.«marketValue».int h)
  let hasPrior := TaxKernel.K.«priorValue».has h
  let priorVal := pos (TaxKernel.K.«priorValue».int h)
  let phaseYear := TaxKernel.K.«phaseYear».int h 3
  let improvements := pos (TaxKernel.K.«improvements».int h)
  let phased := mdPhasedValue fullVal hasPrior priorVal phaseYear improvements
  -- Md. Code, Tax-Prop. § 9-105(a)(3), (a)(5), (d)(4), (e)(1)-(5) (mgaleg.maryland.gov, fetched 2026-12-04,
  -- sha256 394103d972f1be5e69641cdca7b2120222d9ae8a2b1993910948c421d77c3b8e):
  -- Homestead credit for principal residence (`homestead`, `agEntityHomesite`, or `principalResidenceAssessedValue`
  -- unless `homestead` is explicitly false), occupied > 6 months (`monthsOccupied`).
  let isPrinRes := TaxKernel.K.«principalResidenceAssessedValue».has h && (!TaxKernel.K.«homestead».has h || TaxKernel.K.«homestead».bool h)
  let homesteadQual := (TaxKernel.K.«homestead».bool h || TaxKernel.K.«agEntityHomesite».bool h || isPrinRes) && (if TaxKernel.K.«monthsOccupied».has h then TaxKernel.K.«monthsOccupied».int h > 6 else true)
  let priorTaxable :=
    if TaxKernel.K.«priorTaxableAssessment».has h then pos (TaxKernel.K.«priorTaxableAssessment».int h)
    else if hasPrior then priorVal
    else 0
  let cCapPct := max 100 (min 110 (if TaxKernel.K.«homesteadCapPct».has h then TaxKernel.K.«homesteadCapPct».int h else 110))
  let countyTaxable :=
    if homesteadQual && priorTaxable > 0 then min phased (divR .halfUp (priorTaxable * cCapPct) 100)
    else phased
  let stateTaxable :=
    if homesteadQual && priorTaxable > 0 then min phased (divR .halfUp (priorTaxable * 110) 100)
    else phased
  let cRate := pos (TaxKernel.K.«countyRateBp».int h)
  let sRate := pos (TaxKernel.K.«stateRateBp».int h)
  let countyName := TaxKernel.K.«county».str h
  -- Md. Code, Tax-Prop. § 9-103(a)(5)-(6), (b)(1), (d)(1),(5), (e)(1)-(4):
  -- Enterprise zone credit applies only to nonresidential qualified property (`!homesteadQual && !residential`),
  -- against county/municipal property tax (not State property tax under § 9-103(e)(4)), on eligible assessment
  -- (actual value less base year value).
  let ezYr := TaxKernel.K.«enterpriseZoneYear».int h
  let ezFocus := TaxKernel.K.«enterpriseZoneFocusArea».bool h
  let ezPct :=
    if ezYr ≥ 1 && !homesteadQual && !TaxKernel.K.«residential».bool h && !TaxKernel.K.«enterpriseZoneClosedPost2025».bool h
    then mdEnterpriseZonePct ezYr ezFocus
    else 0
  let ezEligible :=
    if ezPct ≤ 0 then 0
    else if TaxKernel.K.«enterpriseZoneEligibleAssessment».has h then min countyTaxable (pos (TaxKernel.K.«enterpriseZoneEligibleAssessment».int h))
    else pos (countyTaxable - pos (TaxKernel.K.«enterpriseZoneBaseValue».int h))
  let grossCountyTax := divR .halfUp (countyTaxable * cRate) 10000
  let ezCredit :=
    if ezPct ≤ 0 || ezEligible ≤ 0 || cRate ≤ 0 then 0
    else
      let ezTax := divR .halfUp (ezEligible * cRate) 10000
      divR .halfUp (ezTax * ezPct) 100
  let netCountyTax := pos (grossCountyTax - ezCredit)
  let cCharge :=
    if cRate ≤ 0 then [] else
    [flatCharge .propertyRecurrent s!"Maryland county real property tax ({countyName})"
      netCountyTax (level := .local) (base := countyTaxable)
      (statute := s!"Md. Code, Tax-Prop. §§ 8-103(a)(3), 8-104(b)-(c), 9-105(a)(3),(a)(5),(d)(4),(e),(k), 9-103(d)(1),(5),(e), 6-302 ({countyName}; phased {phased}, taxable {countyTaxable}, county rate {cRate} bp, homestead cap {cCapPct}%, EZ year {ezYr} pct {ezPct}% credit {ezCredit}); 2026")]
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

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mdPhasedValue 420000 true 360000 1 0 == 380000
#guard mdPhasedValue 420000 true 360000 2 0 == 400000
#guard mdPhasedValue 420000 true 360000 3 0 == 420000
#guard mdPhasedValue 330000 true 360000 1 0 == 330000
#guard mdEnterpriseZonePct 1 false == 80
#guard mdEnterpriseZonePct 6 false == 70
#guard mdEnterpriseZonePct 8 true == 80
#guard mdEnterpriseZonePct 11 false == 0
#guard mdPhasedValue 420000 true 360000 1 120000 == 500000
#guard mdPhasedValue 420000 true 360000 1 80000 == 380000


/-- Object under `k` on household, top-level record, or company record (for optional 2026 rules). -/
def inputObj (g : CanonGlobal) (k : String) : Option Json :=
  if has g.household.raw k then some (g.household.raw.getObjValD k)
  else if has g.raw k then some (g.raw.getObjValD k)
  else
    let c := g.raw.getObjValD TaxKernel.K.«company».name
    if has c k then some (c.getObjValD k) else none

/-- Md. Code, Tax-Gen. § 9-305(a)(2),(3),(5), (b)(2)-(7) (fetched mgaleg.maryland.gov 2026-12-04,
sha256 68dcad20):
- Base rates: (a)(2) "23.5 cents for each gallon of gasoline other than aviation gasoline";
  (a)(3) "24.25 cents for each gallon of special fuel other than clean-burning fuel or turbine fuel";
  (a)(5) "23.5 cents for each gasoline-equivalent gallon of clean-burning fuel except electricity".
- (b)(2),(5): July 1 annual CPI-U increase "rounded to the nearest one-tenth of a cent".
- (b)(6)(i): "If there is a decline or no growth in the Consumer Price Index for All Urban Consumers,
  the motor fuel tax rates shall remain unchanged."
- (b)(6)(ii): "Any increase in the motor fuel tax rates under paragraph (5) of this subsection may not
  be greater than 8% of the motor fuel tax rate effective in the previous year."
- (b)(7): floor-stock tax on inventory of tax-paid motor fuel held for sale at start of business on
  date of increase, remitted within 30 days.
Returns (newRateHundredthsCent, increaseHundredthsCent). -/
def mdIndexedFuelRate (priorRateH : Int) (cpiGrowthBp : Int) : Int × Int :=
  if priorRateH ≤ 0 || cpiGrowthBp ≤ 0 then (pos priorRateH, 0)
  else
    let cappedBp := min 800 cpiGrowthBp
    let maxIncH := (priorRateH * 800) / 10000
    let roundedTenths := divR .halfUp (priorRateH * cappedBp) 100000
    let incH := min (roundedTenths * 10) ((maxIncH / 10) * 10)
    (priorRateH + incH, incH)

def mdMotorFuelIndexCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match inputObj g "mdMotorFuelIndex" with
  | none => []
  | some o =>
    let fuelType := TaxKernel.K.«fuelType».str o
    let defaultBaseH : Int := if fuelType == "special" || fuelType == "diesel" then 2425 else 2350
    let priorRateH := if TaxKernel.K.«priorRateHundredthsCent».has o then pos (TaxKernel.K.«priorRateHundredthsCent».int o) else defaultBaseH
    let cpiGrowthBp := TaxKernel.K.«cpiGrowthBp».int o 0
    let (newRateH, incH) := mdIndexedFuelRate priorRateH cpiGrowthBp
    let gallons := pos (TaxKernel.K.«gallons».int o)
    let floorStock := pos (TaxKernel.K.«floorStockGallons».int o)
    let fuelDue := if gallons > 0 then divR .halfUp (gallons * newRateH) 10000 else 0
    let floorDue := if floorStock > 0 && incH > 0 then divR .halfUp (floorStock * incH) 10000 else 0
    let totalDue := fuelDue + floorDue
    [flatCharge .excise "Maryland indexed motor fuel excise and floor-stock tax" totalDue
      (level := .state) (base := gallons + floorStock)
      (statute := s!"Md. Code, Tax-Gen. § 9-305(b)(2)-(7) (prior {priorRateH}/100c, CPI {cpiGrowthBp} bp -> new {newRateH}/100c, inc {incH}/100c; gallons {gallons}, floorStock {floorStock}); 2026")]

def mdMotorFuelIndexFamily : Family :=
  { name := "5121 Maryland motor fuel CPI-U indexing and floor-stock tax (Tax-Gen. § 9-305(b))",
    covers := [],
    run := fun _ g _ => mdMotorFuelIndexCharges g }

/-- Md. Code, Tax-Prop. § 6-301(a), (b)(1)-(2) (fetched mgaleg.maryland.gov 2026-12-04,
sha256 88bff005):
- (a): "the Board of Public Works annually shall set the rates for State property tax for the next
  taxable year as authorized by the General Assembly" (real and operating personal property;
  BPW rate page returned 403, so annual rates are supplied via input fields in tenths of a cent per
  $100 assessment or basis points).
- (b)(1): "Intangible personal property is subject to State property tax as otherwise provided in
  this title at the rate set annually by the Board of Public Works under subsection (a) of this
  section, if: (i) ... paid interest or dividends during the 12 months that precede the date of
  finality; (ii) interest or dividends were withheld ... to avoid the tax; (iii) ... newly issued
  bonds, certificates of indebtedness, or evidences of debt on which interest is not in default; or
  (iv) a stock dividend has been declared ... during the 12 months that precede the date of finality."
- (b)(2): "The State property tax rate for the intangible personal property may not exceed 15 cents
  for each $100 of an assessment." (150 tenths of a cent per $100 = 15 bp). -/
def mdStatePropertyCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match inputObj g "mdStatePropertyTax" with
  | none => []
  | some o =>
    let realVal := pos (TaxKernel.K.«realAssessment».int o)
    let realRateT :=
      if TaxKernel.K.«realRateTenthsCentPer100».has o then pos (TaxKernel.K.«realRateTenthsCentPer100».int o)
      else pos (TaxKernel.K.«realRateBp».int o) * 10
    let opVal := pos (TaxKernel.K.«operatingPersonalAssessment».int o)
    let opRateT :=
      if TaxKernel.K.«operatingRateTenthsCentPer100».has o then pos (TaxKernel.K.«operatingRateTenthsCentPer100».int o)
      else pos (TaxKernel.K.«operatingRateBp».int o) * 10
    let realOpDue :=
      (if realVal > 0 && realRateT > 0 then divR .halfUp (realVal * realRateT) 100000 else 0) +
      (if opVal > 0 && opRateT > 0 then divR .halfUp (opVal * opRateT) 100000 else 0)
    let realOpCharge :=
      if realVal + opVal ≤ 0 then [] else
      [flatCharge .propertyRecurrent "Maryland state property tax (BPW real and operating personal)"
        realOpDue (level := .state) (base := realVal + opVal)
        (statute := s!"Md. Code, Tax-Prop. § 6-301(a) (real {realVal} @ {realRateT}/1000 pct, operating {opVal} @ {opRateT}/1000 pct); 2026")]
    let intangVal := pos (TaxKernel.K.«intangibleAssessment».int o)
    let rawIntangRateT :=
      if TaxKernel.K.«bpwIntangibleRateTenthsCentPer100».has o then pos (TaxKernel.K.«bpwIntangibleRateTenthsCentPer100».int o)
      else pos (TaxKernel.K.«bpwIntangibleRateBp».int o) * 10
    let effIntangRateT := min 150 rawIntangRateT
    let subjectIntang :=
      TaxKernel.K.«paidInterestOrDividends».bool o ||
      TaxKernel.K.«withheldToAvoidTax».bool o ||
      TaxKernel.K.«newlyIssuedBondsNotInDefault».bool o ||
      TaxKernel.K.«stockDividendDeclared».bool o
    let intangDue :=
      if intangVal > 0 && subjectIntang && effIntangRateT > 0 then divR .halfUp (intangVal * effIntangRateT) 100000
      else 0
    let intangCharge :=
      if intangVal ≤ 0 then [] else
      [flatCharge .propertyRecurrent "Maryland state intangible personal property tax"
        intangDue (level := .state) (base := if subjectIntang then intangVal else 0)
        (statute := s!"Md. Code, Tax-Prop. § 6-301(b)(1)-(2) (subject={subjectIntang}, capped rate {effIntangRateT}/1000 pct, max 15c/$100); 2026")]
    realOpCharge ++ intangCharge

def mdStatePropertyFamily : Family :=
  { name := "4111 Maryland state property tax (Tax-Prop. § 6-301(a),(b))",
    covers := [],
    run := fun _ g _ => mdStatePropertyCharges g }

/-- Md. Code, Tax-Prop. § 12-103(a)(1)-(2), (a-1), (b)(1)-(3) (fetched mgaleg.maryland.gov 2026-12-04,
sha256 9b5b2a1a):
- (a)(1): applied to "each $500 or fraction of $500 of consideration payable or of the principal
  amount of the debt secured for an instrument of writing".
- (a)(2): consideration "(i) includes the amount of any mortgage or deed of trust assumed by the
  grantee; and (ii) ... includes only the amount paid or delivered in return for the sale of the
  property and does not include the amount of any debt forgiven or no longer secured by a mortgage
  or deed of trust on the property."
- (a-1)(1)-(2): controlling interest transfer in real property entity (§ 12-117) owning IRC § 42
  low-income housing: per $500 or fraction of actual payment made by purchaser to seller.
- (b)(1): Baltimore City / county governing body sets local recordation tax rate per $500.
- (b)(2): optional local exemption of specified consideration for owner-occupied residential real
  property if grantee intends to occupy as principal residence for at least 7 months of 12-month period.
- (b)(3): optional local exemption for residentially improved owner-occupied real property with
  grantee sworn statement that (i) grantee never owned MD principal residence and will occupy as
  principal residence, or (ii) co-maker/guarantor of purchase money mortgage (§ 12-108(i)) who will
  not occupy as principal residence. -/
def mdRecordationDue (grossBase exemption rateCentsPer500 : Int) : Int :=
  let taxable := pos (pos grossBase - pos exemption)
  let units := if taxable > 0 then (taxable + 499) / 500 else 0
  divR .halfUp (units * pos rateCentsPer500) 100

def mdLocalRecordationCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  match inputObj g "mdLocalRecordationTax" with
  | none => []
  | some o =>
    let rateCents := pos (TaxKernel.K.«rateCentsPer500».int o)
    if rateCents ≤ 0 then [] else
    let juris := let j := TaxKernel.K.«jurisdiction».str o; if j == "" then "County" else j
    let isLihtc := TaxKernel.K.«lihtcControllingInterest».bool o
    let paid := pos (TaxKernel.K.«considerationPaid».int o)
    let assumed := pos (TaxKernel.K.«assumedMortgage».int o)
    let debt := pos (TaxKernel.K.«debtSecured».int o)
    -- forgivenDebt is explicitly excluded under § 12-103(a)(2)(ii)
    let grossBase := if isLihtc then paid else max (paid + assumed) debt
    let firstTimeQual :=
      TaxKernel.K.«localFirstTimeExemption».bool o &&
      TaxKernel.K.«residentialOwnerOccupied».bool o &&
      TaxKernel.K.«granteeSwornStatement».bool o &&
      (TaxKernel.K.«firstTimeMdHomebuyer».bool o || TaxKernel.K.«purchaseMoneyGuarantor».bool o)
    let firstTimeEx :=
      if !firstTimeQual then 0
      else if TaxKernel.K.«firstTimeExemptionAmount».has o then pos (TaxKernel.K.«firstTimeExemptionAmount».int o)
      else grossBase
    let prinResQual :=
      TaxKernel.K.«ownerOccupied».bool o &&
      (if TaxKernel.K.«monthsOccupied».has o then TaxKernel.K.«monthsOccupied».int o ≥ 7 else true)
    let prinResEx := if prinResQual then pos (TaxKernel.K.«principalResidenceExemption».int o) else 0
    let totalEx := min grossBase (max firstTimeEx prinResEx)
    let taxable := pos (grossBase - totalEx)
    let due := mdRecordationDue grossBase totalEx rateCents
    [flatCharge .transactions s!"Maryland local recordation tax ({juris})" due
      (level := .local) (base := taxable)
      (statute := s!"Md. Code, Tax-Prop. § 12-103(a)(1)-(2),(a-1),(b)(1)-(3) ({juris}; base {grossBase}, exemption {totalEx}, taxable {taxable}, rate {rateCents}c/$500); 2026")]

def mdLocalRecordationFamily : Family :=
  { name := "4410 Maryland local recordation tax (Tax-Prop. § 12-103(a),(a-1),(b))",
    covers := [],
    run := fun _ g _ => mdLocalRecordationCharges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mdIndexedFuelRate 4610 300 == (4750, 140)
#guard mdIndexedFuelRate 4000 1000 == (4320, 320)
#guard mdIndexedFuelRate 4000 (-200) == (4000, 0)
#guard mdRecordationDue 250100 0 500 == 2505
#guard mdRecordationDue 300000 50000 445 == 2225
#guard mdRecordationDue 300000 300000 500 == 0


/-!
## Maryland Estate & Inheritance Taxes (TY 2026)
Official text read (mgaleg.maryland.gov, fetched 2026-12-03):
- Md. Code, Tax-Gen. §§ 7-202, 7-204(a)-(b): 10% collateral inheritance tax on clear value.
- Md. Code, Tax-Gen. § 7-203(b)(2): 0% exemption for grandparent, parent, spouse, child, stepparent, stepchild,
  lineal descendant, sibling, spouse of child/lineal descendant, and charitable organizations.
- Md. Code, Tax-Gen. § 7-203(f): exemption if total property passing to any one person does not exceed $1,000.
- Md. Code, Tax-Gen. § 7-203(g); Est. & Trusts § 5-601(a): small-estate exemption (estate <= $50,000).
- Md. Code, Tax-Gen. §§ 7-304(b)(1)(i), 7-309(b)(1)-(3); 26 U.S.C. § 2011 (2000): estate tax capped at lesser
  of 2000 IRC § 2011 credit or 16% above $5,000,000 exclusion (+ DSUE), less other state death taxes / MD inheritance tax.
Guarded strictly to TY 2026 and skipped on legacy mdInheritanceKnown / mdEstateKnown inputs.
-/
private def arrJ (j : Json) : List Json :=
  match j with | .arr a => a.toList | _ => []

private def mdExemptRelation (rel : String) : Bool :=
  let r := rel.toLower
  (["grandparent", "parent", "stepparent", "spouse", "surviving_spouse", "child", "stepchild",
    "grandchild", "lineal_descendant", "descendant", "sibling", "brother", "sister",
    "child_spouse", "lineal_descendant_spouse", "charity", "501c3", "exempt"] : List String).contains r

private def mdEstateCreditMills (estate excl : Int) : Int :=
  if estate ≤ excl then 0 else
    let adjusted := estate - 60000
    let credit := 290800000
      + 112 * min 1000000 (pos (adjusted - 4040000))
      + 120 * min 1000000 (pos (adjusted - 5040000))
      + 128 * min 1000000 (pos (adjusted - 6040000))
      + 136 * min 1000000 (pos (adjusted - 7040000))
      + 144 * min 1000000 (pos (adjusted - 8040000))
      + 152 * min 1000000 (pos (adjusted - 9040000))
      + 160 * pos (adjusted - 10040000)
    min credit (160 * (estate - excl))

def mdEstateInheritance2026Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let st := if TaxKernel.K.«usState».str h != "" then TaxKernel.K.«usState».str h else TaxKernel.K.«usState».str g.raw
  if st != "MD" then [] else
  -- Never collide with legacy mdInheritanceKnown / mdEstateKnown contracts in States.lean
  if TaxKernel.K.«mdInheritanceResidentDecedent».has h || TaxKernel.K.«mdEstateResidentDecedent».has h then [] else
  let tsRaw := arrJ (g.raw.getObjValD TaxKernel.K.«transfers».name)
  let ts := if tsRaw.isEmpty then arrJ (h.getObjValD TaxKernel.K.«transfers».name) else tsRaw
  if ts.isEmpty then [] else
  if ts.all (fun t => !TaxKernel.K.«amount».has t && TaxKernel.K.«region».has t && TaxKernel.K.«date».has t) then [] else
  let inhTransfers := ts.filter (fun t => (TaxKernel.K.«kind».str t).toLower == "inheritance")
  let estTransfers := ts.filter (fun t => (TaxKernel.K.«kind».str t).toLower == "estate")
  let inhClear (t : Json) : Int :=
    let gross := if TaxKernel.K.«amount».has t then pos (TaxKernel.K.«amount».int t) else pos (TaxKernel.K.«value».int t)
    pos (gross - pos (TaxKernel.K.«expenses@amount».int t))
  let totalInh : Int := inhTransfers.foldl (fun acc t => acc + inhClear t) 0
  let hasEstVal := TaxKernel.K.«estateValue».has h || TaxKernel.K.«estateValue».has g.raw
  let estValField := max (pos (TaxKernel.K.«estateValue».int h)) (pos (TaxKernel.K.«estateValue».int g.raw))
  let isSmallEstate :=
    TaxKernel.K.«smallEstate».bool h || TaxKernel.K.«smallEstate».bool g.raw ||
    (if hasEstVal then estValField ≤ 50000
     else totalInh ≤ 50000 && !TaxKernel.K.«regularEstate».bool h && !TaxKernel.K.«regularEstate».bool g.raw)
  let inhCharges : List Charge :=
    if inhTransfers.isEmpty then [] else
    let taxTotal := inhTransfers.foldl (fun acc t =>
      let v := inhClear t
      let rel := TaxKernel.K.«relation».str t
      if isSmallEstate || mdExemptRelation rel || v ≤ 1000 then acc
      else acc + divR .halfUp (v * 1000) 10000) 0
    [flatCharge .estate "Maryland inheritance tax" taxTotal (level := .state) (base := totalInh)
      (statute := s!"Md. Code, Tax-Gen. §§ 7-202, 7-203(b)(2),(f),(g), 7-204(a)-(b); Est. & Trusts § 5-601(a) (10% collateral rate; exempt lineal/spouse/sibling/charity, <=$1,000 per recipient, and <=$50,000 small estate; clear value {totalInh}, tax {taxTotal}); 2026")]
  let estCharges : List Charge :=
    if estTransfers.isEmpty then [] else
    estTransfers.map (fun t =>
      let est := if TaxKernel.K.«amount».has t then pos (TaxKernel.K.«amount».int t) else pos (TaxKernel.K.«value».int t)
      let excl := 5000000 + pos (TaxKernel.K.«dsue».int t)
      let other := pos (TaxKernel.K.«otherStateDeathTax».int t) + pos (TaxKernel.K.«mdInheritanceTax».int t)
      let grossTax := divR .halfUp (mdEstateCreditMills est excl) 1000
      let netTax := pos (grossTax - other)
      flatCharge .estate "Maryland estate tax" netTax (level := .state) (base := est)
        (statute := s!"Md. Code, Tax-Gen. §§ 7-304(b)(1)(i), 7-309(b)(1)-(3); 26 U.S.C. § 2011 (2000) (estate {est}, exclusion {excl}, gross {grossTax}, other death tax credit {other}, net {netTax}); 2026"))
  inhCharges ++ estCharges

def mdEstateInheritance2026Family : Family :=
  { name := "4300 Maryland estate and inheritance taxes (TY 2026; Tax-Gen. §§ 7-202..7-204, 7-304, 7-309)",
    covers := [],
    run := fun _ g _ => mdEstateInheritance2026Charges g }

/-!
## Maryland Special Income Tax Withholding (TY 2026)
Official text read (mgaleg.maryland.gov, Tax-Gen. § 10-908, fetched 2026-12-03):
- § 10-908(c): elective withholding on annuity, sick pay, or retirement distributions upon payee request.
- § 10-908(d)(1): wagering winnings withholding for residents = 3.0% + top individual state rate (6.50%) = 9.50%.
- § 10-908(d)(2): wagering winnings withholding for nonresidents = § 10-106.1 rate (2.25%) + top state rate (6.50%) = 8.75%.
- § 10-908(e): SRPS death benefit withholding = 4.75% + county rate.
- § 10-908(f): eligible rollover distribution withholding = 7.75%.
Guarded strictly to TY 2026.
-/
def mdWithholding2026Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let st := if TaxKernel.K.«usState».str h != "" then TaxKernel.K.«usState».str h else TaxKernel.K.«usState».str g.raw
  if st != "MD" then [] else
  let reqWh := pos (max (TaxKernel.K.«requestedWithholding».int h) (TaxKernel.K.«requestedWithholding».int g.raw))
  let cElective :=
    if reqWh ≤ 0 then [] else
    let retDist := pos (max (TaxKernel.K.«retirementDistribution».int h) (TaxKernel.K.«retirementDistribution».int g.raw))
    [flatCharge .pit "Maryland elective retirement withholding" reqWh (level := .state) (base := if retDist > 0 then retDist else reqWh)
      (statute := s!"Md. Code, Tax-Gen. § 10-908(c): elective income tax withholding on annuity, sick pay, or retirement distribution per payee request ({reqWh}); 2026")]
  let wag := pos (max (TaxKernel.K.«wageringWinnings».int h) (TaxKernel.K.«wageringWinnings».int g.raw))
  let cWag :=
    if wag ≤ 0 then [] else
    let res := if TaxKernel.K.«resident».has h then TaxKernel.K.«resident».bool h true else TaxKernel.K.«resident».bool g.raw true
    let rBp := if res then 950 else 875
    let tax := divR .down (wag * rBp) 10000
    [flatCharge .pit "Maryland wagering winnings withholding" tax (level := .state) (base := wag)
      (statute := s!"Md. Code, Tax-Gen. § 10-908(d)({if res then "1" else "2"}): wagering winnings withholding at {rBp} bp ({if res then "3.0% + 6.50% top state rate = 9.50% resident" else "2.25% § 10-106.1 + 6.50% top state rate = 8.75% nonresident"}); 2026")]
  let srps := pos (max (TaxKernel.K.«srpsDeathBenefit».int h) (TaxKernel.K.«srpsDeathBenefit».int g.raw))
  let cSrps :=
    if srps ≤ 0 then [] else
    let cBp :=
      if TaxKernel.K.«mdCountyRateBp».has h then max 225 (min 330 (TaxKernel.K.«mdCountyRateBp».int h))
      else match countyRate2026Bp (TaxKernel.K.«county».str h) with
        | some r => r
        | none => lowestCountyBp
    let rBp := 475 + cBp
    let tax := divR .down (srps * rBp) 10000
    [flatCharge .pit "Maryland SRPS death benefit withholding" tax (level := .state) (base := srps)
      (statute := s!"Md. Code, Tax-Gen. § 10-908(e): SRPS death benefit withholding at 4.75% + county rate ({cBp} bp) = {rBp} bp; 2026")]
  let roll := pos (max (TaxKernel.K.«eligibleRolloverDistribution».int h) (TaxKernel.K.«eligibleRolloverDistribution».int g.raw))
  let cRoll :=
    if roll ≤ 0 then [] else
    let tax := divR .down (roll * 775) 10000
    [flatCharge .pit "Maryland eligible rollover withholding" tax (level := .state) (base := roll)
      (statute := "Md. Code, Tax-Gen. § 10-908(f): eligible rollover distribution withholding at 7.75%; 2026")]
  cElective ++ cWag ++ cSrps ++ cRoll

def mdWithholding2026Family : Family :=
  { name := "1190 Maryland special income tax withholding (TY 2026; Tax-Gen. § 10-908(c)-(f))",
    covers := [],
    run := fun _ g _ => mdWithholding2026Charges g }

/-!
## Maryland Employer Unemployment Insurance (TY 2026 Table A + 0.15% Admin Fee)
Official text read (mgaleg.maryland.gov, Lab. & Empl. §§ 8-605.1(b), 8-612(a)(1)-(2),(d)(1), fetched 2026-12-03;
U.S. DOL Significant Provisions of State UI Laws Jan 2026 confirming Table A 0.30%-7.50% and $8,500 wage base):
- Table A (§ 8-612(d)(1)): benefit ratio 0.0000 -> 0.30%; each 0.0027 band adds 0.30% up to 7.50% max.
- § 8-605.1(b)(1)-(2) (CY 2026): 0.15% UI administrative fee, and regular UI rate reduced by 0.15% (min 0%).
Guarded strictly to TY 2026 and explicit `benefitRatio` / `benefitRatioBp`.
-/
private def jsonTo10k (j : Json) : Option Int :=
  match j with
  | .num n =>
    let m := n.mantissa
    let e := n.exponent
    if e ≤ 4 then some (m * (10 ^ (4 - e) : Nat))
    else some (divR .halfUp m (10 ^ (e - 4) : Nat))
  | _ => none

def mdUiTableABp (br10k : Int) : Int :=
  if br10k ≤ 0 then 30
  else
    let step := (br10k - 1) / 27 + 1
    min 750 (30 + step * 30)

def mdUi2026Charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := hr g
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let st :=
    if TaxKernel.K.«usState».str c != "" then TaxKernel.K.«usState».str c
    else if TaxKernel.K.«usState».str h != "" then TaxKernel.K.«usState».str h
    else TaxKernel.K.«usState».str g.raw
  if st != "MD" then [] else
  let srcObj := if TaxKernel.K.«benefitRatio».has c || TaxKernel.K.«benefitRatioBp».has c then c
    else if TaxKernel.K.«benefitRatio».has h || TaxKernel.K.«benefitRatioBp».has h then h
    else g.raw
  let brOpt : Option Int :=
    if TaxKernel.K.«benefitRatioBp».has srcObj then some (pos (TaxKernel.K.«benefitRatioBp».int srcObj))
    else match srcObj.getObjVal? TaxKernel.K.«benefitRatio».name with
      | .ok v => jsonTo10k v
      | .error _ => none
  match brOpt with
  | none => []
  | some br10k =>
    let rawWages :=
      if TaxKernel.K.«uiTaxableWages».has srcObj then pos (TaxKernel.K.«uiTaxableWages».int srcObj)
      else if TaxKernel.K.«wages».has srcObj then pos (TaxKernel.K.«wages».int srcObj)
      else pos g.household.gross
    let wages := min rawWages 8500
    let tableBp := mdUiTableABp br10k
    let adjBp := pos (tableBp - 15)
    let uiTax := divR .halfUp (wages * adjBp) 10000
    let adminFee := divR .halfUp (wages * 15) 10000
    [flatCharge .sscEmployer "Maryland employer unemployment insurance contribution" uiTax (level := .state) (base := wages)
       (statute := s!"Md. Code, Lab. & Empl. §§ 8-612(a)(1)-(2),(d)(1), 8-605.1(b)(2)(i) (TY 2026 Table A rate {tableBp} bp less 15 bp admin reduction = {adjBp} bp on taxable wages {wages} capped at $8,500); 2026"),
     flatCharge .sscEmployer "Maryland employer unemployment insurance administrative fee" adminFee (level := .state) (base := wages)
       (statute := s!"Md. Code, Lab. & Empl. § 8-605.1(b)(1)(i) (TY 2026 UI administrative fee 0.15% on taxable wages {wages} capped at $8,500); 2026")]

def mdUi2026Family : Family :=
  { name := "2210 Maryland employer unemployment insurance (TY 2026; Lab. & Empl. §§ 8-612, 8-605.1)",
    covers := [],
    run := fun _ g _ => mdUi2026Charges g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mdUiTableABp 0 == 30
#guard mdUiTableABp 200 == 270
#guard mdUiTableABp 650 == 750
#guard mdEstateCreditMills 6000000 5000000 == 160000000

def families : List Family := [family, ptetFamily, mdPropertyFamily, mdMotorFuelIndexFamily, mdStatePropertyFamily, mdLocalRecordationFamily, mdEstateInheritance2026Family, mdWithholding2026Family, mdUi2026Family]

-- hand figures: Baltimore City single wages 60,000 (2025): TI 53,450, tax 1,710
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard mulR 53450 320 == 1710
#guard alertRateBp 2026 "Kent" == some 330
#guard alertRateBp 2025 "Allegany" == some 303
end UsGlobal.MdCountyTaxes
