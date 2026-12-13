import UsGlobal.Pit
import UsGlobal.Y2026.Pit.Compare.Us
import UsGlobal.IncomePaymentFacts
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.ChargeIds

/-!
# United States: state personal income taxes of Illinois (and, later, OH MI IN NC GA VA MD AZ)

Kept apart from `UsGlobal.States` so the state builders do not edit one file; `States.statePit` dispatches here.
Every amount is read from the statute named beside it, for tax years 2025 and 2026 only.

Illinois (35 ILCS 5), household keys (all optional):
| key | provision |
|---|---|
| `taxExemptInterest`, `nonIlMuniInterest`, `municipalBondInterestOutOfState` | 203(a)(2)(A): interest excluded from federal AGI is added |
| `bonusDepreciationAdj` (168(k) bonus deduction taken), `ilBonusDepreciationSubtraction` ("x" of (Z)) | 203(a)(2)(D-15), (Z) |
| adults[] `pension`, `iraDistributions`, `rothConversion`, household `retirementIncome`; adults[] `socialSecurity` | 203(a)(2)(F), (W), (L): subtracted as included in federal AGI |
| `usTreasuryInterest` (the part of `interest` paid on U.S. obligations) | 203(a)(2)(N) |
| `militaryPay` (household or adults[]; the part of wages paid as a member of the Armed Forces or National Guard) | 203(a)(2)(E) |
| `il529Contribution` (household or adults[]), `ilAbleContribution` | 203(a)(2)(Y) ($10,000 a taxpayer), (HH) ($10,000) |
| adults[] `blind`, household `blind` (one filer), `claimedAsDependent` | 204(b), (c), (d), (g) |
| `resident` = false with `ilSourceIncome` (or `ilSourceWages`) | 204(a), 212(a), Article 3 (base income allocable to Illinois) |
| `propertyTaxPaid` (principal residence in Illinois) | 208 |
| `k12Expenses`, `k12Pupils` (default 1) | 201(m) |
| `ilTeacherSupplies` (paid by a teacher of at least 900 hours) | 225 |
| `volunteerEmergencyWorker` (household: one person; or adults[]) | 234 |
-/

namespace UsGlobal.StatePitB
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def hr (g : CanonGlobal) : Json := g.household.raw

/-- Set one key of a JSON object (any other value is returned unchanged). -/
def setKey (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj _ => j.setObjVal! k v
  | _ => j

/-- Apply `f` to the line and to its `household` object. A global/2.0 line holds the adults under `household`, and the
federal parser reads a top-level key only where the household lacks it, so both are changed (usb2c 30 Nov 2026: the
helpers below edited the top of the line only and changed nothing on a real line). -/
def onLine (f : Json → Json) (j : Json) : Json :=
  let j := f j
  match j.getObjVal? TaxKernel.K.«household».name with
  | .ok hh@(.obj _) => setKey j "household" (f hh)
  | _ => j

/-- Map the `adults` array of one object, when it has one. -/
def mapAdults (f : Json → Json) (o : Json) : Json :=
  match o.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr a) => setKey o "adults" (Json.arr (a.map f))
  | _ => o

/-- The input line with the retirement and social security amounts set to zero (each adult and the household). -/
def zeroRetirement (j : Json) : Json :=
  onLine (fun o =>
    let o := mapAdults (fun a =>
      ["pension", "socialSecurity", "iraDistributions", "rothConversion", "inheritedIraDistribution"].foldl
        (fun a k => if (a.getObjVal? k).toOption.isSome then setKey a k (toJson (0 : Nat)) else a) a) o
    if (o.getObjVal? TaxKernel.K.«retirementIncome».name).toOption.isSome then setKey o "retirementIncome" (toJson (0 : Nat)) else o) j

/-- Ages moved into 25-64 for a return with no qualifying child (35 ILCS 5/212 (b-5), (b-10)). -/
def eitcAges (j : Json) : Json :=
  onLine (mapAdults fun a =>
    let age := TaxKernel.K.«age».int a 40
    if 18 ≤ age && age < 25 then setKey a "age" (toJson (25 : Nat))
    else if 65 ≤ age then setKey a "age" (toJson (64 : Nat)) else a) j

/-- Federal AGI and EITC of the matching year's Form 1040 model, with the routed extra incomes (as Georgia). -/
def fedAgiEitc? (g : CanonGlobal) (raw : Json) : Option (Int × Int) :=
  let a := routedAdd g
  if g.year == 2026 then
    match Compare26.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      let r := Compare26.Us.compute c
      some (r.agi, r.eitc)
  else if g.year == 2025 then
    match Compare.parseCanon raw with
    | .error _ => none
    | .ok c =>
      let c := { c with
        interest := c.interest + a.interest
        dividends := c.dividends + a.dividends
        capitalGains := c.capitalGains + a.capitalGains
        rentalIncome := c.rentalIncome + a.rentalIncome }
      let r := Compare.Us.compute c
      some (r.agi, r.eitc)
  else none

/-- Sum of a key over the household and its adults. -/
def hhAdultSum (h : Json) (k : String) : Int :=
  pos (intField h k) + isum ((arr (h.getObjValD TaxKernel.K.«adults».name)).map (fun a => pos (intField a k)))

/-- A nonresident line: `resident` false or `nonresident` true on the household, or `resident` / `taxResident`
false on the first adult. -/
def nonresidentAny (h : Json) : Bool :=
  let a := (arr (h.getObjValD TaxKernel.K.«adults».name)).head?.getD Json.null
  (h.getObjValD TaxKernel.K.«resident».name) == Json.bool false || TaxKernel.K.«nonresident».bool h
    || (a.getObjValD TaxKernel.K.«resident».name) == Json.bool false || (a.getObjValD TaxKernel.K.«taxResident».name) == Json.bool false

/-- A part-year line: an adult carries `arrivalDate` or `departureDate` (a change of residence in the year) and
the line is not read as nonresident. -/
def partYearAny (h : Json) : Bool :=
  !nonresidentAny h && (arr (h.getObjValD TaxKernel.K.«adults».name)).any (fun a =>
    (a.getObjVal? TaxKernel.K.«arrivalDate».name).toOption.isSome || (a.getObjVal? TaxKernel.K.«departureDate».name).toOption.isSome)

/-- Grade C note for a part-year line where the state's part-year allocation is not modelled. -/
def partYearNoteFor (h : Json) (state : String) (keys : String) : List String :=
  if partYearAny h then
    [s!"1100 grade C: {state} part-year resident (arrivalDate / departureDate): the part-year allocation (income while resident plus {state}-source income while nonresident) is not modelled; the tax is computed as for a full-year resident on all the income ({keys} not read for a part-year line)"]
  else []

/-- Whether the line carries any of the given source keys. -/
def anyKey (h : Json) (ks : List String) : Bool := ks.any (fun k => (h.getObjVal? k).toOption.isSome)

/-- The state-source amount of a nonresident: the given source keys when present, otherwise the wages and
self-employment income (input assumption: the work is done in the state; investment income is not state source). -/
def srcOrWages (h : Json) (ks : List String) (wagesSe : Int) : Int :=
  if anyKey h ks then isum (ks.map (fun k => pos (intField h k))) else pos wagesSe

/-! ## Illinois -/

/-- 35 ILCS 5/204 (b) (7), (d-5): $2,050 plus the cost-of-living adjustment, $2,050 times the rise of the CPI-U
(average of the 12 months to August 31) of the preceding calendar year over 2011, rounded down to a multiple of $25.
CPI-U (BLS, 1982-84 = 100): Sep 2010-Aug 2011 average 222.433; Sep 2023-Aug 2024 310.955 (+39.80 %, adjustment
$815.8 -> $800): $2,850 for 2025; Sep 2024-Aug 2025 319.205 (+43.51 %, $891.9 -> $875): $2,925 for 2026. -/
def ilBasicAmount (y : Nat) : Int := if y == 2026 then 2925 else 2850

/-- 35 ILCS 5/204 (g), 208, 201 (m): no exemption or credit above $500,000 (spouses filing jointly) or $250,000. -/
def ilAgiCap (married : Bool) : Int := if married then 500000 else 250000

structure IlResult where
  agi : Int
  base : Int
  allocable : Int
  exemption : Int
  net : Int
  tax : Int
  nonref : Int
  eic : Int
  ctc : Int
  ptetCr : Int
  deriving Inhabited

def ilCompute (g : CanonGlobal) : Option IlResult := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  let (agi, eitc) ← fedAgiEitc? g g.raw
  let (agiNoRet, _) ← fedAgiEitc? g (zeroRetirement g.raw)
  let married := g.household.married
  -- 35 ILCS 5/502(c)(1)(B)-(C), (3) & 5/204(g) (2026): married individuals filing separate IL returns
  -- (mandatory if filing separate federal return, elective if joint federal) are treated as single
  -- taxpayers: 1 filer and $250,000 AGI cap ("all other taxpayers") instead of $500,000 MFJ cap.
  let mfs26 := y == 2026 && married && (TaxKernel.K.«filingSeparately».bool h || (TaxKernel.K.«filingStatus».str h).toLower == "mfs")
  let effMarried := if mfs26 then false else married
  let filers := if effMarried then g.household.adults.take 2 else g.household.adults.take 1
  let adultsJ := arr (h.getObjValD TaxKernel.K.«adults».name)
  let filersJ := if effMarried then adultsJ.take 2 else adultsJ.take 1
  -- 203 (a) (2) (A), (D-15): additions
  let additions := pos (TaxKernel.K.«taxExemptInterest».int h) + pos (TaxKernel.K.«nonIlMuniInterest».int h)
    + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h) + pos (TaxKernel.K.«bonusDepreciationAdj».int h)
  -- (F), (W), (L): retirement distributions, Roth conversions and social security included in federal AGI
  let retSs := pos (agi - agiNoRet)
  -- (N): U.S. obligation interest, as part of the interest in federal AGI
  let usOblig := min (pos (TaxKernel.K.«usTreasuryInterest».int h)) (pos g.household.interest + (routedAdd g).interest)
  -- (E): Armed Forces and National Guard pay, as part of the wages in federal AGI
  let wages := isum (g.household.adults.map (·.wages))
  let military := min (hhAdultSum h "militaryPay") (pos wages)
  -- (Y): $10,000 a taxpayer (each spouse of a joint return is a taxpayer; a separate return is one taxpayer's)
  let nTaxpayers : Int := if mfs26 || (married && TaxKernel.K.«filingSeparately».bool h) then 1 else filers.length
  let c529 := min (hhAdultSum h "il529Contribution") (10000 * nTaxpayers)
  -- (HH): "a maximum of $10,000" to an Illinois ABLE account, years 2018-2027
  let able := min (pos (TaxKernel.K.«ilAbleContribution».int h)) 10000
  let zSub := pos (TaxKernel.K.«ilBonusDepreciationSubtraction».int h)
  let base := agi + additions - retSs - usOblig - military - c529 - able - zSub
  -- 204 (a), Article 3: a nonresident's base income allocable to Illinois
  let nonres := nonresidentAny h
  -- 301 (b): a part-year resident's items while resident plus Article 3 items while nonresident, given as
  -- ilSourceIncome / ilSourceWages; 204 (a) and 212 the same share (credits of 208 and 201 (m) kept as for a resident)
  let pyIl := partYearAny h && anyKey h [TaxKernel.K.«ilSourceIncome».name, TaxKernel.K.«ilSourceWages».name]
  let alloc := nonres || pyIl
  -- 35 ILCS 5/302(b), 5/701(b); 86 Ill. Adm. Code §§ 100.7010, 100.7090; IDOR Form IL-W-5-NR (2026):
  -- under reciprocal agreements with IA, KY, MI, and WI, wages paid in IL to residents of those states
  -- are exempt from IL income tax; non-wage IL-source income (e.g. self-employment, ilSourceIncome) remains taxable.
  let recipState :=
    let rs := TaxKernel.K.«residentState».str h
    if rs != "" then rs else TaxKernel.K.«homeState».str h
  let ilRecipStates : List String := ["IA", "KY", "MI", "WI"]
  let recipNonres26 := y == 2026 && nonres && ilRecipStates.contains recipState
  let src :=
    if recipNonres26 then
      srcOrWages h ["ilSourceIncome"] (hhAdultSum h "selfEmployment")
    else
      srcOrWages h ["ilSourceIncome", "ilSourceWages"] (wages + hhAdultSum h "selfEmployment")
  let allocable := if alloc then min src (pos base) else base
  -- 204 (b), (c): basic amount for the taxpayer and each further exemption under IRC 151 (spouse, dependents)
  let basic := ilBasicAmount y
  let dependentFiler := TaxKernel.K.«claimedAsDependent».bool h
  let nEx : Int := filers.length + g.household.children.length
  let basicPart := if dependentFiler && base > basic then basic * (nEx - 1) else basic * nEx
  -- 204 (d): $1,000 for each filer 65 or older, $1,000 for each blind filer
  let nAged : Int := (filers.filter (fun a => a.age ≥ 65)).length
  let nBlind : Int := (filersJ.filter (fun a => TaxKernel.K.«blind».bool a)).length
    + (if filersJ.all (fun a => !TaxKernel.K.«blind».bool a) && TaxKernel.K.«blind».bool h then 1 else 0)
  let fullEx := if agi > ilAgiCap effMarried then 0 else basicPart + 1000 * (nAged + nBlind)
  let exemption := if alloc then (if base ≤ 0 then 0 else (fullEx * allocable) / base) else fullEx
  let net := pos (allocable - exemption)
  -- 201 (b) (5.4): 4.95 %
  let tax := divR .down (net * 495) BP
  -- nonrefundable credits: 208 (5 % of residence property tax), 201 (m), 225, 234
  let capOk := agi ≤ ilAgiCap effMarried
  let propCr := if capOk && !nonres then divR .down (pos (TaxKernel.K.«propertyTaxPaid».int h) * 5) 100 else 0
  let pupils := max 1 (TaxKernel.K.«k12Pupils».int h 1)
  let k12 := if capOk && !nonres then min 750 (divR .down (pos (pos (TaxKernel.K.«k12Expenses».int h) - 250 * pupils) * 25) 100) else 0
  let teacher := min 500 (hhAdultSum h "ilTeacherSupplies")
  let nVol : Int := (adultsJ.filter (fun a => TaxKernel.K.«volunteerEmergencyWorker».bool a)).length
    + (if adultsJ.all (fun a => !TaxKernel.K.«volunteerEmergencyWorker».bool a) && TaxKernel.K.«volunteerEmergencyWorker».bool h then 1 else 0)
  let vol := 500 * nVol
  let nonref := min tax (propCr + k12 + teacher + vol)
  -- 212: 20 % of the federal EITC, refundable; (b-5), (b-10): no age requirement for ages 18-24 and 65+
  let noKids := g.household.children.isEmpty
  let eitcAgeFree ← if noKids then (fedAgiEitc? g (eitcAges g.raw)).map (·.2) else some eitc
  let eic0 := divR .down (eitcAgeFree * 20) 100
  let eic := if alloc then (if base ≤ 0 then 0 else (eic0 * allocable) / base) else eic0
  -- 244: 40 % of the 212 credit (2025 on) with a qualifying child under 12 at year end, refundable
  let ctc := if g.household.children.any (fun c => c.age < 12) then divR .down (eic * 40) 100 else 0
  -- 35 ILCS 5/201(p)(1), (4) (ilga.gov via an archived copy 2025-04-21, through P.A. 103-605; tax years beginning prior to
  -- Jan 1, 2026 -> year 2025): "an amount equal to 4.95% times the partner or shareholder's distributive share of the
  -- net income of the electing partnership or Subchapter S corporation, but not to exceed the partner's or
  -- shareholder's share of the tax imposed under paragraph (1) which is actually paid"; excess treated as an
  -- overpayment (refundable) under Section 909.
  let ptetDirect := pos (TaxKernel.K.«ptetCredit».int h) + pos (TaxKernel.K.«ilPtetCredit».int h)
  let ptetCr := if y == 2025 then
    (if ptetDirect > 0 then ptetDirect else divR .down (pos (TaxKernel.K.«ilPtetDistributiveShare».int h) * 495) BP)
    else 0
  pure { agi, base, allocable, exemption, net, tax, nonref, eic, ctc, ptetCr }

def ilCharges (g : CanonGlobal) : List Charge :=
  match ilCompute g with
  | none => []
  | some r =>
    let ptetNote := if r.ptetCr > 0 then s!", 201 (p) (4) (refundable PTET credit {r.ptetCr})" else ""
    [charge .pit "Illinois income tax" (chargeId := some (UsGlobal.ChargeIds.statePit .IL)) r.allocable (fun _ => r.net) (fun _ => r.tax)
      (credit := r.nonref + r.eic + r.ctc + r.ptetCr) (refundable := true) (level := .state)
      (statute := s!"35 ILCS 5/201 (b) (5.4) (4.95 %), 203 (a) (federal AGI {r.agi}; additions (A), (D-15); subtractions (E), (F), (L), (N), (W), (Y), (Z), (HH)), 204 (b), (c), (d), (g) (basic amount {ilBasicAmount g.year} a person and dependent, $1,000 aged / blind, none above $250,000/$500,000 AGI; exemption {r.exemption}), Article 3 (nonresident allocation), 208, 201 (m), 225, 234 (nonrefundable {r.nonref}), 212 (20 % of the federal EITC, ages 18-24 and 65+ included: {r.eic}), 244 (40 % of it with a child under 12: {r.ctc}){ptetNote}; tax years 2025, 2026")]

def ilNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "IL" then [] else
  (if anyKey h [TaxKernel.K.«ilSourceIncome».name, TaxKernel.K.«ilSourceWages».name] then [] else partYearNoteFor h "Illinois" "ilSourceIncome") ++
  (if nonresidentAny h && !anyKey h [TaxKernel.K.«ilSourceIncome».name, TaxKernel.K.«ilSourceWages».name] then
    ["1100 grade C: Illinois nonresident with no ilSourceIncome / ilSourceWages: wages and self-employment income read as allocable to Illinois (35 ILCS 5/302, 304 not checked against the place of work)"] else []) ++
  (if g.year != 2025 && g.year != 2026 then ["1100 grade C: Illinois income tax is read only for 2025 and 2026"] else []) ++
  (if g.year != 2026 && g.household.married && TaxKernel.K.«filingSeparately».bool h then
    ["1100 grade C: Illinois separate returns of spouses (35 ILCS 5/502 (c)) are not modelled: the federal model files married couples jointly; the 203 (a) (2) (Y) cap is one taxpayer's $10,000"] else []) ++
  (if g.household.adults.length == 2 && !g.household.married then
    ["1100 grade C: two unmarried adults: Illinois 204 (g), 208 and 201 (m) AGI limits are tested on the household's combined federal AGI, not each return's"] else []) ++
  (if g.year != 2026 && (h.getObjValD TaxKernel.K.«entityType».name) == Json.str "trust" then
    ["1100 grade C: Illinois trust and estate income tax and replacement tax (201 (b) (5.4), (c), (d)) are not modelled for a household line"] else []) ++
  (if (TaxKernel.K.«otherStateTaxPaid».int h) > 0 then
    ["1100 grade C: Illinois credit for tax paid to other states (601 (b) (3)) is not modelled"] else [])

/-! ## Ohio (R.C. Chapter 5747), tax year 2025

Household keys: adults[] `selfEmployment` is business income (R.C. 5747.01 (B)) net of its federal adjustments;
`nonOhMuniBondInterest` (5747.01 (A) (1) addition); adults[] `socialSecurity` (included part subtracted, (A) (5));
adults[] `pension`, `iraDistributions`, household `retirementIncome` (5747.055 retirement income). -/

/-- The given adult keys set to zero in one object's `adults` (callers on a global/2.0 line use
`UsGlobal.StatePitB2.zeroKeys`, which applies it to the line's `household`). -/
def zeroAdultKeys (keys : List String) (j : Json) : Json :=
  let adults := (arr (j.getObjValD TaxKernel.K.«adults».name)).map fun a =>
    keys.foldl (fun a k => if (a.getObjVal? k).toOption.isSome then setKey a k (toJson (0 : Nat)) else a) a
  setKey j "adults" (Json.arr adults.toArray)

/-- R.C. 5747.025 (A), (C): 2025 amounts as indexed (Ohio IT 1040 2025 instructions, p. 17: $2,400, $2,150,
$1,900; $0 at MAGI $750,000 or more). The 2026 indexed amounts are not read: 2026 is not priced. -/
def ohExemption2025 (magi : Int) : Int :=
  if magi ≥ 750000 then 0 else if magi ≤ 40000 then 2400 else if magi ≤ 80000 then 2150 else 1900

/-- R.C. 5747.02 (A) (3) (b), 2025, in 1/100000 dollar: nothing up to $26,050; $342.00 plus 2.75 % over $26,050
to $100,000; $2,394.32 plus 3.125 % over $100,000. -/
def ohNonbusiness2025 (b : Int) : Int :=
  if b ≤ 26050 then 0
  else if b ≤ 100000 then 34200000 + 2750 * (b - 26050)
  else 239432000 + 3125 * (b - 100000)

/-- R.C. 5747.055 (B): credit by retirement income received. -/
def ohRetirementCredit (r : Int) : Int :=
  if r ≤ 500 then 0 else if r ≤ 1500 then 25 else if r ≤ 3000 then 50 else if r ≤ 5000 then 80
  else if r ≤ 8000 then 130 else 200

structure OhResult where
  agi : Int
  ohAgi : Int
  magi : Int
  exemption : Int
  nonbusBase : Int
  tbi : Int
  tax : Int
  credits : Int
  deriving Inhabited

def ohCompute (g : CanonGlobal) : Option OhResult := do
  let h := hr g
  guard (g.year == 2025)
  let (agi, eitc) ← fedAgiEitc? g g.raw
  let (agiNoSs, _) ← fedAgiEitc? g (zeroAdultKeys ["socialSecurity"] g.raw)
  let (agiNoSsSe, _) ← fedAgiEitc? g (zeroAdultKeys ["socialSecurity", "selfEmployment"] g.raw)
  let married := g.household.married
  let filers := if married then g.household.adults.take 2 else g.household.adults.take 1
  -- 5747.01 (A) (1) addition; (A) (5) social security included in federal AGI
  let ssIncl := pos (agi - agiNoSs)
  let business := pos (agiNoSs - agiNoSsSe)
  -- (A) (28): business income deduction, $250,000 (single or joint return)
  let bid := min business 250000
  let ohAgi := agi + pos (TaxKernel.K.«nonOhMuniBondInterest».int h) - ssIncl - bid
  let magi := ohAgi + bid
  -- 5747.025: taxpayer, spouse, each dependent; a filer claimable by another has none
  let nEx : Int := filers.length + g.household.children.length - (if TaxKernel.K.«claimedAsDependent».bool h then 1 else 0)
  let exemption := ohExemption2025 magi * nEx
  let tbi := business - bid
  let nonbus := ohAgi - tbi
  -- 5747.02 (A) (4) (b): exemptions above nonbusiness income reduce taxable business income
  let nbBase := pos (nonbus - exemption)
  let tbiTaxed := pos (tbi - pos (exemption - nonbus))
  let taxFine := ohNonbusiness2025 nbBase + 3000 * tbiTaxed
  let tax := divR .halfUp taxFine 100000
  let magiLessEx := magi - exemption
  -- 5747.055 (B), (F): retirement income credit; $50 senior citizen credit (a filer 65 or older)
  let retInc := isum (g.household.adults.map (·.pension)) + pos (TaxKernel.K.«retirementIncome».int h)
    + isum ((arr (h.getObjValD TaxKernel.K.«adults».name)).map (fun a => pos (TaxKernel.K.«iraDistributions».int a)))
  let small := magiLessEx < 100000
  let retCr := if small then ohRetirementCredit retInc else 0
  let senior := if small && filers.any (fun a => a.age ≥ 65) then 50 else 0
  -- 5747.022: $20 an exemption when MAGI less exemptions is under $30,000
  let exCr := if magiLessEx < 30000 then 20 * nEx else 0
  let before := min tax (retCr + senior + exCr)
  -- 5747.05 (E): joint return, each spouse at least $500 of non-investment income; 20/15/10/5 %, at most $650
  let earnedOk (a : Adult) : Bool := a.wages + a.selfEmployment + a.pension ≥ 500
  let jfcPct : Int := if magiLessEx ≤ 25000 then 20 else if magiLessEx ≤ 50000 then 15 else if magiLessEx ≤ 75000 then 10 else 5
  let jfc := if married && filers.length == 2 && filers.all earnedOk && magi < 750000
    then min 650 (divR .halfUp ((tax - before) * jfcPct) 100) else 0
  let afterJfc := min (tax - before) jfc
  -- 5747.71 (Ohio IT 1040 2025 instructions, Line 13): nonrefundable, 30 % of the federal EIC
  let eic := min (tax - before - afterJfc) (divR .halfUp (eitc * 30) 100)
  pure { agi, ohAgi, magi, exemption, nonbusBase := nbBase, tbi := tbiTaxed, tax,
         credits := before + afterJfc + pos eic }

def ohCharges (g : CanonGlobal) : List Charge :=
  match ohCompute g with
  | none => []
  | some r =>
    [charge .pit "Ohio income tax" r.ohAgi (fun _ => r.nonbusBase + r.tbi) (fun _ => r.tax)
      (credit := r.credits) (level := .state)
      (statute := s!"R.C. 5747.01 (A) (1), (5), (28) (federal AGI {r.agi}; business income deduction $250,000; Ohio AGI {r.ohAgi}, MAGI {r.magi}), 5747.025 (exemptions {r.exemption}; 2025 indexed $2,400/$2,150/$1,900), 5747.02 (A) (3) (b) (none to $26,050; $342 + 2.75 %; $2,394.32 + 3.125 % over $100,000), (A) (4) (3 % on taxable business income {r.tbi}), nonrefundable credits 5747.055 (B), (F), 5747.022, 5747.05 (E), 5747.71 (30 % of federal EIC): {r.credits}; tax year 2025")]

def ohNotes (g : CanonGlobal) : List String :=
  if TaxKernel.K.«usState».str (hr g) != "OH" then [] else
  if g.year == 2026 then ["1100 grade C: Ohio 2026 income tax unresolved: R.C. 5747.02 (A) (3) (c) ($332 + 2.75 % over $26,050) is read, but the 2026 personal exemption amounts indexed under 5747.025 (C) are not; no 2025 amount is carried"]
  else if g.year != 2025 then ["1100 grade C: Ohio income tax is read only for 2025"]
  else ["1100 grade C: Ohio income tax omits the nonresident and resident credits (5747.05 (A), (B)), lump-sum credits, child care, 529/medical/military/uniformed-retirement deductions and business income other than adults[].selfEmployment"]

end UsGlobal.StatePitB
