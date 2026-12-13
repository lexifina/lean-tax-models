import UsGlobal.StatePitUsb2b
import TaxKernel.Keys
import TaxKernel.KeyRead
import UsGlobal.ChargeIds

/-!
# United States: state personal income taxes of Georgia (and, later, MI VA AZ IN MD)

Builder usb2c, 30 Nov 2026. Kept apart from `UsGlobal.States`; `States.statePit` dispatches here. Every amount is read
from the provision named beside it, for tax years 2025 and 2026 only.

Georgia (O.C.G.A. Title 48, Chapter 7; text of the Official Code as at 2025-12-31 in the global-law Georgia corpus;
H.B. 463 (2026) from gov.georgia.gov). Household keys (all optional; amounts are parts of federal AGI unless said
otherwise):
| key | provision |
|---|---|
| `itemizedDeductions` (federal Schedule A total; else the federal model's own), `saltDeducted` or `stateIncomeTaxDeducted` + `realEstateTax` / `propertyTaxPaid` (its IRC 164 part) | 48-7-27 (a) (1) (A), (b) (3) |
| `unbornDependents` | 48-7-26 (a), (b) |
| adults[] `permanentlyDisabled` (household `permanentlyDisabled`: the first adult) | 48-7-27 (a) (5) (D) (ii) |
| adults[] `militaryRetirement` / `militaryPension` (part of pension; household keys: the first adult) | 48-7-27 (a) (5) (E), (5.1) |
| adults[] `socialSecurity` | 48-7-27 (a) (7) |
| `ga529Contribution` (household or adults[]), `ga529Beneficiaries` (default 1) | 48-7-27 (a) (11.1) |
| `hdhpPremium` (IRC 223 plan premium not deducted federally) | 48-7-27 (a) (13.1) |
| `nonGaMuniInterest`, `municipalBondInterestOutOfState` (not in federal AGI) | 48-7-27 (b) (1) (A) |
| `usBondInterest`, `usTreasuryInterest` (part of interest) | 48-7-27 (b) (2) |
| `gaNolCarryforward` (Georgia NOL of 2018 on), `gaNolCarryforwardPre2018` | 48-7-27 (b) (14), 48-7-21 (b) (10.1) (80 % of taxable net income) |
| `resident` = false or `nonresident` with `gaSourceIncome` / `gaSourceWages` | 48-7-85, Form 500 Schedule 3 ratio |
| `otherStateTaxPaid` / `otherStateTax`, `otherStateIncome` | 48-7-28 |
| `childCareExpenses` | 48-7-29.10 (50 % of the federal IRC 21 credit) |
| `adoptedFosterChild` / `adoptedFosterChildren`, `fosterAdoptionYearsSinceFinal` (0 = year final) | 48-7-29.15 |
| `gaRuralHealthCareProfessional`, `gaRuralHealthMonths` (default 12) | 48-7-29.26 |
| children under 6 | 48-7-29.27 (2026 on) |
| `gaFilmCredit` | 48-7-40.26 (as declared) |
-/

namespace UsGlobal.StatePitB3
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB (arr hr hhAdultSum nonresidentAny anyKey srcOrWages partYearAny partYearNoteFor)
open UsGlobal.StatePitB2 (hasKey zeroKeys)

/-- The federal figures the states start from: the matching year's Form 1040 model with the routed extra incomes. -/
structure Fed where
  agi : Int
  eitc : Int
  regular : Int
  itemized : Int
  std : Int
  deriving Inhabited

def fed? (g : CanonGlobal) (raw : Json) : Option Fed :=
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
      some { agi := r.agi, eitc := r.eitc, regular := r.regular, itemized := r.itemized, std := r.std }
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
      some { agi := r.agi, eitc := r.eitc, regular := r.regular, itemized := r.itemized, std := r.std }
  else none

/-- A key of the n-th adult; a household-level key counts for the first adult. -/
def adultKey (h : Json) (i : Nat) (k : String) : Int :=
  let a := ((arr (h.getObjValD TaxKernel.K.«adults».name)).drop i).head?.getD Json.null
  pos (intField a k) + (if i == 0 then pos (intField h k) else 0)

def adultBool (h : Json) (i : Nat) (k : String) : Bool :=
  let a := ((arr (h.getObjValD TaxKernel.K.«adults».name)).drop i).head?.getD Json.null
  boolField a k || (i == 0 && boolField h k)

def nonresident (h : Json) : Bool := nonresidentAny h

/-- Wages and self-employment income of all adults (the default state-source amount of a nonresident). -/
def wagesSeAll (g : CanonGlobal) : Int := isum (g.household.adults.map (fun a => a.wages + a.selfEmployment))

/-! ## Georgia -/

/-- 48-7-20 (a.1) (1) (Code as at 2025-12-31): 5.19 % for 2025; H.B. 463 (2026) Section 2-1: 4.99 % for taxable years
beginning on or after 1 January 2026. -/
def gaRateBp (y : Nat) : Int := if y == 2026 then 499 else 519

/-- 48-7-27 (a) (1) (B): $24,000 joint, $12,000 otherwise; H.B. 463 Section 2-3: $30,000 / $15,000 from 2026. -/
def gaStandard (y : Nat) (married : Bool) : Int :=
  if y == 2026 then (if married then 30000 else 15000) else (if married then 24000 else 12000)

/-- 48-7-26 (b): $4,000 a dependent; H.B. 463 Section 2-2: $5,000 from 2026. -/
def gaDependentAmount (y : Nat) : Int := if y == 2026 then 5000 else 4000

/-- H.B. 463 Section 2-4, 48-7-27 (a) (16), (17) (2026-2028): up to $1,750 of qualified overtime and $1,750 of cash tips a
worker, on the proof keys the States module documents. -/
def gaProof (a : Json) (keys : List String) : Bool :=
  keys.all (fun k => match a.getObjVal? k with | .ok (.bool true) => true | _ => false)

def gaCompensationExclusion (g : CanonGlobal) : Int :=
  if g.year != 2026 then 0 else
  (arr ((hr g).getObjValD TaxKernel.K.«adults».name)).foldl (fun total a => total
    + (if gaProof a ["gaTipsCashDefinitionMet","gaTipsTreasuryOccupationEligible","gaTipsEmployerReportingComplete"]
        then min 1750 (pos (TaxKernel.K.«tips».int a)) else 0)
    + (if gaProof a ["gaOvertimeFullTimeHourlyEmployee","gaOvertimeSection225Qualified","gaOvertimeEmployerReportingComplete"]
        then min 1750 (pos (TaxKernel.K.«overtimePremium».int a)) else 0)) 0

structure GaR where
  agi : Int
  ss : Int
  retirement : Int
  military : Int
  adjusted : Int
  deduction : Int
  dependents : Int
  nol : Int
  taxable : Int
  tax : Int
  credits : Int
  deriving Inhabited

def gaCompute (g : CanonGlobal) : Option GaR := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  let f ← fed? g g.raw
  let fNoSs ← fed? g (zeroKeys ["socialSecurity"] g.raw)
  let agi := f.agi
  let married := g.household.married
  let adults := g.household.adults
  let nFilers : Nat := if married then min 2 adults.length else min 1 adults.length
  let filerIdx := List.range nFilers
  -- (a) (7): social security and tier 1 railroad retirement included in federal AGI
  let ss := pos (agi - fNoSs.agi)
  -- household investment income: equal shares of spouses filing jointly (each spouse's own income, (5) (B))
  let invest := pos (g.household.interest + g.household.dividends + g.household.capitalGains + g.household.rentalIncome
    + (routedAdd g).interest + (routedAdd g).dividends + (routedAdd g).capitalGains + (routedAdd g).rentalIncome)
  let share := fun (i : Nat) => if nFilers == 2 then (if i == 0 then invest - invest / 2 else invest / 2) else invest
  let adultAt := fun (i : Nat) => (adults.drop i).head?
  let earnedOf := fun (i : Nat) => ((adultAt i).map (fun a => pos (a.wages + a.selfEmployment))).getD 0
  let pensionOf := fun (i : Nat) => ((adultAt i).map (fun a => pos a.pension)).getD 0
    + (if i == 0 then pos (TaxKernel.K.«retirementIncome».int h) else 0)
  let ageOf := fun (i : Nat) => ((adultAt i).map (·.age)).getD 0
  -- (5.1): a person under 62: military retirement up to $17,500, and $17,500 more with Georgia earned income over $17,500
  let milOf := fun (i : Nat) => min (adultKey h i "militaryRetirement" + adultKey h i "militaryPension") (pensionOf i)
  let mil51 := fun (i : Nat) => if ageOf i < 62 then min (milOf i) (17500 + (if earnedOf i > 17500 then 17500 else 0)) else 0
  -- (5): $35,000 at 62-64 or permanently and totally disabled, $65,000 at 65 or more, of the person's retirement income:
  -- pensions and annuities (military retirement included), IRA distributions, interest, dividends, net rent, capital
  -- gains, royalties, and at most $5,000 of earned income
  let capOf := fun (i : Nat) =>
    if ageOf i ≥ 65 then (65000 : Int) else if ageOf i ≥ 62 || adultBool h i "permanentlyDisabled" then 35000 else 0
  let retOf := fun (i : Nat) => pos (pensionOf i - mil51 i) + adultKey h i "iraDistributions" + share i
    + adultKey h i "royalties" + min 5000 (earnedOf i)
  let retirement := isum (filerIdx.map (fun i => min (capOf i) (retOf i)))
  let military := isum (filerIdx.map mil51)
  -- (11.1): Georgia 529 savings trust, $4,000 a beneficiary ($8,000 joint)
  let c529 := min (hhAdultSum h "ga529Contribution") ((if married then 8000 else 4000) * max 1 (TaxKernel.K.«ga529Beneficiaries».int h 1))
  -- (13.1): high deductible health plan premiums not deducted federally
  let hdhp := pos (TaxKernel.K.«hdhpPremium».int h)
  -- (b) (1) (A): other states' obligations; (b) (2): U.S. obligations (part of interest)
  let addMuni := pos (TaxKernel.K.«nonGaMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
  let usOblig := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h))
    (pos (g.household.interest + (routedAdd g).interest))
  let comp := gaCompensationExclusion g
  let adjusted := agi + addMuni - ss - retirement - military - c529 - hdhp - usOblig - comp
  -- (a) (1): the larger of the standard deduction and the itemized deductions used for federal taxable income; (b) (3):
  -- the IRC 164 deduction above $10,000 is added back
  let fedItem := if TaxKernel.K.«itemizedDeductions».hasEntry h then pos (TaxKernel.K.«itemizedDeductions».int h) else f.itemized
  let usedFed := TaxKernel.K.«itemizedDeductions».hasEntry h || f.itemized > f.std
  let salt := if TaxKernel.K.«saltDeducted».hasEntry h then pos (TaxKernel.K.«saltDeducted».int h)
    else pos (TaxKernel.K.«stateIncomeTaxDeducted».int h) + pos (TaxKernel.K.«realEstateTax».int h) + pos (TaxKernel.K.«propertyTaxPaid».int h)
  let gaItem := if usedFed then pos (fedItem - pos (min salt fedItem - 10000)) else 0
  let deduction := max (gaStandard y married) gaItem
  -- 48-7-26 (a), (b): each dependent, an unborn child with a detectable heartbeat included
  let nDep : Int := g.household.children.length + pos (TaxKernel.K.«unbornDependents».int h)
  let depEx := gaDependentAmount y * nDep
  -- 48-7-85 and Form 500 Schedule 3: a nonresident's deductions and exemptions by Georgia income over total income
  let nonres := nonresident h
  let src := srcOrWages h ["gaSourceIncome", "gaSourceWages"] (wagesSeAll g)
  let gaIncome := if nonres then min src (pos adjusted) else adjusted
  let ratioNum := if nonres then gaIncome else 1
  let ratioDen := if nonres then max 1 (pos adjusted) else 1
  let dedTotal := divR .halfUp ((deduction + depEx) * ratioNum) ratioDen
  let before := pos (gaIncome - dedTotal)
  -- (b) (14), 48-7-21 (b) (10.1): Georgia NOL of 2018 on at most 80 % of taxable net income; earlier ones in full
  let nolNew := min (pos (TaxKernel.K.«gaNolCarryforward».int h)) (divR .down (before * 80) 100)
  let nolOld := min (pos (TaxKernel.K.«gaNolCarryforwardPre2018».int h)) (before - nolNew)
  let nol := nolNew + nolOld
  let taxable := pos (before - nol)
  let rate := gaRateBp y
  -- Form 500 line 16: rounded to the nearest dollar
  let tax := divR .halfUp (taxable * rate) BP
  -- nonrefundable credits, each at most the tax left
  let take := fun (rem c : Int) => min (pos rem) (pos c)
  -- 48-7-29.16: low income credit (federal AGI under $20,000), each exemption and each filer 65 or more
  let filers := if married then adults.take 2 else adults.take 1
  let nSen : Int := (filers.filter (fun a => a.age ≥ 65)).length
  let licEx : Int := (if married then 2 else 1) + nDep + nSen
  let licUnit : Int :=
    if TaxKernel.K.«claimedAsDependent».bool h || agi ≥ 20000 then 0
    else if agi < 6000 then 26 else if agi ≤ 7999 then 20 else if agi ≤ 9999 then 14 else if agi ≤ 14999 then 8 else 5
  let c1 := take tax (licEx * licUnit)
  -- 48-7-29.10: 50 % of the IRC 21 credit claimed and allowed (at most the federal regular tax)
  let kids13 := (g.household.children.filter (fun c => c.age < 13)).length
  let eh := earnedOf 0
  let es := if married then earnedOf 1 else 0
  let filing : TaxCode.Individual.Filing := if married then .mfj else if g.household.children.isEmpty then .single else .hoh
  let care := hhAdultSum h "childCareExpenses"
  let fedCdcc := if y == 2026 then TaxCode.Individual.D.cdcc2026 filing kids13 care 0 eh es agi
    else TaxCode.Individual.D.cdcc2025 filing kids13 care 0 eh es agi
  let c2 := take (tax - c1) (divR .down (min fedCdcc (pos f.regular) * 50) 100)
  -- 48-7-29.15: $6,000 a qualified foster child for five years from the adoption, then $2,000
  let nFoster : Int := if TaxKernel.K.«adoptedFosterChildren».hasEntry h then pos (TaxKernel.K.«adoptedFosterChildren».int h)
    else if TaxKernel.K.«adoptedFosterChild».bool h then 1 else 0
  let c3 := take (tax - c1 - c2) (nFoster * (if TaxKernel.K.«fosterAdoptionYearsSinceFinal».int h < 5 then 6000 else 2000))
  -- 48-7-29.26: rural health care professional, $5,000 a 12 months (repealed 31 December 2029)
  let c4 := take (tax - c1 - c2 - c3)
    (if TaxKernel.K.«gaRuralHealthCareProfessional».bool h then divR .down (5000 * min 12 (pos (TaxKernel.K.«gaRuralHealthMonths».int h 12))) 12 else 0)
  -- 48-7-29.27: 2026 on, $250 a qualifying child under 6; a nonresident's prorated by the Schedule 3 ratio
  let under6 : Int := (g.household.children.filter (fun c => c.age < 6)).length
  let ctc0 := if y ≥ 2026 then 250 * under6 else 0
  let c5 := take (tax - c1 - c2 - c3 - c4) (divR .down (ctc0 * ratioNum) ratioDen)
  -- 48-7-28: a resident's tax paid to another state on income there, at most the Georgia tax on a like amount of
  -- taxable income (the rate times that income)
  let otherTax := pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStateTax».int h)
  let otherInc := if TaxKernel.K.«otherStateIncome».hasEntry h then pos (TaxKernel.K.«otherStateIncome».int h) else taxable
  let c6 := if nonres then 0 else take (tax - c1 - c2 - c3 - c4 - c5) (min otherTax (divR .halfUp (min otherInc taxable * rate) BP))
  -- 48-7-40.26 film credit as declared
  let c7 := take (tax - c1 - c2 - c3 - c4 - c5 - c6) (TaxKernel.K.«gaFilmCredit».int h)
  pure { agi, ss, retirement, military, adjusted, deduction := dedTotal, dependents := depEx, nol, taxable, tax,
         credits := c1 + c2 + c3 + c4 + c5 + c6 + c7 }

def gaCharges (g : CanonGlobal) : List Charge :=
  match gaCompute g with
  | none => []
  | some r =>
    [charge .pit "Georgia income tax" r.adjusted (fun _ => r.taxable) (fun _ => r.tax)
      (credit := r.credits) (level := .state)
      (statute := s!"O.C.G.A. 48-7-27 (a) (federal AGI {r.agi}; social security (a) (7) {r.ss}; retirement exclusion (a) (5) $35,000/$65,000 a person {r.retirement}; military retirement (a) (5.1) {r.military}; (a) (11.1), (13.1), (b) (1), (2), H.B. 463 (a) (16), (17); Georgia income {r.adjusted}), (a) (1), (b) (3) and 48-7-26 (deductions and dependents {r.deduction}; Schedule 3 ratio for a nonresident), (b) (14) NOL {r.nol}, 48-7-20 (a.1) ({gaRateBp g.year} bp on {r.taxable}, rounded), credits 48-7-29.16, 29.10, 29.15, 29.26, 29.27, 48-7-28, 40.26: {r.credits}; tax years 2025, 2026")]

def gaNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "GA" || !(g.year == 2025 || g.year == 2026) then [] else
  partYearNoteFor h "Georgia" "gaSourceIncome" ++
  (if g.household.married && (TaxKernel.K.«filingSeparately».bool h || TaxKernel.K.«filingStatus».str h == "married_filing_separately") then
    ["1100 grade C: Georgia married filing separately is not modelled: the federal model files married couples jointly"] else []) ++
  (if (h.getObjValD TaxKernel.K.«entityType».name) == Json.str "trust" || (h.getObjValD TaxKernel.K.«entityType».name) == Json.str "estate" then
    ["1100 grade C: Georgia estates and trusts (48-7-26 (d), 48-7-22) are not modelled for a household line"] else []) ++
  (if nonresident h && !(TaxKernel.K.«gaSourceIncome».hasEntry h || TaxKernel.K.«gaSourceWages».hasEntry h) then
    ["1100 grade C: Georgia nonresident with no gaSourceIncome / gaSourceWages: wages and self-employment income read as Georgia income (Form 500 Schedule 3)"] else []) ++
  (if g.household.married && g.household.adults.length == 2 then
    ["1100 grade C: Georgia retirement exclusion (48-7-27 (a) (5) (B)) is per spouse; household interest, dividends, gains and rent are split equally between spouses and household retirementIncome is the first adult's"] else [])

/-! ## Michigan (Income Tax Act of 1967, MCL 206.1 et seq.), tax years 2025 and 2026

Text: MCL Chapter 206 as at 2026-02-07 in the global-law Michigan corpus (legislature.mi.gov and michigan.gov refuse
the build server). Amounts the Act indexes are worked out here by its own formula from BLS CPI-U (all urban consumers, the index
the Act names in 206.30 (12) (c) and 206.520 (16)), monthly series CUUR0000SA0 read from api.bls.gov on 30 Nov 2026;
the department's own annualised figures could not be read. Household keys (optional; parts of federal AGI unless said
otherwise): adults[] `birthYear` (else year - age); adults[] `publicPension` (part of pension: federal, Michigan or
Michigan local public system, (1) (f) (i)); `militaryRetirement` / `militaryPension` (part of pension), `militaryPay`
(part of wages), `railroadRetirement` ((1) (e)); `nonMiMuniInterest`, `municipalBondInterestOutOfState` ((1) (a));
`usBondInterest`, `usTreasuryInterest` ((1) (d)); `mi529Contribution` ((1) (t)), `miAbleContribution` ((1) (x));
adults[] `blind`, `deaf`, `permanentlyDisabled`, `disabledVeteran` ((3)); `stillbirths` ((2) (c)); `claimedAsDependent`
((4)); `resident` = false or `nonresident` with `miSourceIncome` / `miSourceWages` ((5), 206.51); homestead:
`propertyTaxPaid` (or `propertyTax`, `homesteadPropertyTax`), `rentPaid`, `homesteadTaxableValue`,
`healthInsurancePremiums`, `taxExemptInterest` (206.508-.522). -/

/-- MCL 206.51 (1) (b): 4.25 % (in basis points). The (c) reduction is a yearly determination of the state treasurer and
the fiscal agency directors, not a statutory amount; none is applied. -/
def miRateBp : Int := 425

/-- MCL 206.30 (2), (7): $3,700 x CPI-U (state fiscal year ending in the year before) / CPI-U (fiscal 2010-2011) +
$600, to the nearest $100. FY 2010-11 average 223.1367; FY 2023-24 311.5810 -> 5766.6 -> $5,800 (2025); FY 2024-25
319.9966 -> 5906.1 -> $5,900 (2026). -/
def miExemption (y : Nat) : Int := if y == 2026 then 5900 else 5800

/-- MCL 206.30 (3), (7): $1,800 (deaf, paraplegic, quadriplegic, hemiplegic, blind, totally and permanently disabled) and $250
(qualified disabled veteran) x CPI-U (fiscal year before) / CPI-U (fiscal 1998-99, 165.5), to the nearest $100:
$3,400 / $500 (2025), $3,500 / $500 (2026). -/
def miSpecialExemption (y : Nat) : Int := if y == 2026 then 3500 else 3400
def miVeteranExemption (_y : Nat) : Int := 500

/-- MCL 206.30 (1) (f) (iv): $42,240 single / $84,480 joint for 2007, raised each year from 2008 by the rise of the
CPI-U annual average of the year before (no rounding is set; a fall leaves it unchanged). From 2006 201.592 to 2024
313.689 (2009's fall skipped): $65,963 / $131,925 for 2025; 2026 with the 2025 average of the 11 months BLS published
(321.943; October 2025 was not collected): $67,698 / $135,397. -/
def miIvMax (y : Nat) (joint : Bool) : Int :=
  if y == 2026 then (if joint then 135397 else 67698) else (if joint then 131925 else 65963)

/-- MCL 206.30 (1) (p): $9,420 / $18,840 for 2007, indexed as (f) (iv): $14,710 / $29,421 (2025), $15,097 / $30,195
(2026). -/
def miPMax (y : Nat) (joint : Bool) : Int :=
  if y == 2026 then (if joint then 30195 else 15097) else (if joint then 29421 else 14710)

/-- MCL 206.520 (8), (15), (1): the preceding year's amount raised by the CPI-U rise of the calendar year before and
rounded to the nearest $100, from 2021: maximum credit $1,500 -> 1,900 (2025), 1,900 (2026: 1,949.99 on the 11-month
2025 average); total household resources start of the 10 % steps $51,000 -> 62,500 (2025), 64,100 (2026); taxable
value cap $135,000 -> 165,700 (2025), 170,100 (2026). -/
def miHomesteadMax (_y : Nat) : Int := 1900
def miThrMin (y : Nat) : Int := if y == 2026 then 64100 else 62500
def miTvCap (y : Nat) : Int := if y == 2026 then 170100 else 165700

structure MiR where
  agi : Int
  ss : Int
  retirement : Int
  taxable : Int
  exemptions : Int
  tax : Int
  eitc : Int
  homestead : Int
  ptetCredit : Int := 0
  option : String
  deriving Inhabited

/-- MCL 206.522 (1): the share of the excess of property tax over 3.2 % of total household resources. -/
def miHomesteadCredit (y : Nat) (senior special : Bool) (taxes thr : Int) : Int :=
  let excess := pos (taxes - divR .down (thr * 32) 1000)
  -- (1) (a) 60 %; (b) a senior: 96 % to 60 % in 4-point steps from $21,000 to $30,000
  let pct : Int := if !senior then 60 else
    if thr ≤ 22000 then 96 else if thr ≤ 30000 then 96 - 4 * ((thr - 22000 + 999) / 1000) else 60
  let general := divR .down (excess * pct) 100
  -- (1) (c): a senior with resources of $21,000 or less, or a disabled, deaf or blind claimant: the whole excess over
  -- 0 / 1 / 2 / 3 / 3.2 % of resources
  let cPct : Int := if thr ≤ 3000 then 0 else if thr ≤ 4000 then 10 else if thr ≤ 5000 then 20 else if thr ≤ 6000 then 30 else 32
  let cRule := if (senior && thr ≤ 21000) || special then pos (taxes - divR .down (thr * cPct) 1000) else 0
  let best := max general cRule
  -- 206.520 (8): less 10 % above the minimum and 10 % more for each $1,000 over it
  let cut : Int := if thr > miThrMin y then min 100 (10 + 10 * ((thr - miThrMin y) / 1000)) else 0
  min (miHomesteadMax y) (divR .down (best * (100 - cut)) 100)

def miCompute (g : CanonGlobal) : Option MiR := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  let f ← fed? g g.raw
  let fNoSs ← fed? g (zeroKeys ["socialSecurity"] g.raw)
  let agi := f.agi
  let married := g.household.married
  let adults := g.household.adults
  let nFilers : Nat := if married then min 2 adults.length else min 1 adults.length
  let idx := List.range nFilers
  let joint := nFilers == 2
  let adultAt := fun (i : Nat) => (adults.drop i).head?
  let ageOf := fun (i : Nat) => ((adultAt i).map (fun a => (a.age : Int))).getD 0
  let birthOf := fun (i : Nat) =>
    let a := ((arr (h.getObjValD TaxKernel.K.«adults».name)).drop i).head?.getD Json.null
    if TaxKernel.K.«birthYear».hasEntry a then TaxKernel.K.«birthYear».int a else (Int.ofNat y) - ageOf i
  -- (9) (f), (10) (e): on a joint return the older spouse's date of birth (and age) decides
  let older := (idx.foldl (fun (b : Option Nat) i => match b with
    | none => some i | some j => if birthOf i < birthOf j then some i else some j) none).getD 0
  let born := birthOf older
  let oldAge := ageOf older
  -- (1) (f) (iii): social security included in federal AGI
  let ss := pos (agi - fNoSs.agi)
  -- (1) (e): Armed Forces pay and retirement, railroad retirement
  let pensionOf := fun (i : Nat) => ((adultAt i).map (fun a => pos a.pension)).getD 0
    + (if i == 0 then pos (TaxKernel.K.«retirementIncome».int h) else 0)
  let wages := isum (adults.map (fun a => pos a.wages))
  let milRet := isum (idx.map (fun i => min (adultKey h i "militaryRetirement" + adultKey h i "militaryPension" + adultKey h i "railroadRetirement") (pensionOf i)))
  let milPay := min (hhAdultSum h "militaryPay") wages
  let eDed := milRet + milPay
  -- (8): retirement or pension benefits (IRA distributions only from 59 1/2)
  let retOf := fun (i : Nat) => pensionOf i + (if ageOf i ≥ 60 then adultKey h i "iraDistributions" else 0)
  let retAll := pos (isum (idx.map retOf) - milRet)
  let pub := min (isum (idx.map (fun i => adultKey h i "publicPension"))) retAll
  let priv := retAll - pub
  let ivMax := miIvMax y joint
  let invest := pos (g.household.interest + g.household.dividends + g.household.capitalGains
    + (routedAdd g).interest + (routedAdd g).dividends + (routedAdd g).capitalGains)
  -- additions (1) (a); subtractions (1) (d), (t), (x)
  let adds := pos (TaxKernel.K.«nonMiMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
  let usOblig := min (pos (TaxKernel.K.«usBondInterest».int h) + pos (TaxKernel.K.«usTreasuryInterest».int h)) (pos (g.household.interest + (routedAdd g).interest))
  let c529 := min (hhAdultSum h "mi529Contribution") (if joint then 10000 else 5000)
  let able := min (pos (TaxKernel.K.«miAbleContribution».int h)) (if joint then 10000 else 5000)
  let base := agi + adds - eDed - usOblig - c529 - able
  -- (2), (3), (4): exemptions
  let dependentFiler := TaxKernel.K.«claimedAsDependent».bool h
  let nEx : Int := (if dependentFiler then 0 else nFilers) + g.household.children.length + pos (TaxKernel.K.«stillbirths».int h)
  let adultsJ := arr (h.getObjValD TaxKernel.K.«adults».name)
  let nSpecial : Int := (adultsJ.filter (fun a => TaxKernel.K.«blind».bool a || TaxKernel.K.«deaf».bool a || TaxKernel.K.«permanentlyDisabled».bool a)).length
  let nVet : Int := (adultsJ.filter (fun a => TaxKernel.K.«disabledVeteran».bool a)).length
  let personalEx := miExemption y * nEx + (if dependentFiler then 1500 else 0)
  let specialEx := miSpecialExemption y * nSpecial + miVeteranExemption y * nVet
  -- retirement options (9) and (10); each gives (retirement deduction, social security deducted, personal exemption kept)
  let ssDed := ss
  let jointAmt : Int := if joint then 40000 else 20000
  let opts : List (String × Int × Bool × Bool) :=
    -- (9) (a): born before 1946: (f) (i) in full, (f) (iv) to the maximum less (i) and (e); (p) senior investment income
    (if born < 1946 then
      let r := pub + min priv (pos (ivMax - pub - eDed))
      [("(9) (a)", r + min invest (pos (miPMax y joint - r - eDed)), true, true)] else []) ++
    -- (9) (b): born 1946-1952: $20,000 / $40,000 of retirement benefits; from 67 against all income (not with (e))
    (if 1946 ≤ born && born ≤ 1952 then
      [("(9) (b)", if oldAge ≥ 67 then (if eDed > 0 then 0 else jointAmt) else min retAll jointAmt, true, true)] else []) ++
    -- (9) (e): born after 1952, from 67: $20,000 / $40,000 against all income; then no personal exemption, and before
    -- 2026 no social security deduction
    (if born > 1952 && oldAge ≥ 67 && eDed == 0 then [("(9) (e)", jointAmt, decide (y ≥ 2026), false)] else []) ++
    -- (10) (c): 2025, born 1946-1966: up to 75 % of the (f) (iv) maximum
    (if y == 2025 && 1946 ≤ born && born ≤ 1966 then [("(10) (c)", min retAll (divR .down (ivMax * 75) 100), true, true)] else []) ++
    -- (10) (d): 2026 on, (f) (i), (ii) and (iv) together up to the (f) (iv) maximum
    (if y ≥ 2026 then [("(10) (d)", min retAll ivMax, true, true)] else []) ++
    [("none", 0, true, true)]
  let evalOpt := fun (o : String × Int × Bool × Bool) =>
    let (_, r, ssOk, exOk) := o
    pos (base - r - (if ssOk then ssDed else 0) - (if exOk then personalEx else 0) - specialEx)
  let best := (opts.foldl (fun (b : Option (String × Int × Bool × Bool)) o => match b with
    | none => some o | some p => if evalOpt o < evalOpt p then some o else some p) none).getD ("none", 0, true, true)
  let (optName, retDed, ssOk, exOk) := best
  let taxable0 := evalOpt best
  -- (5), 206.51: a nonresident's Michigan income less the Michigan share of the exemptions
  let nonres := nonresident h
  -- 206.110 (1), (2) and 206.30 (5): a part-year resident's income while resident plus Michigan-source income while
  -- nonresident, given as miSourceIncome / miSourceWages; exemptions in the same share (homestead credit as for a resident)
  let pyMi := partYearAny h && anyKey h [TaxKernel.K.«miSourceIncome».name, TaxKernel.K.«miSourceWages».name]
  let src := srcOrWages h ["miSourceIncome", "miSourceWages"] (wagesSeAll g)
  let exAll := (if exOk then personalEx else 0) + specialEx
  let taxable := if (nonres || pyMi) && agi > 0 then pos (min src (pos agi) - divR .down (exAll * min src (pos agi)) agi) else taxable0
  let tax := divR .halfUp (taxable * miRateBp) BP
  -- 206.272 (1) (d): 30 % of the federal earned income credit, claimed by a "taxpayer" (206.26: a person subject to the
  -- tax) on a return filed under the act; a nonresident with no Michigan income is not subject to the tax
  let miIncome := if nonres && agi > 0 then min src (pos agi) else (if nonres then 0 else 1)
  let eitc := if nonres && miIncome ≤ 0 then 0 else divR .down (f.eitc * 30) 100
  -- 206.520, 206.522: homestead property tax credit (refundable, 206.520 (3)); resources are 206.510 income
  let taxes := pos (TaxKernel.K.«propertyTaxPaid».int h) + pos (TaxKernel.K.«propertyTax».int h) + pos (TaxKernel.K.«homesteadPropertyTax».int h)
    + divR .down (pos (TaxKernel.K.«rentPaid».int h) * 23) 100
  let ssTotal := hhAdultSum h "socialSecurity"
  let thr := pos (agi + pos (ssTotal - ss) + pos (TaxKernel.K.«taxExemptInterest».int h) - pos (TaxKernel.K.«healthInsurancePremiums».int h))
  let senior := idx.any (fun i => ageOf i ≥ 65)
  let special := nSpecial > 0
  let tvOk := !TaxKernel.K.«homesteadTaxableValue».hasEntry h || TaxKernel.K.«homesteadTaxableValue».int h ≤ miTvCap y
  let homestead := if nonres || taxes == 0 || !tvOk then 0 else miHomesteadCredit y senior special taxes thr
  -- MCL 206.254 (1), (4): refundable member credit for Michigan flow-through entity tax (PTET) paid on member's share
  let ptetCredit := pos (TaxKernel.K.«miPtetCredit».int h) + pos (TaxKernel.K.«ptetCredit».int h)
  pure { agi, ss := (if ssOk then ss else 0), retirement := retDed, taxable, exemptions := exAll, tax, eitc, homestead,
         ptetCredit, option := optName }

/-- MCL 206.36 (PA 2 of 2026, legislature.mi.gov), MCL 206.51(1)(b) (4.25% rate, 2025 & 2026),
MCL 206.16, 206.18, 206.110: Michigan fiduciary income tax on resident estates and trusts
(federal taxable income from Form 1041, which already reflects federal IRC s. 642(b) exemptions,
plus MCL 206.36(a)-(b) additions less U.S. obligation interest and fiduciary subtractions, at 4.25%;
grantor trusts pass through with $0 fiduciary tax; nonresidents taxed on MI-source income).
Conditions: year 2025-2026 (modelled); resident vs nonresident/grantor (input flags); federal Form 1041
taxable income and MI additions/subtractions (inputs). -/
def miFiduciaryCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  let h := hr g
  if TaxKernel.K.«usState».str h != "MI" then [] else
  let active := TaxKernel.K.«fiduciaryIncome».hasEntry h || TaxKernel.K.«miFiduciary».hasEntry h || TaxKernel.K.«miFiduciaryIncome».hasEntry h
  if !active then [] else
  let sub := match h.getObjVal? TaxKernel.K.«miFiduciary».name with | .ok m => m | _ => h
  let grantor := TaxKernel.K.«grantorTrust».bool sub || TaxKernel.K.«fiduciaryType».str sub == "grantor"
  let nonres := nonresident sub || nonresident h || TaxKernel.K.«nonresidentNoMiNexus».bool sub
  let fedTi := pos (TaxKernel.K.«fiduciaryIncome».int sub) + pos (TaxKernel.K.«miFiduciaryIncome».int sub)
    + pos (TaxKernel.K.«federalTaxableIncome».int sub)
  let adds := pos (TaxKernel.K.«nonMiMuniInterest».int sub) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int sub)
    + pos (TaxKernel.K.«fiduciaryAdditions».int sub) + pos (TaxKernel.K.«incomeTaxDeducted».int sub)
  let subs := pos (TaxKernel.K.«usBondInterest».int sub) + pos (TaxKernel.K.«usTreasuryInterest».int sub)
    + pos (TaxKernel.K.«fiduciarySubtractions».int sub)
  let base := if grantor then 0 else if nonres then pos (TaxKernel.K.«miSourceIncome».int sub) else pos (fedTi + adds - subs)
  let due := divR .halfUp (base * miRateBp) BP
  [flatCharge .pit "Michigan fiduciary income tax" due (level := .state) (base := base)
    (statute := s!"MCL 206.36, 206.51(1)(b) (4.25% on fiduciary taxable income {base}; grantor={grantor}, nonresident={nonres}; tax year {g.year})")]

/-- MCL 206.703(2) (legislature.mi.gov via an archived copy 2025-09-10), MCL 206.51(1)(b), MCL 206.30(2),(7),
Michigan Treasury Withholding Calendar Year Tax Information (michigan.gov via an archived copy 2026-10-13:
2025 rate 4.25% and personal exemption $5,800; 2026 rate 4.25% and personal exemption $5,900):
Employer withholding equals 4.25% of regular compensation less prorated personal/dependency exemptions
plus 4.25% flat on supplemental wages; $0 for reciprocal-state exempt employees (MCL 206.256).
Conditions: year 2025-2026 (modelled); exemption count, pay periods, supplemental wages, reciprocal
exemption (input flags). -/
def miWithholdingChargesFor (g : CanonGlobal) (o : Json) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  if TaxKernel.K.«usState».str o != "MI" then [] else
  let active := TaxKernel.K.«supplementalWages».hasEntry o || TaxKernel.K.«miWithholding».hasEntry o
    || TaxKernel.K.«employerWithholding».bool o || TaxKernel.K.«withholdingExemptions».hasEntry o
  if !active then [] else
  let sub := match o.getObjVal? TaxKernel.K.«miWithholding».name with | .ok m => m | _ => o
  let exAmt := miExemption g.year
  let exCount : Int :=
    if TaxKernel.K.«withholdingExemptions».hasEntry sub then pos (TaxKernel.K.«withholdingExemptions».int sub)
    else if TaxKernel.K.«personalExemptions».hasEntry sub then pos (TaxKernel.K.«personalExemptions».int sub)
    else if TaxKernel.K.«exemptions».hasEntry sub then pos (TaxKernel.K.«exemptions».int sub)
    else if g.entity == .household && !g.household.adults.isEmpty then
      (if g.household.married then min 2 g.household.adults.length else 1) + g.household.children.length
    else 1
  let payPeriods : Int :=
    if TaxKernel.K.«payPeriods».hasEntry sub && TaxKernel.K.«payPeriods».int sub > 0 then TaxKernel.K.«payPeriods».int sub else 1
  let exDed := divR .down (exCount * exAmt) payPeriods
  let regWages :=
    if TaxKernel.K.«wages».hasEntry sub then pos (TaxKernel.K.«wages».int sub)
    else if g.entity == .household then isum (g.household.adults.map (fun a => pos a.wages))
    else 0
  let suppWages := pos (TaxKernel.K.«supplementalWages».int sub)
  let reciprocal := TaxKernel.K.«reciprocalStateExempt».bool sub
  let regTax := if reciprocal then 0 else divR .halfUp (pos (regWages - exDed) * miRateBp) BP
  let suppTax := if reciprocal then 0 else divR .halfUp (suppWages * miRateBp) BP
  let due := regTax + suppTax
  [flatCharge .pit "Michigan employer income tax withholding" due (level := .state) (base := regWages + suppWages)
    (statute := s!"MCL 206.703(2), 206.51(1)(b), 206.30(2) (4.25% on regular wages {regWages} less {exCount} exemption(s) x ${exAmt}/{payPeriods} = ${exDed}, plus 4.25% on supplemental wages {suppWages}; reciprocal={reciprocal}; tax year {g.year})")]

/-- MCL 206.813 (3-year irrevocable election, 2024 PA 216), MCL 206.815(1),(5) (legislature.mi.gov):
Elective Michigan Flow-Through Entity Tax (PTET) levied on positive MI-apportioned business income tax
base at the MCL 206.51 individual rate (4.25% for 2025 & 2026), excluding shares allocable to
corporations, insurance companies, or financial institutions (MCL 206.815(5)); negative base yields $0.
Members claim a refundable credit under MCL 206.254(1),(4).
Conditions: year 2025-2026 (modelled); valid 3-year election, MI apportionment, corporate member share
exclusion (input flags). -/
def miPtetChargesFor (g : CanonGlobal) (o : Json) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  if TaxKernel.K.«usState».str o != "MI" then [] else
  let active := TaxKernel.K.«ptetElection».hasEntry o || TaxKernel.K.«miPtet».hasEntry o || TaxKernel.K.«miPtetElected».hasEntry o
  if !active then [] else
  let sub := match o.getObjVal? TaxKernel.K.«miPtet».name with | .ok m => m | _ => o
  let elected := TaxKernel.K.«elected».bool sub || TaxKernel.K.«ptetElection».bool sub
    || TaxKernel.K.«miPtetElected».bool sub || TaxKernel.K.«ptetElection».bool o || TaxKernel.K.«miPtetElected».bool o
  let rawInc := pos (TaxKernel.K.«passThroughIncome».int sub) + pos (TaxKernel.K.«miBusinessIncome».int sub)
    + pos (TaxKernel.K.«businessIncome».int sub) + pos (TaxKernel.K.«taxableIncome».int sub)
  let appInc := if TaxKernel.K.«apportionmentPct».hasEntry sub
    then divR .halfUp (rawInc * pos (TaxKernel.K.«apportionmentPct».int sub)) 100
    else rawInc
  let corpExcl :=
    if TaxKernel.K.«corporateMemberShare».hasEntry sub then pos (TaxKernel.K.«corporateMemberShare».int sub)
    else if TaxKernel.K.«corporateMemberSharePct».hasEntry sub then
      divR .halfUp (appInc * min 100 (pos (TaxKernel.K.«corporateMemberSharePct».int sub))) 100
    else 0
  let base := if elected then pos (appInc - corpExcl) else 0
  let due := divR .halfUp (base * miRateBp) BP
  [flatCharge .cit "Michigan flow-through entity tax (PTET)" due (level := .state) (base := base)
    (statute := s!"MCL 206.813, 206.815(1),(5) (4.25% elective flow-through entity tax on eligible MI base {base} after corporate exclusion {corpExcl}; elected={elected}; tax year {g.year})")]

def miCharges (g : CanonGlobal) : List Charge :=
  let pit :=
    match miCompute g with
    | none => []
    | some r =>
      let ptetNote := if r.ptetCredit > 0 then s!", 206.254 (flow-through entity tax credit {r.ptetCredit})" else ""
      [charge .pit "Michigan income tax" r.agi (fun _ => r.taxable) (fun _ => r.tax)
        (credit := r.eitc + r.homestead + r.ptetCredit) (refundable := true) (level := .state)
        (statute := s!"MCL 206.30 (1) (federal AGI {r.agi}; additions (a); subtractions (d), (e), (f) (iii) social security {r.ss}, (t), (x); retirement {r.retirement} under {r.option} of (9), (10): (f) (iv) maximum {miIvMax g.year false}/{miIvMax g.year true}), (2)-(7) (exemptions {r.exemptions}: {miExemption g.year} each, special {miSpecialExemption g.year}), 206.51 (1) (b) (4.25 % on {r.taxable}), 206.272 (30 % of the federal EIC: {r.eitc}), 206.520, 206.522 (homestead property tax credit {r.homestead}, maximum {miHomesteadMax g.year}){ptetNote}; refundable credits; tax years 2025, 2026")]
  pit ++ miFiduciaryCharges g ++ miWithholdingChargesFor g (hr g) ++ miPtetChargesFor g (hr g)

def miNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "MI" then [] else
  (if anyKey h [TaxKernel.K.«miSourceIncome».name, TaxKernel.K.«miSourceWages».name] then [] else partYearNoteFor h "Michigan" "miSourceIncome") ++
  (if nonresident h && !anyKey h [TaxKernel.K.«miSourceIncome».name, TaxKernel.K.«miSourceWages».name] then
    ["1100 grade C: Michigan nonresident with no miSourceIncome / miSourceWages: wages and self-employment income read as Michigan-source (MCL 206.51)"] else []) ++
  if g.year != 2025 && g.year != 2026 then ["1100 grade C: Michigan income tax is read only for 2025 and 2026"] else
  ["1100 grade C: Michigan indexed amounts (exemptions, retirement maximum, homestead credit limits) are computed by the Act's own CPI formulas; the department's annualised figures were not read (michigan.gov refuses); the 2026 retirement maximum and homestead amounts use the 11-month 2025 CPI-U average"] ++
  (if (h.getObjValD TaxKernel.K.«entityType».name) == Json.str "trust" || (h.getObjValD TaxKernel.K.«entityType».name) == Json.str "estate" then
    ["1100 grade C: Michigan estates and trusts (MCL 206.36) are not modelled for a household line"] else []) ++
  (if TaxKernel.K.«heatingCosts».hasEntry h || TaxKernel.K.«homeHeatingCredit».bool h then
    ["1100 grade C: Michigan home heating credit (MCL 206.527a) is not modelled: its standard allowances are set each year by the department and depend on the federal LIHEAP grant"] else []) ++
  (if (pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStateTax».int h)) > 0 then
    ["1100 grade C: Michigan credit for income tax paid to another state is not modelled"] else []) ++
  (if g.household.married && (TaxKernel.K.«filingSeparately».bool h || TaxKernel.K.«filingStatus».str h == "married_filing_separately") then
    ["1100 grade C: Michigan separate returns are not modelled: the federal model files married couples jointly"] else [])

/-! ## Virginia (Code of Virginia Title 58.1, Chapter 3, Article 2), tax years 2025 and 2026

Text: law.lis.virginia.gov section pages held in `exchange/law/US/` (58.1-320, -321, -322.02, -322.03, -324,
-339.8, read 28 Nov 2026). Poverty guidelines: HHS notices, Federal Register 2025-01377 and 2026-00755. Household keys
(optional; parts of federal AGI unless said otherwise): `usTreasuryInterest`, `usBondInterest` (58.1-322.02 1);
adults[] `disabilityIncome` (part of wages or pension, 4); adults[] `vaNationalGuardPay` (part of wages, 8);
adults[] `militaryBasicPay` (part of wages, 15); household `unemployment` (the federal model's key, 17); adults[]
`militaryPension` / `militaryRetirement` / `vaMilitaryBenefits` (part of pension, 18); `itemizedDeductions` with
`federalItemized` (else the federal model's own choice), `stateIncomeTaxDeducted` (else `stateIncomeTaxPaid`),
`charitableMiles` (58.1-322.03 1 a); `claimedAsDependent` / `canBeClaimed` (1 b); adults[] `blind`, `birthYear` (2 b,
5); `childCareExpenses` (3); `fosterChildren` (4); `va529Contribution`, `va529Accounts` (default 1) (7). -/

/-- 58.1-320: 2 % to $3,000, 3 % to $5,000, 5 % to $17,000, 5.75 % above, in 1/10000 dollar. -/
def vaTaxNum (b : Int) : Int :=
  let b := pos b
  200 * min b 3000 + 300 * min (pos (b - 3000)) 2000 + 500 * min (pos (b - 5000)) 12000 + 575 * pos (b - 17000)

def vaTax (b : Int) : Int := divR .halfUp (vaTaxNum b) BP

/-- 58.1-322.03 1 b (v): $8,750 single, $17,500 married, 2025 and 2026. -/
def vaStandard (married : Bool) : Int := if married then 17500 else 8750

/-- HHS poverty guidelines, 48 states and D.C.: 2025 $15,650 + $5,500 a person; 2026 $15,960 + $5,680. -/
def vaPoverty (y : Nat) (n : Int) : Int := if y == 2026 then 15960 + 5680 * (n - 1) else 15650 + 5500 * (n - 1)

structure VaR where
  agi : Int
  vagi : Int
  taxable : Int
  tax : Int
  credit : Int
  refundable : Int
  how : String
  deriving Inhabited

def vaComputeRes (g : CanonGlobal) : Option VaR := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  let f ← fed? g g.raw
  let fNoSs ← fed? g (zeroKeys ["socialSecurity"] g.raw)
  let agi := f.agi
  let married := g.household.married
  let adults := g.household.adults
  let nFilers : Nat := if married then min 2 adults.length else min 1 adults.length
  let idx := List.range nFilers
  let adultAt := fun (i : Nat) => (adults.drop i).head?
  let ageOf := fun (i : Nat) => ((adultAt i).map (fun a => (a.age : Int))).getD 0
  let ajs := arr (h.getObjValD TaxKernel.K.«adults».name)
  let aj := fun (i : Nat) => (ajs.drop i).head?.getD Json.null
  let birthOf := fun (i : Nat) => if TaxKernel.K.«birthYear».hasEntry (aj i) then TaxKernel.K.«birthYear».int (aj i) else (Int.ofNat y) - ageOf i
  let earnedOf := fun (i : Nat) => ((adultAt i).map (fun a => pos (a.wages + a.selfEmployment))).getD 0
  let wagesOf := fun (i : Nat) => ((adultAt i).map (fun a => pos a.wages)).getD 0
  let pensionOf := fun (i : Nat) => ((adultAt i).map (fun a => pos a.pension)).getD 0
    + (if i == 0 then pos (TaxKernel.K.«retirementIncome».int h) else 0)
  -- 58.1-322.02 subtractions
  let ss := pos (agi - fNoSs.agi)                                                        -- 3
  let usOblig := min (pos (TaxKernel.K.«usTreasuryInterest».int h) + pos (TaxKernel.K.«usBondInterest».int h))
    (pos (g.household.interest + (routedAdd g).interest))                                  -- 1
  let aged := fun (i : Nat) => ageOf i ≥ 65
  let disab := fun (i : Nat) => if aged i then 0 else min 20000 (min (pos (TaxKernel.K.«disabilityIncome».int (aj i))) (wagesOf i + pensionOf i))  -- 4
  let ng := fun (i : Nat) => min 5500 (min (pos (TaxKernel.K.«vaNationalGuardPay».int (aj i))) (wagesOf i))   -- 8
  let basic := fun (i : Nat) =>
    let b := min (pos (TaxKernel.K.«militaryBasicPay».int (aj i))) (wagesOf i)
    if b == 0 then 0 else min b (pos (15000 - pos (b - 15000)))                            -- 15
  let unemp := min (pos (TaxKernel.K.«unemployment».int h)) (pos agi)                             -- 17
  let milBen := fun (i : Nat) => min 40000 (min (adultKey h i "militaryPension" + adultKey h i "militaryRetirement" + adultKey h i "vaMilitaryBenefits") (pensionOf i))  -- 18 c
  let ownSub := fun (i : Nat) => disab i + ng i + basic i + milBen i
  let dItems := isum (idx.map (fun i => ng i + basic i))
  let vagi := agi - ss - usOblig - unemp - isum (idx.map ownSub)
  -- 58.1-322.03 deductions
  let dependentFiler := TaxKernel.K.«claimedAsDependent».bool h || TaxKernel.K.«canBeClaimed».bool h
  let fedItemizes := if TaxKernel.K.«itemizedDeductions».hasEntry h then TaxKernel.K.«federalItemized».bool h || TaxKernel.K.«itemizedDeductions».int h > f.std
    else f.itemized > f.std
  let itemAmt := if TaxKernel.K.«itemizedDeductions».hasEntry h then pos (TaxKernel.K.«itemizedDeductions».int h) else f.itemized
  let incomeTaxes := if TaxKernel.K.«stateIncomeTaxDeducted».hasEntry h then pos (TaxKernel.K.«stateIncomeTaxDeducted».int h) else pos (TaxKernel.K.«stateIncomeTaxPaid».int h)
  let mileage := divR .down (pos (TaxKernel.K.«charitableMiles».int h) * 4) 100                  -- 1 a: to 18 cents a mile with the IRC 170 (i) 14 cents
  let earnedAll := isum (idx.map earnedOf)
  let std := if dependentFiler then min (vaStandard married) earnedAll else vaStandard married
  let ded1 := if fedItemizes then pos (itemAmt - min incomeTaxes itemAmt + mileage) else std   -- 1 a / 1 b
  let nKids : Int := g.household.children.length
  let nBlind : Int := (idx.filter (fun i => TaxKernel.K.«blind».bool (aj i) || (i == 0 && TaxKernel.K.«blind».bool h))).length
  let nAged : Int := (idx.filter aged).length
  let agedBlind := 800 * (nAged + nBlind)                                                 -- 2 b
  let kids13 : Int := (g.household.children.filter (fun c => c.age < 13)).length
  let lowEarned := if married then min (earnedOf 0) (earnedOf 1) else earnedOf 0
  let care := min (min (hhAdultSum h "childCareExpenses") (if kids13 ≥ 2 then 6000 else if kids13 == 1 then 3000 else 0)) lowEarned  -- 3
  let foster := 1000 * min (pos (TaxKernel.K.«fosterChildren».int h)) nKids                       -- 4
  -- 5: $12,000 a person 65 or more, less $1 a $1 of federal AGI without social security over $50,000 / $75,000; in
  -- full for a person born on or before 1 January 1939
  let afagi := agi - ss
  let n1939 : Int := (idx.filter (fun i => aged i && birthOf i ≤ 1938)).length
  let ageDed := 12000 * n1939 + pos (12000 * (nAged - n1939) - pos (afagi - (if married then 75000 else 50000)))
  let c529 := let c := pos (TaxKernel.K.«va529Contribution».int h)
    if idx.any (fun i => ageOf i ≥ 70) then c else min c (4000 * max 1 (TaxKernel.K.«va529Accounts».int h 1))  -- 7
  let pool := ded1 + 930 * nKids + care + foster + c529   -- 2 a: $930 an exemption (filers below)
  -- 58.1-321 A: no tax under $11,950 (single) / $23,900 (married) of Virginia AGI plus the 58.1-322.03 5 amount
  let exempt := vagi + ageDed < (if married then 23900 else 11950)
  let jointTaxable := fun (withD : Bool) =>
    pos (vagi + (if withD then 0 else dItems) - pool - 930 * (nFilers : Int) - (if withD then agedBlind + ageDed else 0))
  -- 58.1-324 B 2: spouses filing jointly federally may have separate taxes on their separate Virginia taxable incomes:
  -- own income and own exemptions (taxpayer, aged, blind, age deduction) to each, investment and other income in
  -- halves, the shared deductions as they agree (here: the split that gives the least tax)
  let sepTax :=
    if !(married && nFilers == 2) then none else
    let own := fun (i : Nat) => earnedOf i + pensionOf i - ownSub i
    let rest := vagi - own 0 - own 1
    let exOwn := fun (i : Nat) => 930 + 800 * ((if aged i then 1 else 0) + (if TaxKernel.K.«blind».bool (aj i) then 1 else 0))
      + (if nAged > 0 && aged i then ageDed / nAged else 0)
    let t1 := own 0 + (rest - rest / 2) - exOwn 0
    let t2 := own 1 + rest / 2 - exOwn 1
    let hi := max t1 t2
    let lo := min t1 t2
    let first := min pool (hi - lo)
    let left := pool - first
    let a := hi - first - (left - left / 2)
    let b := lo - left / 2
    some (vaTax a + vaTax b)
  -- 58.1-339.8: one of (B) 1 $300 a person at or under the poverty guideline (nonrefundable), (B) 2 / (B) 3 b 20 %
  -- of the federal EIC (2025-2026 refundable); none with a 58.1-322.02 8 or 15 subtraction, a 2 b exemption or a 5
  -- deduction (D), which the household may forgo
  let nPersons : Int := (nFilers : Int) + nKids
  let eitc20 := divR .down (f.eitc * 20) 100
  let creditFor := fun (tax vagiX : Int) =>
    let low := if !dependentFiler && vagiX ≤ vaPoverty y nPersons then min tax (300 * nPersons) else 0
    if eitc20 ≥ low then (eitc20, true) else (low, false)
  let taxWith := if exempt then 0 else vaTax (jointTaxable true)
  let dClaimed := dItems > 0 || agedBlind > 0 || ageDed > 0
  let vagiNoD := vagi + dItems
  let taxNoD := if vagiNoD < (if married then 23900 else 11950) then 0 else vaTax (jointTaxable false)
  let (crWith, refWith) := if dClaimed then ((0 : Int), false) else creditFor taxWith vagi
  let (crNoD, refNoD) := creditFor taxNoD vagiNoD
  let netWith := taxWith - crWith
  let netNoD := taxNoD - crNoD
  let sep := if exempt then none else sepTax
  let useSep := match sep with | some s => decide (s < min netWith netNoD) | none => false
  if useSep then
    pure { agi, vagi, taxable := jointTaxable true, tax := sep.getD 0, credit := 0, refundable := 0, how := "58.1-324 B 2 separate taxes" }
  else if dClaimed && netNoD < netWith then
    pure { agi, vagi := vagiNoD, taxable := jointTaxable false, tax := taxNoD, credit := crNoD,
           refundable := if refNoD then crNoD else 0, how := "339.8 credit, 322.02 8, 15 and 322.03 2 b, 5 forgone" }
  else
    pure { agi, vagi, taxable := if exempt then 0 else jointTaxable true, tax := taxWith, credit := crWith,
           refundable := if refWith then crWith else 0, how := if exempt then "58.1-321 A: no tax" else "joint" }

/-- Va. Code 58.1-325 A: a nonresident's Virginia taxable income bears the same proportion to the Virginia taxable
income computed as though a resident as the net income from Virginia sources (58.1-302: wages for work done in
Virginia; `vaSourceIncome` / `vaSourceWages`, otherwise wages and self-employment income) bears to the net income
from all sources (federal AGI). The 58.1-339.8 credit is not applied to a nonresident (not modelled). -/
def vaCompute (g : CanonGlobal) : Option VaR := do
  let r ← vaComputeRes g
  let h := hr g
  if !nonresidentAny h || r.agi ≤ 0 then pure r else
  let src := srcOrWages h ["vaSourceIncome", "vaSourceWages"] (wagesSeAll g)
  let tx := divR .down (r.taxable * min src r.agi) r.agi
  pure { r with taxable := tx, tax := if r.taxable ≤ 0 then 0 else vaTax tx, credit := 0, refundable := 0,
                how := "58.1-325 A nonresident share" }

def vaCharges (g : CanonGlobal) : List Charge :=
  match vaCompute g with
  | none => []
  | some r =>
    -- 58.1-390.3 E: an eligible owner's credit = "pro rata share of the tax paid under this section" (household key
    -- `vaPtetCredit`, input); the excess over the 58.1-320 tax "shall be treated as an overpayment and refundable".
    -- Condition "taxable income has been adjusted to add back any deduction for state and local income taxes paid by
    -- the pass-through entity": input flag `vaPtetAddback` (false: no credit).
    let pt := if TaxKernel.K.«vaPtetAddback».bool (hr g) true then pos (TaxKernel.K.«vaPtetCredit».int (hr g)) else 0
    let own := if r.refundable > 0 then r.credit else min (pos r.credit) (pos r.tax)
    [charge .pit "Virginia income tax" (chargeId := some (UsGlobal.ChargeIds.statePit .VA)) r.vagi (fun _ => r.taxable) (fun _ => r.tax)
      (credit := (if pt > 0 then own + pt else r.credit)) (refundable := decide (r.refundable > 0) || pt > 0) (level := .state)
      (statute := s!"Va. Code 58.1-322 (federal AGI {r.agi}), 58.1-322.02 1, 3, 4, 8, 15, 17, 18 (Virginia AGI {r.vagi}), 58.1-322.03 1 (standard $8,750/$17,500 or itemized less income taxes), 2 a, b ($930, $800), 3, 4, 5 ($12,000 age deduction), 7, 58.1-321 A ($11,950/$23,900), 58.1-320 (2/3/5/5.75 % on {r.taxable}), 58.1-324 B, 58.1-339.8 ({r.credit}); {r.how}; tax years 2025, 2026")]

def vaNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "VA" then [] else
  if g.year != 2025 && g.year != 2026 then ["1100 grade C: Virginia income tax is read only for 2025 and 2026"] else
  (if nonresidentAny h && !anyKey h [TaxKernel.K.«vaSourceIncome».name, TaxKernel.K.«vaSourceWages».name] then
    ["1100 grade C: Virginia nonresident with no vaSourceIncome / vaSourceWages: wages and self-employment income read as Virginia-source (58.1-302, 58.1-325 A)"] else []) ++
  (if h.getObjValD TaxKernel.K.«vaFullYearResident».name == Json.bool false && !nonresidentAny h then
    ["1100 grade C: Virginia part-year residents (58.1-325 B) are not modelled: the whole federal AGI is taxed"] else []) ++
  (if TaxKernel.K.«nonVaMuniInterest».hasEntry h || TaxKernel.K.«municipalBondInterestOutOfState».hasEntry h then
    ["1100 grade C: Virginia additions (58.1-322.01) are not modelled"] else []) ++
  (if (pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStateTax».int h)) > 0 then
    ["1100 grade C: Virginia credit for tax paid to another state is not modelled"] else []) ++
  ["1100 grade C: Virginia tax is shown to the whole dollar (half up); the statute sets no rounding; a dependent filer keeps the $930 own exemption (58.1-322.03 2 a counts exemptions allowable federally)"]

/-! ## Arizona (A.R.S. Title 43, Chapter 10), tax years 2025 and 2026

Text: A.R.S. as published by the Arizona Legislature (current text only, retrieved 2026-11-10; global-law Arizona
corpus). Household keys (optional): adults[] `blind` (43-1023 A); `charitable` / `charitableContributions` (43-1041 I);
`claimedAsDependent`; `stillbirths` (43-1023 B 2); `resident` = false or `nonresident` with `azSourceIncome` /
`azSourceWages` (43-1011 A: income derived from Arizona sources; 43-1073.01 D). -/

/-- 43-1011 A 9 (version 2): 2.5 % of taxable income from the year after the 43-243 B 2 notice (the department applies
it from tax year 2023). -/
def azRateBp : Int := 250

/-- 43-1041 A: $15,750 single or separate, $23,625 head of household, $31,500 joint (the 2025 federal basic standard
deduction amounts); H: from 2026 adjusted as the federal basic standard deduction under IRC 63 (c): $16,100 /
$24,150 / $32,200 for 2026. -/
def azStandard (y : Nat) (married hoh : Bool) : Int :=
  if y == 2026 then (if married then 32200 else if hoh then 24150 else 16100)
  else (if married then 31500 else if hoh then 23625 else 15750)

structure AzR where
  agi : Int
  azAgi : Int
  deduction : Int
  exemptions : Int
  taxable : Int
  tax : Int
  credit : Int
  fedStd : Int
  deriving Inhabited

def azCompute (g : CanonGlobal) : Option AzR := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  let f ← fed? g g.raw
  let fNoSs ← fed? g (zeroKeys ["socialSecurity"] g.raw)
  let agi := f.agi
  let married := g.household.married
  -- A.R.S. § 43-1041(D) (https://www.azleg.gov/ars/43/01041.htm, fetched 2026-12-04T18:34Z, sha256 dfbd73e1fa029615; TY 2025-2026):
  -- Quote: "In the case of a husband and wife, the standard deduction provided for in subsection A of this section is
  -- not allowed to either if the taxable income of one of the spouses is determined without regard to the standard deduction."
  -- Conditions: married filing separately (input flag filingSeparately / filingStatus) - modelled; spouse itemizes
  -- (input flag spouseItemizes) - modelled; itemized deductions amount (optional input itemizedDeductions) - modelled.
  let mfs := TaxKernel.K.«filingSeparately».bool h
    || TaxKernel.K.«filingStatus».str h == "married_separate"
    || TaxKernel.K.«filingStatus».str h == "married_filing_separately"
  let spouseItemizes := TaxKernel.K.«spouseItemizes».bool h
  let noStd := spouseItemizes && (mfs || married)
  let isJoint := married && !mfs
  let adults := g.household.adults
  let nFilers : Nat := if isJoint then min 2 adults.length else min 1 adults.length
  let filers := adults.take nFilers
  let hoh := !married && !mfs && !g.household.children.isEmpty
  -- 43-1022 10: social security and railroad retirement included in federal AGI under IRC 86
  let ss := pos (agi - fNoSs.agi)
  let azAgi0 := agi - ss
  -- 43-1023: E $2,100 a filer 65 or more (not a dependent); A $1,500 a blind filer; B 2 $2,300 a stillbirth
  let dep := TaxKernel.K.«claimedAsDependent».bool h
  let n65 : Int := if dep then 0 else (filers.filter (fun a => a.age ≥ 65)).length
  let ajs := (arr (h.getObjValD TaxKernel.K.«adults».name)).take nFilers
  let nBlind : Int := (ajs.filter (fun a => TaxKernel.K.«blind».bool a)).length + (if ajs.all (fun a => !TaxKernel.K.«blind».bool a) && TaxKernel.K.«blind».bool h then 1 else 0)
  let exemptions := 2100 * n65 + 1500 * nBlind + 2300 * pos (TaxKernel.K.«stillbirths».int h)
  -- 43-1041 A, D, H; I 2 (2026 on): plus charitable contributions, at most $1,000 ($2,000 joint), only if std ded allowed
  let charity := hhAdultSum h "charitable" + pos (TaxKernel.K.«charitableContributions».int h)
  let charInc := if noStd then 0 else if y ≥ 2026 then min charity (if isJoint then 2000 else 1000) else 0
  let deduction := if noStd then pos (TaxKernel.K.«itemizedDeductions».int h) else azStandard y isJoint hoh + charInc
  -- 43-1011 A: a nonresident is taxed on taxable income derived from Arizona sources (deductions and exemptions in
  -- the Arizona share, 43-1095)
  -- 43-1097: a part-year resident (arrivalDate / departureDate) is taxed on the income while resident plus the
  -- Arizona-source income while nonresident, given as azSourceIncome / azSourceWages; 43-1098 the exemptions and
  -- deductions in the share of Arizona gross income to federal AGI (the same share as 43-1094 B, 43-1095)
  let pyAz := partYearAny h && anyKey h [TaxKernel.K.«azSourceIncome».name, TaxKernel.K.«azSourceWages».name]
  let nonres := nonresident h || pyAz
  let src := srcOrWages h ["azSourceIncome", "azSourceWages"] (wagesSeAll g)
  let share := fun (x : Int) => if nonres && azAgi0 > 0 then divR .down (x * min src (pos azAgi0)) azAgi0 else x
  let azIncome := if nonres then min src (pos azAgi0) else azAgi0
  let taxable := pos (azIncome - share (deduction + exemptions))
  let tax := divR .halfUp (taxable * azRateBp) BP
  -- 43-1073.01: $125 a dependent under 17, $25 otherwise; less 5 % a $1,000 (or part) over $200,000 / $400,000 of
  -- federal AGI; nonresident share
  let over := pos (agi - (if isJoint then 400000 else 200000))
  let cut := min 100 (5 * ((over + 999) / 1000))
  let kids := g.household.children
  let base : Int := 125 * (kids.filter (fun c => c.age < 17)).length + 25 * (kids.filter (fun c => c.age ≥ 17)).length
  let depCr := share (divR .down (base * (100 - cut)) 100)
  let credit := min tax depCr
  pure { agi, azAgi := azIncome, deduction, exemptions, taxable, tax, credit, fedStd := f.std }

/-- A.R.S. § 43-1311(A), (B)(4) and § 43-244(B)(2) (https://www.azleg.gov/ars/43/01311.htm, sha256 0e884f87d4a6702b;
https://www.azleg.gov/ars/43/00244.htm, sha256 4f7207f9d3c23282; fetched 2026-12-04T18:34Z/18:42Z; TY 2025-2026):
Quote 43-1311(A): "Except for trusts that are taxable as partnerships or corporations under the internal revenue code,
the income of estates or of any kind of property held in trust is subject only to the income tax imposed by subsection
B of this section."
Quote 43-1311(B)(4): "For taxable years beginning from and after December 31 of the year in which notice is provided to
the department pursuant to section 43-244, subsection B, paragraph 2, the tax is 2.5% of taxable income." (Trigger met
for TY 2023+.)
Conditions: entityType is "trust" or "estate" - input flag; not taxable as partnership/corp under IRC
(taxableAsPartnershipOrCorp) - input flag; Arizona taxable income (A.R.S. §§ 43-1331/43-1332) from taxableIncome /
income / federalTaxableIncome plus fiduciaryAdjustmentAdd minus fiduciaryAdjustmentSub minus federalEstateTaxPaid (for
estates) or azSourceIncome for nonresident estates/trusts - modelled; tax years 2025-2026 - modelled. -/
def azFiduciaryCharges (g : CanonGlobal) : Option (List Charge) :=
  let h := hr g
  let et := (TaxKernel.K.«entityType».str h).toLower
  if (et != "trust" && et != "estate") || (g.year != 2025 && g.year != 2026) then none
  else if TaxKernel.K.«taxableAsPartnershipOrCorp».bool h then some []
  else
    let rawBase :=
      if nonresident h && anyKey h [TaxKernel.K.«azSourceIncome».name] then pos (TaxKernel.K.«azSourceIncome».int h)
      else if anyKey h [TaxKernel.K.«taxableIncome».name] then pos (TaxKernel.K.«taxableIncome».int h)
      else if anyKey h [TaxKernel.K.«income».name] then pos (TaxKernel.K.«income».int h)
      else pos (TaxKernel.K.«federalTaxableIncome».int h)
    let addAdj := pos (TaxKernel.K.«fiduciaryAdjustmentAdd».int h)
    let subAdj := pos (TaxKernel.K.«fiduciaryAdjustmentSub».int h)
    let fedEst := if et == "estate" then pos (TaxKernel.K.«federalEstateTaxPaid».int h) else 0
    let ti := pos (rawBase + addAdj - subAdj - fedEst)
    let tax := divR .halfUp (ti * azRateBp) BP
    some [charge .pit s!"Arizona {et} income tax" rawBase (fun _ => ti) (fun _ => tax) (level := .state)
      (statute := s!"A.R.S. §§ 43-1311(A), (B)(4), 43-244(B)(2): 2.5% flat income tax on Arizona {et} taxable income {ti}; tax year {g.year}")]

def azCharges (g : CanonGlobal) : List Charge :=
  match azFiduciaryCharges g with
  | some cs => cs
  | none =>
    match azCompute g with
    | none => []
    | some r =>
      -- 43-1077 B: "the portion of the tax paid by the partnership or S corporation under section 43-1014 that is
      -- attributable to the partner's or shareholder's share" (household key `azPtetCredit`, input); C: the unused part
      -- "may be carried forward for not more than five consecutive taxable years" (`azPtetCreditCarryforward`, the
      -- amount brought from those years, input); not refundable.
      let pt := pos (TaxKernel.K.«azPtetCredit».int (hr g)) + pos (TaxKernel.K.«azPtetCreditCarryforward».int (hr g))
      [charge .pit "Arizona income tax" r.azAgi (fun _ => r.taxable) (fun _ => r.tax)
        (credit := min r.tax (r.credit + pt)) (level := .state)
        (statute := s!"A.R.S. 43-1022 10 (federal AGI {r.agi} less social security; Arizona income {r.azAgi}), 43-1041 A, D, H, I 2 (standard deduction {r.deduction}; federal standard {r.fedStd}), 43-1023 (exemptions {r.exemptions}), 43-1011 A 9 (2.5 % on {r.taxable}), 43-1073.01 (dependent credit {r.credit}); tax years 2025, 2026")]

def azNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "AZ" then [] else
  (if partYearAny h && !anyKey h [TaxKernel.K.«azSourceIncome».name, TaxKernel.K.«azSourceWages».name] then
    ["1100 grade C: Arizona part-year resident with no azSourceIncome: the 43-1097 allocation (income while resident plus Arizona-source income while nonresident) needs that amount; the tax is computed as for a full-year resident"] else []) ++
  (if nonresident h && !anyKey h [TaxKernel.K.«azSourceIncome».name, TaxKernel.K.«azSourceWages».name] then
    ["1100 grade C: Arizona nonresident with no azSourceIncome / azSourceWages: wages and self-employment income read as Arizona-source (A.R.S. 43-1091 A)"] else []) ++
  if g.year != 2025 && g.year != 2026 then ["1100 grade C: Arizona income tax is read only for 2025 and 2026"] else
  ["1100 grade C: Arizona publishes only current text: the 43-1073.01 $125 credit a dependent under 17 is applied to 2025 and 2026; itemized deductions (43-1042), the 43-1022 subtractions other than social security (U.S. and Arizona public pensions, military retirement, U.S. obligation interest), 43-1021 additions, the family income tax credit (43-1073), the excise tax credit (43-1072.01) and other-state credits are not modelled"] ++
  (if g.year == 2025 && (hhAdultSum h "charitable" + pos (TaxKernel.K.«charitableContributions».int h)) > 0 then
    ["1100 grade C: Arizona 2025 standard deduction increase for charitable deductions (43-1041 I 1) is not applied: its percentage (25 % adjusted by the Phoenix CPI) is set by the department and was not read"] else [])

/-! ## Indiana (IC 6-3), tax years 2025 and 2026

Text: Indiana Code from the General Assembly's yearly title PDFs (global-law Indiana corpus, 2017-2026 editions).
Household keys (optional): children[] `fullTimeStudent`, `firstYear` (the first year the child is an exemption),
`adopted`; adults[] `blind`; `usTreasuryInterest`, `usBondInterest` (6-3-1-3.5 (a) (1)); `rentPaid` (6-3-2-6);
`schoolScholarshipContribution` (6-3.1-30.5); `resident` = false or `nonresident` with `inSourceIncome` /
`inSourceWages` (6-3-2-1 (b)). -/

/-- IC 6-3-2-1 (b) (6), (7): 3 % for 2025, 2.95 % for 2026 (in 1/100 basis point). -/
def inRate (y : Nat) : Int := if y == 2026 then 295 else 300

structure InR where
  agi : Int
  exemptions : Int
  inAgi : Int
  tax : Int
  nonref : Int
  eitc : Int
  deriving Inhabited

def inCompute (g : CanonGlobal) : Option InR := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  let f ← fed? g g.raw
  let fNoSs ← fed? g (zeroKeys ["socialSecurity"] g.raw)
  let agi := f.agi
  let married := g.household.married
  let adults := g.household.adults
  let nFilers : Nat := if married then min 2 adults.length else min 1 adults.length
  let filers := adults.take nFilers
  let ajs := (arr (h.getObjValD TaxKernel.K.«adults».name)).take nFilers
  let kidsJ := arr (h.getObjValD TaxKernel.K.«children».name)
  -- 6-3-1-3.5 (a) (1) U.S. obligations; (8) social security in federal AGI
  let usOblig := min (pos (TaxKernel.K.«usTreasuryInterest».int h) + pos (TaxKernel.K.«usBondInterest».int h)) (pos (g.household.interest + (routedAdd g).interest))
  let ss := pos (agi - fNoSs.agi)
  -- (3) $1,000 a filer; (4) $1,000 a dependent and a 63 (f) additional amount (65 or more, blind)
  let nAged : Int := (filers.filter (fun a => a.age ≥ 65)).length
  let nBlind : Int := (ajs.filter (fun a => TaxKernel.K.«blind».bool a)).length
  let nDep : Int := g.household.children.length
  let ex34 := 1000 * ((nFilers : Int) + nDep + nAged + nBlind)
  -- (5) (A) $1,500 a child under 19 or full-time student under 24 ($3,000 in the child's first year); (C) $500 an
  -- aged amount below $40,000 of federal AGI; (D) $3,000 more an adopted child under 19 / student under 24
  let qual := kidsJ.filter (fun c => TaxKernel.K.«age».int c < 19 || (TaxKernel.K.«fullTimeStudent».bool c && TaxKernel.K.«age».int c < 24))
  let ex5a := isum (qual.map (fun c => if TaxKernel.K.«firstYear».bool c || TaxKernel.K.«age».int c == 0 then 3000 else 1500))
  let ex5c := if agi < 40000 then 500 * nAged else 0
  let ex5d := 3000 * (qual.filter (fun c => TaxKernel.K.«adopted».bool c)).length
  -- 6-3-2-6: rent of the principal residence, at most $3,000
  let rent := min (pos (TaxKernel.K.«rentPaid».int h)) 3000
  let exemptions := ex34 + ex5a + ex5c + ex5d
  let inAgi0 := agi - usOblig - ss - rent
  -- 6-3-2-1 (b): a nonresident on Indiana-source income; exemptions in the same share
  let nonres := nonresident h
  let src := srcOrWages h ["inSourceIncome", "inSourceWages"] (wagesSeAll g)
  let inAgi := if nonres && inAgi0 > 0 then pos (min src inAgi0 - divR .down (exemptions * min src inAgi0) inAgi0)
    else pos (inAgi0 - exemptions)
  let tax := divR .halfUp (inAgi * inRate y) 10000
  -- 6-3.1-30.5-8: 50 % of a scholarship granting organisation contribution (nonrefundable)
  let nonref := min tax (divR .down (pos (TaxKernel.K.«schoolScholarshipContribution».int h) * 50) 100)
  -- 6-3.1-21-6: 10 % of the federal earned income credit
  let eitc := if nonres then 0 else divR .down (f.eitc * 10) 100
  pure { agi, exemptions, inAgi, tax, nonref, eitc }

/-- Indiana county income tax rates for tax year 2026 (IC 6-3.6), in parts per 1,000,000.
Official source: Indiana Department of Revenue, Departmental Notice #1, Effective Oct. 1, 2026 (R47 / 10-26),
https://www.in.gov/dor/files/dn01.pdf, fetched 2026-12-04 UTC,
SHA256 224c907d478865bd948405a3c8cf6b7c0dbd8988d54c544405919c4f3c24cb32.
Operative text: "Both the county of residence and the county of principal business or employment of an individual
are determined on Jan. 1 of the calendar year in which the individual’s taxable year begins. If an individual
resides in an Indiana county on Jan. 1, the rate corresponds to that county of residence. If the [individual]
resides out-of-state on Jan. 1 but has his or her principal place of work or business in an Indiana county as
of Jan. 1, he or she is subject to county tax at the rate corresponding to that Indiana county."
"An asterisk (*) beside a county name indicates the rate has changed since Departmental Notice #1 was published
on Jan. 1, 2026." (Only Boone County carries an asterisk for Oct. 1, 2026.)
Supplemented by IN DOR Information Bulletin #32 (Dec. 2024, IC 6-3.6), https://www.in.gov/dor/files/ib32.pdf,
SHA256 75a43283b41e762e7f9349334935295087bb9e960c48860966cdca18009df148: county tax applies to the same
Indiana taxable income base (Indiana AGI less exemptions).
Conditions: (1) tax year 2026 only [modelled]; (2) Jan. 1 Indiana county of residence (or principal place of
work/business for nonresidents) supplied via household `county` or `inCounty` [input flag; omitted = no county
charge]; (3) Boone County mid-year Oct. 1 rate change blending (3/4 pre-Oct. 1 + 1/4 post-Sept. 30 under IB #32)
not modelled because pre-Oct. 1 Boone rate is not in Oct. 2026 DN #1 [noted]; (4) spouses with different Jan. 1
counties, 30-day nonresident employee safe harbor (IC 6-3-2-27.5), and local credit for taxes paid to another
state's locality [not modelled]. -/
def inCountyRates26 : List (String × String × Int × Bool) := [
  -- Ind. DOR Departmental Notice #1 (https://www.in.gov/dor/files/dn01.pdf, Effective Oct. 1, 2026, fetched 2026-12-04): "Adams 01 0.016"
  ("adams", "Adams", 16000, false),
  -- "Allen" (code 02): "0.0159"
  ("allen", "Allen", 15900, false),
  -- "Bartholomew" (code 03): "0.0175"
  ("bartholomew", "Bartholomew", 17500, false),
  -- "Benton" (code 04): "0.0179"
  ("benton", "Benton", 17900, false),
  -- "Blackford" (code 05): "0.025"
  ("blackford", "Blackford", 25000, false),
  -- "Boone" (code 06): "0.0171*" (asterisk: changed Oct. 1, 2026 from Jan. 1, 2026)
  ("boone", "Boone", 17100, true),
  -- "Brown" (code 07): "0.025234"
  ("brown", "Brown", 25234, false),
  -- "Carroll" (code 08): "0.024733"
  ("carroll", "Carroll", 24733, false),
  -- "Cass" (code 09): "0.0295"
  ("cass", "Cass", 29500, false),
  -- "Clark" (code 10): "0.02"
  ("clark", "Clark", 20000, false),
  -- "Clay" (code 11): "0.0235"
  ("clay", "Clay", 23500, false),
  -- "Clinton" (code 12): "0.0265"
  ("clinton", "Clinton", 26500, false),
  -- "Crawford" (code 13): "0.0165"
  ("crawford", "Crawford", 16500, false),
  -- "Daviess" (code 14): "0.015"
  ("daviess", "Daviess", 15000, false),
  -- "Dearborn" (code 15): "0.014"
  ("dearborn", "Dearborn", 14000, false),
  -- "Decatur" (code 16): "0.0245"
  ("decatur", "Decatur", 24500, false),
  -- "DeKalb" (code 17): "0.0213"
  ("dekalb", "DeKalb", 21300, false),
  -- "Delaware" (code 18): "0.015"
  ("delaware", "Delaware", 15000, false),
  -- "Dubois" (code 19): "0.012"
  ("dubois", "Dubois", 12000, false),
  -- "Elkhart" (code 20): "0.02"
  ("elkhart", "Elkhart", 20000, false),
  -- "Fayette" (code 21): "0.0282"
  ("fayette", "Fayette", 28200, false),
  -- "Floyd" (code 22): "0.0189"
  ("floyd", "Floyd", 18900, false),
  -- "Fountain" (code 23): "0.021"
  ("fountain", "Fountain", 21000, false),
  -- "Franklin" (code 24): "0.017"
  ("franklin", "Franklin", 17000, false),
  -- "Fulton" (code 25): "0.0288"
  ("fulton", "Fulton", 28800, false),
  -- "Gibson" (code 26): "0.013"
  ("gibson", "Gibson", 13000, false),
  -- "Grant" (code 27): "0.0275"
  ("grant", "Grant", 27500, false),
  -- "Greene" (code 28): "0.0235"
  ("greene", "Greene", 23500, false),
  -- "Hamilton" (code 29): "0.011"
  ("hamilton", "Hamilton", 11000, false),
  -- "Hancock" (code 30): "0.0194"
  ("hancock", "Hancock", 19400, false),
  -- "Harrison" (code 31): "0.01"
  ("harrison", "Harrison", 10000, false),
  -- "Hendricks" (code 32): "0.017"
  ("hendricks", "Hendricks", 17000, false),
  -- "Henry" (code 33): "0.0202"
  ("henry", "Henry", 20200, false),
  -- "Howard" (code 34): "0.0235"
  ("howard", "Howard", 23500, false),
  -- "Huntington" (code 35): "0.0195"
  ("huntington", "Huntington", 19500, false),
  -- "Jackson" (code 36): "0.021"
  ("jackson", "Jackson", 21000, false),
  -- "Jasper" (code 37): "0.02864"
  ("jasper", "Jasper", 28640, false),
  -- "Jay" (code 38): "0.025"
  ("jay", "Jay", 25000, false),
  -- "Jefferson" (code 39): "0.0103"
  ("jefferson", "Jefferson", 10300, false),
  -- "Jennings" (code 40): "0.025"
  ("jennings", "Jennings", 25000, false),
  -- "Johnson" (code 41): "0.014"
  ("johnson", "Johnson", 14000, false),
  -- "Knox" (code 42): "0.017"
  ("knox", "Knox", 17000, false),
  -- "Kosciusko" (code 43): "0.01"
  ("kosciusko", "Kosciusko", 10000, false),
  -- "LaGrange" (code 44): "0.0165"
  ("lagrange", "LaGrange", 16500, false),
  -- "Lake" (code 45): "0.015"
  ("lake", "Lake", 15000, false),
  -- "LaPorte" (code 46): "0.0145"
  ("laporte", "LaPorte", 14500, false),
  -- "Lawrence" (code 47): "0.0175"
  ("lawrence", "Lawrence", 17500, false),
  -- "Madison" (code 48): "0.0225"
  ("madison", "Madison", 22500, false),
  -- "Marion" (code 49): "0.0202"
  ("marion", "Marion", 20200, false),
  -- "Marshall" (code 50): "0.0125"
  ("marshall", "Marshall", 12500, false),
  -- "Martin" (code 51): "0.025"
  ("martin", "Martin", 25000, false),
  -- "Miami" (code 52): "0.0254"
  ("miami", "Miami", 25400, false),
  -- "Monroe" (code 53): "0.0214"
  ("monroe", "Monroe", 21400, false),
  -- "Montgomery" (code 54): "0.0265"
  ("montgomery", "Montgomery", 26500, false),
  -- "Morgan" (code 55): "0.0272"
  ("morgan", "Morgan", 27200, false),
  -- "Newton" (code 56): "0.01"
  ("newton", "Newton", 10000, false),
  -- "Noble" (code 57): "0.0175"
  ("noble", "Noble", 17500, false),
  -- "Ohio" (code 58): "0.02"
  ("ohio", "Ohio", 20000, false),
  -- "Orange" (code 59): "0.0175"
  ("orange", "Orange", 17500, false),
  -- "Owen" (code 60): "0.025"
  ("owen", "Owen", 25000, false),
  -- "Parke" (code 61): "0.0265"
  ("parke", "Parke", 26500, false),
  -- "Perry" (code 62): "0.014"
  ("perry", "Perry", 14000, false),
  -- "Pike" (code 63): "0.012"
  ("pike", "Pike", 12000, false),
  -- "Porter" (code 64): "0.005"
  ("porter", "Porter", 5000, false),
  -- "Posey" (code 65): "0.0145"
  ("posey", "Posey", 14500, false),
  -- "Pulaski" (code 66): "0.0285"
  ("pulaski", "Pulaski", 28500, false),
  -- "Putnam" (code 67): "0.023"
  ("putnam", "Putnam", 23000, false),
  -- "Randolph" (code 68): "0.03"
  ("randolph", "Randolph", 30000, false),
  -- "Ripley" (code 69): "0.0238"
  ("ripley", "Ripley", 23800, false),
  -- "Rush" (code 70): "0.0215"
  ("rush", "Rush", 21500, false),
  -- "St. Joseph" (code 71): "0.0175"
  ("stjoseph", "St. Joseph", 17500, false),
  -- "Scott" (code 72): "0.0216"
  ("scott", "Scott", 21600, false),
  -- "Shelby" (code 73): "0.017"
  ("shelby", "Shelby", 17000, false),
  -- "Spencer" (code 74): "0.008"
  ("spencer", "Spencer", 8000, false),
  -- "Starke" (code 75): "0.0171"
  ("starke", "Starke", 17100, false),
  -- "Steuben" (code 76): "0.0199"
  ("steuben", "Steuben", 19900, false),
  -- "Sullivan" (code 77): "0.017"
  ("sullivan", "Sullivan", 17000, false),
  -- "Switzerland" (code 78): "0.0145"
  ("switzerland", "Switzerland", 14500, false),
  -- "Tippecanoe" (code 79): "0.0128"
  ("tippecanoe", "Tippecanoe", 12800, false),
  -- "Tipton" (code 80): "0.026"
  ("tipton", "Tipton", 26000, false),
  -- "Union" (code 81): "0.0275"
  ("union", "Union", 27500, false),
  -- "Vanderburgh" (code 82): "0.0125"
  ("vanderburgh", "Vanderburgh", 12500, false),
  -- "Vermillion" (code 83): "0.015"
  ("vermillion", "Vermillion", 15000, false),
  -- "Vigo" (code 84): "0.02"
  ("vigo", "Vigo", 20000, false),
  -- "Wabash" (code 85): "0.029"
  ("wabash", "Wabash", 29000, false),
  -- "Warren" (code 86): "0.0212"
  ("warren", "Warren", 21200, false),
  -- "Warrick" (code 87): "0.01"
  ("warrick", "Warrick", 10000, false),
  -- "Washington" (code 88): "0.02"
  ("washington", "Washington", 20000, false),
  -- "Wayne" (code 89): "0.0125"
  ("wayne", "Wayne", 12500, false),
  -- "Wells" (code 90): "0.021"
  ("wells", "Wells", 21000, false),
  -- "White" (code 91): "0.0232"
  ("white", "White", 23200, false),
  -- "Whitley" (code 92): "0.016829"
  ("whitley", "Whitley", 16829, false)
]

def inNormCounty (s : String) : String :=
  let cs := s.toLower.toList.filter fun c => c != '.' && c != ' ' && c != '-' && c != '\t' && c != '\r' && c != '\n'
  let s1 := String.ofList cs
  let s2 := if s1.startsWith "saint" then "st" ++ String.ofList (s1.toList.drop 5) else s1
  if s2.endsWith "county" then String.ofList (s2.toList.take (s2.toList.length - 6)) else s2

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard inNormCounty "Marion" == "marion"
#guard inNormCounty "Marion County" == "marion"
#guard inNormCounty "St. Joseph County" == "stjoseph"
#guard inNormCounty "Saint Joseph" == "stjoseph"
#guard inNormCounty "De Kalb" == "dekalb"
#guard inNormCounty "La Porte" == "laporte"
#guard inCountyRates26.length == 92

def inCountyLookup26 (h : Json) : Option (String × Int × Bool) :=
  let raw := if TaxKernel.K.«county».str h != "" then TaxKernel.K.«county».str h else TaxKernel.K.«inCounty».str h
  if raw == "" then none else
  let key := inNormCounty raw
  (inCountyRates26.find? fun (k, _, _, _) => k == key).map fun (_, name, rate, changed) => (name, rate, changed)

def inCharges (g : CanonGlobal) : List Charge :=
  match inCompute g with
  | none => []
  | some r =>
    let stateCh := charge .pit "Indiana adjusted gross income tax" r.agi (fun _ => r.inAgi) (fun _ => r.tax)
      (credit := r.nonref + r.eitc) (refundable := decide (r.eitc > 0)) (level := .state)
      (statute := s!"IC 6-3-1-3.5 (a) (federal AGI {r.agi}; (1), (8) subtractions; (3), (4), (5) exemptions {r.exemptions}), 6-3-2-6 (rent, at most $3,000), 6-3-2-1 (b) ({inRate g.year}/100 % on {r.inAgi}), 6-3.1-30.5-8 (50 % of the scholarship contribution: {r.nonref}), 6-3.1-21-6 (10 % of the federal EIC: {r.eitc}); tax years 2025, 2026")
    let countyCh : List Charge :=
      if g.year != 2026 then [] else
      match inCountyLookup26 (hr g) with
      | none => []
      | some (cname, rateMicro, changedOct) =>
        let cTax := divR .halfUp (r.inAgi * rateMicro) 1000000
        let octNote := if changedOct then "; rate effective Oct. 1, 2026 (*) — pre-Oct. 1 rate not in Oct. 2026 DN #1" else ""
        [charge .pit s!"Indiana county income tax ({cname})" r.agi (fun _ => r.inAgi) (fun _ => cTax)
          (level := .local)
          (statute := s!"IC 6-3.6; IN DOR Departmental Notice #1 (Eff. Oct. 1, 2026, R47/10-26) & IB #32: {cname} County rate {rateMicro}/1000000 on Indiana taxable income {r.inAgi}{octNote}; tax year 2026")]
    stateCh :: countyCh

def inNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "IN" then [] else
  partYearNoteFor h "Indiana" "inSourceIncome" ++
  (if nonresident h && !anyKey h [TaxKernel.K.«inSourceIncome».name, TaxKernel.K.«inSourceWages».name] then
    ["1100 grade C: Indiana nonresident with no inSourceIncome / inSourceWages: wages and self-employment income read as Indiana-source (IC 6-3-2-1 (b))"] else []) ++
  if g.year != 2025 && g.year != 2026 then ["1100 grade C: Indiana income tax is read only for 2025 and 2026"] else
  match (if g.year == 2026 then inCountyLookup26 h else none) with
  | some (cname, _, changedOct) =>
    (if changedOct then [s!"1100 grade C: {cname} County changed its local income tax rate on Oct. 1, 2026 (DN #1 asterisk); using the Oct. 1, 2026 rate because pre-Oct. 1 rate is not in Oct. 2026 DN #1 (IB #32 blends 3/4 old + 1/4 new)"] else []) ++
    ["1100 grade C: the other IC 6-3-1-3.5 and 6-3-2 deductions, other IC 6-3-3 and 6-3.1 credits, different-county spouses, and IC 6-3-2-27.5 30-day nonresident rule are not modelled; the scholarship credit's yearly state cap and carryforward are not applied"]
  | none =>
    ["1100 grade C: Indiana county income taxes (IC 6-3.6), the other 6-3-1-3.5 and 6-3-2 deductions and the other IC 6-3-3 and 6-3.1 credits are not modelled; the scholarship credit's yearly state cap and carryforward are not applied"]

/-- Va. Code § 58.1-390.3 (version 11/30/2026), elective pass-through entity tax, taxable years from 2021:
B "A tax at the rate of 5.75 percent is hereby annually imposed on the Virginia taxable income ... attributable to eligible
owners ... of every pass-through entity that makes the election". Company key `vaPtet`: `elected` (the A 2 annual
election, input), `taxableIncome` (the Virginia taxable income attributable to eligible owners, input). The owners'
refundable credit (E) is not on the company line. -/
def vaPtetCharges (g : CanonGlobal) : List Charge :=
  match (g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«vaPtet».name with
  | .ok m =>
    let ti := pos (TaxKernel.K.«taxableIncome».int m)
    if !TaxKernel.K.«elected».bool m || g.year < 2021 || ti == 0 then [] else
    [flatCharge .cit "Virginia elective pass-through entity tax" (divR .down (ti * 575) 10000) (level := .state)
      (statute := s!"Va. Code § 58.1-390.3 A (election), B (5.75 % of Virginia taxable income attributable to eligible owners {ti})")]
  | _ => []

/-- A.R.S. § 43-1014 A, taxable years from 2022: the partners or shareholders "may consent to be taxed at the entity
level at a tax rate that is the same as the highest tax rate prescribed by section 43-1011" (2.5 % under 43-1011 A 9)
on the income attributable to resident owners plus the Arizona-source income attributable to nonresident owners.
Company key `azPtet`: `elected` (the consent, input), `taxableIncome` (that attributable income, after the C
exclusions of owners that are not individuals, estates or trusts and of owners who opt out; input). The owners'
43-1077 credit (nonrefundable, 5-year carryforward) is not on the company line.

A.R.S. § 43-1014(A), (C)(1)-(2), (D) (https://www.azleg.gov/ars/43/01014.htm, lawcache sha256 6d4e3de326951491; TY 2023-2026):
Quote (C)(1): "The portion of the taxable income attributable to a partner or shareholder that is not an individual,
estate or trust is not included in the entity-level tax under subsection A of this section."
Quote (C)(2): "The portion of the taxable income attributable to a partner or shareholder who is an individual, estate
or trust that opts out of or does not consent to the election pursuant to subsection D of this section is not included
in the entity-level tax under subsection A of this section."
Quote (D): "The notice shall allow each partner or shareholder who is an individual, estate or trust at least sixty
days after receiving the notice to notify the partnership or S corporation that the partner or shareholder... is
exercising the partner's or shareholder's right to opt out of the election."
Conditions: partnership or S corporation election (elected / ptetElection / azPtetElected) - input flag; year >= 2023 -
modelled; exclusion of non-individual/estate/trust owners (ineligibleOwnerIncome / corporatePartnerIncome /
ineligibleOwnerPct / corporatePartnerPct / corporatePartner) - modelled; exclusion of opted-out eligible owners after
>=60-day notice (optOutNoticeDays default 60, optOutIncome / optOutPct / optedOut) - modelled. -/
def azPtetCharges (g : CanonGlobal) : List Charge :=
  if g.year < 2023 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let mOpt : Option Json :=
    match c.getObjVal? TaxKernel.K.«azPtet».name with
    | .ok m => some m
    | _ =>
      if TaxKernel.K.«usState».str c == "AZ" && (TaxKernel.K.«ptetElection».bool c || TaxKernel.K.«azPtetElected».bool c) then some c
      else none
  match mOpt with
  | none => []
  | some m =>
    let elected := TaxKernel.K.«elected».bool m || TaxKernel.K.«ptetElection».bool m || TaxKernel.K.«azPtetElected».bool m
    if !elected then [] else
    let ti0 :=
      let t := pos (TaxKernel.K.«taxableIncome».int m)
      if t > 0 then t else pos (TaxKernel.K.«profit».int m)
    let hasEligibleOverride := anyKey m [TaxKernel.K.«eligibleOwnerIncome».name]
    let hasInelig := anyKey m [TaxKernel.K.«ineligibleOwnerIncome».name, TaxKernel.K.«corporatePartnerIncome».name, TaxKernel.K.«ineligibleOwnerPct».name, TaxKernel.K.«corporatePartnerPct».name]
      || TaxKernel.K.«corporatePartner».bool m
    let noticeDays := if anyKey m [TaxKernel.K.«optOutNoticeDays».name] then TaxKernel.K.«optOutNoticeDays».int m else 60
    let optOutValid := noticeDays >= 60
    let hasOptOut := optOutValid && (anyKey m [TaxKernel.K.«optOutIncome».name, TaxKernel.K.«optOutPct».name] || TaxKernel.K.«optedOut».bool m)
    let ti : Int :=
      if hasEligibleOverride then pos (TaxKernel.K.«eligibleOwnerIncome».int m)
      else
        let ineligAmt : Int :=
          if anyKey m [TaxKernel.K.«ineligibleOwnerIncome».name] then pos (TaxKernel.K.«ineligibleOwnerIncome».int m)
          else if anyKey m [TaxKernel.K.«corporatePartnerIncome».name] then pos (TaxKernel.K.«corporatePartnerIncome».int m)
          else if anyKey m [TaxKernel.K.«ineligibleOwnerPct».name] then divR .halfUp (ti0 * min 100 (pos (TaxKernel.K.«ineligibleOwnerPct».int m))) 100
          else if anyKey m [TaxKernel.K.«corporatePartnerPct».name] then divR .halfUp (ti0 * min 100 (pos (TaxKernel.K.«corporatePartnerPct».int m))) 100
          else if TaxKernel.K.«corporatePartner».bool m then ti0
          else 0
        let optOutAmt : Int :=
          if !optOutValid then 0
          else if anyKey m [TaxKernel.K.«optOutIncome».name] then pos (TaxKernel.K.«optOutIncome».int m)
          else if anyKey m [TaxKernel.K.«optOutPct».name] then divR .halfUp (ti0 * min 100 (pos (TaxKernel.K.«optOutPct».int m))) 100
          else if TaxKernel.K.«optedOut».bool m then ti0
          else 0
        pos (ti0 - ineligAmt - optOutAmt)
    if ti == 0 && !hasInelig && !hasOptOut && !hasEligibleOverride then [] else
    [flatCharge .cit "Arizona pass-through entity tax" (divR .down (ti * 25) 1000) (level := .state) (base := ti)
      (statute := s!"A.R.S. §§ 43-1014(A), (C)(1)-(2), (D), 43-1011(A)(9): 2.5% entity-level tax on eligible non-opting-out owner taxable income {ti} (tax year {g.year})")]

/-- 35 ILCS 5/201(p)(1)-(3) (ilga.gov via an archived copy 2025-04-21, through P.A. 103-605):
(p)(1) "For taxable years ending on or after December 31, 2021 and beginning prior to January 1, 2026, a partnership
(other than a publicly traded partnership under Section 7704 of the Internal Revenue Code) or Subchapter S corporation
may elect to apply the provisions of this subsection. A separate election shall be made for each taxable year... and,
once made, is irrevocable." (p)(2) "in an amount equal to 4.95% of the taxpayer's net income for the taxable year."
(p)(3)(A)-(B): deduction for retired partner distributions exempt under 203(a)(2)(F) and tiered electing-partnership
distributive share subtraction; no standard exemption (204) or net loss deduction (207).
Conditions: year 2021-2026 - modelled; partnership/S corp (not PTP) - input flag;
annual irrevocable election - input flag; Illinois net income - input.
the 2026 sunset is gone. Illinois Department of Revenue Informational Bulletin FY 2027-01
(tax.illinois.gov/research/publications/bulletins/fy-2027-01.html, sha256 462009400c3b2c68...): "Pass-Through Entity (PTE)
Tax - Expanded Election for Partnerships 35 ILCS 5/201(p)(2.1) For tax years ending on or after December 31, 2026,
partnerships electing to compute and pay PTE tax may now choose between two methods"; its estimate worksheet: "PTE Tax.
Multiply Line 20 by 4.95 percent (.0495)". Tax year 2026 is therefore taxed as 2025 (net income method). -/
def ilPtetCharges (g : CanonGlobal) : List Charge :=
  if g.year < 2021 || g.year > 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let mOpt : Option Json :=
    match c.getObjVal? TaxKernel.K.«ilPtet».name with
    | .ok m => some m
    | _ =>
      if TaxKernel.K.«usState».str c == "IL" && (TaxKernel.K.«ptetElection».bool c || TaxKernel.K.«ilPtetElected».bool c) then some c
      else none
  match mOpt with
  | none => []
  | some m =>
    let elected := TaxKernel.K.«elected».bool m || TaxKernel.K.«ptetElection».bool m || TaxKernel.K.«ilPtetElected».bool m
    let et := TaxKernel.K.«entityType».str m
    let badEntity := et == "c_corp" || et == "C_corp" || et == "corporation"
    if !elected || TaxKernel.K.«isPtp».bool m || badEntity then [] else
    let grossNet := pos (TaxKernel.K.«netIncome».int m) + pos (TaxKernel.K.«taxableIncome».int m)
    let net := pos (grossNet - pos (TaxKernel.K.«retiredPartnerDistributions».int m) - pos (TaxKernel.K.«tieredElectingPteShare».int m))
    if net == 0 then [] else
    [flatCharge .cit "Illinois elective pass-through entity tax" (divR .down (net * 495) 10000) (level := .state) (base := net)
      (statute := s!"35 ILCS 5/201(p)(1)-(3) (4.95 % elective PTET on Illinois net income {net}; tax year {g.year})")]

/-- 35 ILCS 5/709.5(a), (c)(1) and 35 ILCS 5/201(p)(8) (ilga.gov via an archived copy 2025-04-21):
709.5(a): partnership (other than PTP/investment partnership), S corporation, or trust must withhold on nonresident
owners' Illinois-source distributive share at applicable 201(a)-(d) rates (4.95% individual/trust, 9.5% C corp
[7.0% + 2.5%], 1.5% partnership/S corp), net of distributable Article 2 credits.
709.5(c)(1): certificate exemption (IL-1000-E) applies only to a nonresident partner/shareholder "(other than an
individual)".
201(p)(8): "Suspension of withholding. The provisions of Section 709.5 of this Act shall not apply to a partnership
or Subchapter S corporation for the taxable year for which an election under paragraph (1) is in effect." -/
def ilPassThroughWithholdingCharges (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let mOpt : Option Json :=
    match c.getObjVal? TaxKernel.K.«ilPassThroughWithholding».name with
    | .ok m => some m
    | _ =>
      if TaxKernel.K.«usState».str c == "IL"
        && (TaxKernel.K.«nonresidentDistributiveShare».int c > 0 || TaxKernel.K.«ilNonresidentShare».int c > 0) then some c
      else none
  match mOpt with
  | none => []
  | some m =>
    let share := pos (TaxKernel.K.«nonresidentDistributiveShare».int m) + pos (TaxKernel.K.«ilNonresidentShare».int m)
    if share == 0 then [] else
    let ptetOn := (g.year >= 2021 && g.year <= 2025)
      && (TaxKernel.K.«ptetElection».bool m || TaxKernel.K.«ilPtetElected».bool m || TaxKernel.K.«ptetElection».bool c)
    let ownerType := TaxKernel.K.«ownerType».str m
    let isNonIndiv := ownerType == "corporation" || ownerType == "c_corp" || ownerType == "partnership" || ownerType == "S_corp" || ownerType == "s_corp" || ownerType == "trust"
    let certExempt := TaxKernel.K.«il1000ECertificate».bool m && isNonIndiv
    let rateBp : Int :=
      if ownerType == "corporation" || ownerType == "c_corp" then 950
      else if ownerType == "partnership" || ownerType == "S_corp" || ownerType == "s_corp" then 150
      else 495
    let credits := pos (TaxKernel.K.«distributableCredits».int m)
    let due := if ptetOn || certExempt then 0 else pos (divR .down (share * rateBp) 10000 - credits)
    let reason :=
      if ptetOn then "suspended by 35 ILCS 5/201(p)(8) (PTET election in effect)"
      else if certExempt then "exempt under 35 ILCS 5/709.5(c)(1) (non-individual IL-1000-E certificate)"
      else s!"35 ILCS 5/709.5(a) ({rateBp} bp on nonresident share {share} less credits {credits})"
    [flatCharge .cit "Illinois pass-through entity nonresident withholding" due (level := .state) (base := share)
      (statute := s!"{reason}; tax year {g.year}")]

def ptetCompanyCharges (g : CanonGlobal) : List Charge :=
  vaPtetCharges g ++ azPtetCharges g ++ ilPtetCharges g ++ ilPassThroughWithholdingCharges g
    ++ miPtetChargesFor g (g.raw.getObjValD TaxKernel.K.«company».name)
    ++ miWithholdingChargesFor g (g.raw.getObjValD TaxKernel.K.«company».name)

end UsGlobal.StatePitB3

-- B7 statute tests: begin (dollars, tax year 2026, wage-only resident households, federal AGI = wages; expected values by arithmetic from the anchored rates (UsGlobal/Anchors.lean) and the quoted provisions; not the model's output)
section B7Pit2c
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def b7one (st : String) (w : Nat) : TaxKernel.Global.CanonGlobal :=
  b7g s!"\{\"id\":\"u\",\"year\":2026,\"household\":\{\"usState\":\"{st}\",\"adults\":[\{\"age\":40,\"wages\":{w}}]}}"
private def b7two (st : String) (w1 w2 : Nat) : TaxKernel.Global.CanonGlobal :=
  b7g s!"\{\"id\":\"u\",\"year\":2026,\"household\":\{\"usState\":\"{st}\",\"married\":true,\"adults\":[\{\"age\":40,\"wages\":{w1}},\{\"age\":40,\"wages\":{w2}}]}}"
/- Indiana, IC 6-3-2-1 (b) (7): 2.95 % of adjusted gross income for 2026; IC 6-3-1-3.5 (a) (3): $1,000 for each filer.
   Single on 101,000: (101,000 - 1,000) x 2.95 % = 2,950; on 111,000: 3,245 (2.95 % of 10,000 more = 295);
   joint on 51,000 + 51,000: (102,000 - 2,000) x 2.95 % = 2,950. -/
-- provenance: statute (IC 6-3-2-1 (b) (7), 6-3-1-3.5 (a) (3), via anchor anchor_UsGlobal_StatePitB3_inRate_rate)
#guard [101000, 111000].map (fun w => (UsGlobal.StatePitB3.inCompute (b7one "IN" w)).map (·.tax)) == [some 2950, some 3245]
#guard (UsGlobal.StatePitB3.inCompute (b7two "IN" 51000 51000)).map (·.tax) == some 2950
/- Arizona, A.R.S. § 43-1011 A 9: 2.5 % of taxable income; § 43-1041 A, H: standard deduction for 2026 $16,100 single,
   $32,200 joint. Single on 56,100: (56,100 - 16,100) x 2.5 % = 1,000; on 66,100: 1,250; joint on 36,100 + 36,100:
   (72,200 - 32,200) x 2.5 % = 1,000. -/
-- provenance: statute (A.R.S. §§ 43-1011 A 9, 43-1041 A, H, via anchor anchor_UsGlobal_StatePitB3_azRateBp_2026)
#guard [56100, 66100].map (fun w => (UsGlobal.StatePitB3.azCompute (b7one "AZ" w)).map (·.tax)) == [some 1000, some 1250]
#guard (UsGlobal.StatePitB3.azCompute (b7two "AZ" 36100 36100)).map (·.tax) == some 1000
/- Michigan, MCL 206.51 (1) (b): 4.25 %; MCL 206.30 (2), (7): $5,900 a person for 2026. Single on 105,900:
   (105,900 - 5,900) x 4.25 % = 4,250; on 115,900: 4,675; joint on 55,900 + 55,900: (111,800 - 11,800) x 4.25 % = 4,250.
   MCL 206.522 (1) (a): homestead credit 60 % of the property tax above 3.2 % of total household resources (a household
   under 65 with resources below the $64,100 phase-out start): resources 40,000, tax 3,000: (3,000 - 1,280) x 60 % =
   1,032; resources 50,000, tax 2,000: (2,000 - 1,600) x 60 % = 240. -/
-- provenance: statute (MCL 206.51 (1) (b), 206.30 (2), (7), via anchor anchor_UsGlobal_StatePitB3_miRateBp_2026)
#guard [105900, 115900].map (fun w => (UsGlobal.StatePitB3.miCompute (b7one "MI" w)).map (·.tax)) == [some 4250, some 4675]
#guard (UsGlobal.StatePitB3.miCompute (b7two "MI" 55900 55900)).map (·.tax) == some 4250
-- provenance: statute (MCL 206.522 (1) (a), via anchor anchor_UsGlobal_miHomesteadCredit_mi_a)
#guard (UsGlobal.StatePitB3.miCompute (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"MI\",\"propertyTaxPaid\":3000,\"adults\":[{\"age\":40,\"wages\":40000}]}}")).map (·.homestead) == some 1032
#guard (UsGlobal.StatePitB3.miCompute (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"MI\",\"propertyTaxPaid\":2000,\"adults\":[{\"age\":40,\"wages\":50000}]}}")).map (·.homestead) == some 240
end B7Pit2c
-- B7 statute tests: end
