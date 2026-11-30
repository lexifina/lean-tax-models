import UsGlobal.StatePitUsb2b

/-!
# United States: state personal income taxes of Georgia (and, later, MI VA AZ IN MD)

. Kept apart from `UsGlobal.States`; `States.statePit` dispatches here. Every amount is read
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
open UsGlobal.StatePitB (arr hr hhAdultSum)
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
  let a := ((arr (h.getObjValD "adults")).drop i).head?.getD Json.null
  pos (intField a k) + (if i == 0 then pos (intField h k) else 0)

def adultBool (h : Json) (i : Nat) (k : String) : Bool :=
  let a := ((arr (h.getObjValD "adults")).drop i).head?.getD Json.null
  boolField a k || (i == 0 && boolField h k)

def nonresident (h : Json) : Bool := (h.getObjValD "resident") == Json.bool false || boolField h "nonresident"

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
  (arr ((hr g).getObjValD "adults")).foldl (fun total a => total
    + (if gaProof a ["gaTipsCashDefinitionMet","gaTipsTreasuryOccupationEligible","gaTipsEmployerReportingComplete"]
        then min 1750 (pos (intField a "tips")) else 0)
    + (if gaProof a ["gaOvertimeFullTimeHourlyEmployee","gaOvertimeSection225Qualified","gaOvertimeEmployerReportingComplete"]
        then min 1750 (pos (intField a "overtimePremium")) else 0)) 0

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
    + (if i == 0 then pos (intField h "retirementIncome") else 0)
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
  let c529 := min (hhAdultSum h "ga529Contribution") ((if married then 8000 else 4000) * max 1 (intField h "ga529Beneficiaries" 1))
  -- (13.1): high deductible health plan premiums not deducted federally
  let hdhp := pos (intField h "hdhpPremium")
  -- (b) (1) (A): other states' obligations; (b) (2): U.S. obligations (part of interest)
  let addMuni := pos (intField h "nonGaMuniInterest") + pos (intField h "municipalBondInterestOutOfState")
  let usOblig := min (pos (intField h "usBondInterest") + pos (intField h "usTreasuryInterest"))
    (pos (g.household.interest + (routedAdd g).interest))
  let comp := gaCompensationExclusion g
  let adjusted := agi + addMuni - ss - retirement - military - c529 - hdhp - usOblig - comp
  -- (a) (1): the larger of the standard deduction and the itemized deductions used for federal taxable income; (b) (3):
  -- the IRC 164 deduction above $10,000 is added back
  let fedItem := if hasKey h "itemizedDeductions" then pos (intField h "itemizedDeductions") else f.itemized
  let usedFed := hasKey h "itemizedDeductions" || f.itemized > f.std
  let salt := if hasKey h "saltDeducted" then pos (intField h "saltDeducted")
    else pos (intField h "stateIncomeTaxDeducted") + pos (intField h "realEstateTax") + pos (intField h "propertyTaxPaid")
  let gaItem := if usedFed then pos (fedItem - pos (min salt fedItem - 10000)) else 0
  let deduction := max (gaStandard y married) gaItem
  -- 48-7-26 (a), (b): each dependent, an unborn child with a detectable heartbeat included
  let nDep : Int := g.household.children.length + pos (intField h "unbornDependents")
  let depEx := gaDependentAmount y * nDep
  -- 48-7-85 and Form 500 Schedule 3: a nonresident's deductions and exemptions by Georgia income over total income
  let nonres := nonresident h
  let src := pos (intField h "gaSourceIncome") + pos (intField h "gaSourceWages")
  let gaIncome := if nonres then min src (pos adjusted) else adjusted
  let ratioNum := if nonres then gaIncome else 1
  let ratioDen := if nonres then max 1 (pos adjusted) else 1
  let dedTotal := divR .halfUp ((deduction + depEx) * ratioNum) ratioDen
  let before := pos (gaIncome - dedTotal)
  -- (b) (14), 48-7-21 (b) (10.1): Georgia NOL of 2018 on at most 80 % of taxable net income; earlier ones in full
  let nolNew := min (pos (intField h "gaNolCarryforward")) (divR .down (before * 80) 100)
  let nolOld := min (pos (intField h "gaNolCarryforwardPre2018")) (before - nolNew)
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
    if boolField h "claimedAsDependent" || agi ≥ 20000 then 0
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
  let nFoster : Int := if hasKey h "adoptedFosterChildren" then pos (intField h "adoptedFosterChildren")
    else if boolField h "adoptedFosterChild" then 1 else 0
  let c3 := take (tax - c1 - c2) (nFoster * (if intField h "fosterAdoptionYearsSinceFinal" < 5 then 6000 else 2000))
  -- 48-7-29.26: rural health care professional, $5,000 a 12 months (repealed 31 December 2029)
  let c4 := take (tax - c1 - c2 - c3)
    (if boolField h "gaRuralHealthCareProfessional" then divR .down (5000 * min 12 (pos (intField h "gaRuralHealthMonths" 12))) 12 else 0)
  -- 48-7-29.27: 2026 on, $250 a qualifying child under 6; a nonresident's prorated by the Schedule 3 ratio
  let under6 : Int := (g.household.children.filter (fun c => c.age < 6)).length
  let ctc0 := if y ≥ 2026 then 250 * under6 else 0
  let c5 := take (tax - c1 - c2 - c3 - c4) (divR .down (ctc0 * ratioNum) ratioDen)
  -- 48-7-28: a resident's tax paid to another state on income there, at most the Georgia tax on a like amount of
  -- taxable income (the rate times that income)
  let otherTax := pos (intField h "otherStateTaxPaid") + pos (intField h "otherStateTax")
  let otherInc := if hasKey h "otherStateIncome" then pos (intField h "otherStateIncome") else taxable
  let c6 := if nonres then 0 else take (tax - c1 - c2 - c3 - c4 - c5) (min otherTax (divR .halfUp (min otherInc taxable * rate) BP))
  -- 48-7-40.26 film credit as declared
  let c7 := take (tax - c1 - c2 - c3 - c4 - c5 - c6) (intField h "gaFilmCredit")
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
  if strField h "usState" != "GA" || !(g.year == 2025 || g.year == 2026) then [] else
  (if g.household.married && (boolField h "filingSeparately" || strField h "filingStatus" == "married_filing_separately") then
    ["1100 incomplete: Georgia married filing separately is not modelled: the federal model files married couples jointly"] else []) ++
  (if (h.getObjValD "entityType") == Json.str "trust" || (h.getObjValD "entityType") == Json.str "estate" then
    ["1100 incomplete: Georgia estates and trusts (48-7-26 (d), 48-7-22) are not modelled for a household line"] else []) ++
  (if nonresident h && !(hasKey h "gaSourceIncome" || hasKey h "gaSourceWages") then
    ["1100 incomplete: Georgia nonresident with no gaSourceIncome / gaSourceWages: all income read as Georgia income"] else []) ++
  (if g.household.married && g.household.adults.length == 2 then
    ["1100 incomplete: Georgia retirement exclusion (48-7-27 (a) (5) (B)) is per spouse; household interest, dividends, gains and rent are split equally between spouses and household retirementIncome is the first adult's"] else [])

end UsGlobal.StatePitB3
