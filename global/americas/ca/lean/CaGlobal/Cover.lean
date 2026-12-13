import CaGlobal.TableAnchors
import CaGlobal.TableAnchorsJul
import CaGlobal.Capital
import CaGlobal.MinimumTax
import CaTax.CwbStatus
import CaGlobal.Corporate
import CaGlobal.Y2026.Pit.Household
import TaxKernel.Keys
import TaxKernel.KeyRead
import CaGlobal.FamilyIds
import CaGlobal.ChargeIds

/-!
# Canada: optional inputs read by the 2025 model and the 2026 key (absent by default)

Income-tax effects are computed on the 1.x household code itself (`hh25`/`hh26`: `CaTax.household` and its 2026 copy,
line for line, with each adult's `Person` adjusted) and booked as the difference to the unadjusted household; benefit
effects are added to the line's `benefits`. A line without the keys below gives the same output as before
(`cover/WA/compat/CA.txt`).

| Key | Provision |
|---|---|
| adult `stockOptionBenefit`, `stockOptionPriceAtFmv`, `stockOptionNonQualified`, `stockOptionCcpc`, `stockOptionSharesSold`, `stockOptionHeldMonths` | ITA s. 7 (1), (1.1), s. 110 (1) (d), (d.1), s. 110.11 |
| adult `fhsaContribution`, `fhsaCarryForward`, `fhsaLifetimeUsed`, `rrspWithdrawal`, `hbpWithdrawal` | ITA s. 146.6 (FHSA: $8,000 a year, $8,000 carry-forward, $40,000 lifetime), s. 146 (8), s. 146.01 |
| adult `flowThroughCee`, `flowThroughMiningExpenditure` | ITA s. 66 (12.6), s. 66.1 (3), s. 127 (5), (9) "flow-through mining expenditure" (15 %) |
| adult `oasPension`, `gisEligible` | ITA s. 56 (1) (a) (i), s. 180.2 (15 % above the threshold); Old Age Security Act ss. 11-13 |
| adult `tfsaIncome` {amount, business}, `tfsaAdvantage`, `rrspNonQualifiedInvestment`, `rrspAdvantage` | ITA s. 146.2 (6), s. 122 (1), s. 207.04, s. 207.05 |
| household `spousalLoan` {income, loanInterest, rateBp, prescribedRateBp, interestPaid} | ITA s. 74.1 (1), s. 74.5 (2), Reg. 4301 (c) |
| household `provinceDec31` ("AB") | Income Tax Regulations s. 2601; Alberta Personal Income Tax Act s. 4 (2025: 8 % to $60,000) |
| household `nonResidentSpouseIncome`, `spouseIncomeReported`; assets[] `region` "BC" | ITA s. 122.6 "adjusted income", s. 122.5; Speculation and Vacancy Tax Act (B.C.) s. 1 "satellite family", s. 4 (3 %) |
| disposals[] `heldDays`, `lifeEvent`, `derivativeForwardAgreement`, `straddleUnrealisedGain`, `fundClassSwitch`, `sameClassSeries`, `newHomeAssignment`, `assignmentConsideration` | ITA s. 12 (12)-(14), s. 40 (2) (b), s. 12 (1) (z.7) and s. 248 (1) "derivative forward agreement", s. 18 (17)-(23), s. 131 (4.1); ETA s. 123 (1), s. 165 (Budget 2022 assignment rule) |
| company `specifiedPartnershipIncome`, `tenEightPolicyInterest`, `interCorporateDividends`, `forgivenDebt`; company line `entityKind` "trust" with `trustDeemedDisposition`, `distributedToBeneficiaries` | ITA s. 125 (1), (7); s. 20 (2.01), s. 248 (1) "10/8 policy"; s. 112 (1), (2.01), (2.3); s. 80 (1), (13); s. 104 (4), (6), s. 122 (1) |
| company.paymentsAbroad[] `armsLength`, `couponStrippingArrangement`, `relatedLenderRateBp` | ITA s. 212 (1) (b), s. 212 (3.94) |
-/

namespace CaGlobal.Cover
open TaxKernel TaxKernel.Global AmerCommon CaGlobal Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP
def nthD (l : List Int) (i : Nat) : Int := l.getD i 0

structure Res where
  tax : Int := 0
  onTax : Int := 0
  ohp : Int := 0
  ben : Int := 0
  social : Int := 0
  socialParts : List Int := []
  employerCpp : Int := 0
  nets : List Int := []
  taxables : List Int := []
  grossUps : List Int := []
  fedBasic : List Int := []
  fedNrtc : List Int := []
  cppEnhanced : List Int := []
  onBasicTax : List Int := []
  onNrtc : List Int := []
  onSurtax : List Int := []
  onPlus : List Int := []
  credits : List Int := []
  eligiblePensions : List Int := [] -- Alberta PIT Act10(1)-(2); existing registered-annuity input convention.
  unusedDividendCredit : List Int := []
  deriving Inhabited

/-- The 1.x household computation of `NS` (`CaTax.household`, the same code line for line) with each adult's `Person`
adjusted by `adj` before the computation and, for benefits, a non-resident cohabiting spouse's income `spouseInc`
(cents) counted in the family's adjusted income (ITA s. 122.6 "adjusted income", s. 122.5). -/
def hh25 (c : HouseholdLine) (adj : Nat → CaTax.Person → CaTax.Person) (spouseInc : Int) : CaTax.HouseholdOut :=
  let o : CaTax.Options := {}
  let y := CaTax.ypFor c.year
  let yb := CaTax.benefitParams c.year
  let ps := (CaTax.toPersons c o).zipIdx.map fun (p, i) => adj i p
  let incs := ps.map fun p => CaTax.income p y
  let spouses := CaTax.isSpouses c
  let ks := CaTax.kids c
  let nk := ks.length
  let nets := incs.map (·.net)
  let familyNet := if spouses then sumInts nets else nets.headD 0
  let hiIdx : Nat := if spouses && (nets.getD 1 0) > (nets.headD 0) then 1 else 0
  let fams : List CaTax.Family := (List.range ps.length).map fun i =>
    { spouseNet := if spouses then some (nets.getD (1 - i) 0) else none
      eligibleDependant := !spouses && i = 0 && nk > 0
      onDependants := if i = hiIdx then nk else 0
      familyNet := if spouses then familyNet else nets.getD i 0
      gifts := if i = hiIdx then CaTax.dol c.charitable else 0 }
  let rows := ((ps.zip incs).zip fams).map fun ((p, inc), f) =>
    ({ p, inc, fed := CaTax.fedTax p inc f y, on := CaTax.onTax p inc f y } : CaTax.PersonOut)
  let afni := (if spouses then familyNet else nets.headD 0) + spouseInc
  let couple := spouses || spouseInc != 0
  let ccbV := CaTax.ccb ks afni yb
  let ocbV := if nk > 0 then CaTax.ocb nk afni yb else 0
  let gstV := if couple then CaTax.gstCredit false nk 0 afni yb
    else sumInts ((List.range ps.length).map fun i =>
      CaTax.gstCredit true (if i = 0 then nk else 0) (nets.getD i 0) (nets.getD i 0) yb
        (i == 0 && (TaxKernel.K.«gstEligibleDependant1181b».optBool c.raw).getD (!spouses && nk > 0)))
  let ostcV := if couple then CaTax.ostc (2 + nk) false afni yb
    else sumInts ((List.range ps.length).map fun i =>
      let k := if i = 0 then nk else 0
      CaTax.ostc (1 + k) (k = 0) (nets.getD i 0) yb)
  -- ITA s. 122.7(1): working income includes "income ... from an office or employment", including non-cash s. 6 benefits.
  let wis := ps.map fun p => pos (p.wages + p.employmentBenefit) + p.se
  -- ITA122.7(1)(c): the co-resident parent alternative also applies to optional income.
  -- Same first-parent reference as ordinary household; only the read 2025/2026 keys.
  -- Source/conditions: owners/CA/cwb_optional_age.json; dependent age/status unchanged.
  let elig : List Bool := ps.mapIdx fun i p =>
    decide (19 ≤ p.age) || ((c.year == 2025 || c.year == 2026) && i == 0 && !c.children.isEmpty)
  let cwbOld := if spouses then CaTax.cwb true wis nets y
    else sumInts ((List.range ps.length).map fun i =>
      if elig.getD i true then CaTax.cwb (i = 0 && nk > 0) [wis.getD i 0] [nets.getD i 0] y else 0)
  -- ITA122.7(1)/(2)/(5)/(10): separate CWB status and under19 dependant facts, both native years.
  let cwbV := CaCwbStatus.calculate c spouses wis nets cwbOld (fun f w a => CaTax.cwb f w a y)
  { persons := rows, fedTax := sumInts (rows.map (·.fed.tax)), cwb := cwbV,
    onTax := sumInts (rows.map (·.on.tax)), ohp := sumInts (rows.map (·.on.ohp)),
    social := sumInts (incs.map (·.social.total)), ccb := ccbV, ocb := ocbV, gst := gstV, ostc := ostcV, afni }

/-- Income tax (federal less CWB, Ontario, health premium) and benefits in dollars, each as the 1.x `out` rounds them;
each person's net income, taxable income, basic federal tax and Ontario tax + premium (cents). -/
def res25 (c : HouseholdLine) (adj : Nat → CaTax.Person → CaTax.Person) (spouseInc : Int) : Res :=
  let h := hh25 c adj spouseInc
  { tax := CaTax.toDollars (h.fedTax - h.cwb) + CaTax.toDollars h.onTax + CaTax.toDollars h.ohp,
    onTax := CaTax.toDollars h.onTax, ohp := CaTax.toDollars h.ohp,
    ben := CaTax.toDollars (h.ccb + h.ocb + h.gst + h.ostc),
    social := CaTax.toDollars h.social, socialParts := h.persons.map (fun p => p.inc.social.total),
    -- CPP Act s. 9(1), (1.1), (1.2): contributions are "in respect of each employee".
    -- Match the existing per-person whole-dollar employer charge when forming the optional delta.
    employerCpp := sumInts (h.persons.map (fun p => divR .down (p.inc.social.base + p.inc.social.enhanced) 100)),
    nets := h.persons.map (·.inc.net), taxables := h.persons.map (·.inc.taxable),
    grossUps := h.persons.map (·.inc.grossUp),
    fedBasic := h.persons.map (·.fed.tax), fedNrtc := h.persons.map (·.fed.nrtc),
    cppEnhanced := h.persons.map (·.inc.social.enhanced),
    onBasicTax := h.persons.map (·.on.basicTax), onNrtc := h.persons.map (·.on.nrtc),
    onSurtax := h.persons.map (·.on.surtax), onPlus := h.persons.map (fun r => r.on.tax + r.on.ohp),
    credits := h.persons.map (fun r => r.inc.social.creditBase),
    eligiblePensions := h.persons.map (fun r => pos r.p.pension), -- APITA10: eligible pension of this individual.
    -- OASA s. 2 income (d), ITA ss. 121, 126(7)(a): credit in excess of federal tax before s. 121.
    unusedDividendCredit := h.persons.map (fun r =>
      pos (r.fed.dtc - pos (r.fed.basicTax - r.fed.nrtc - r.fed.giftCredit))) }

/-- The 1.x household computation of `NS` (`CaTax26.household`, the same code line for line) with each adult's `Person`
adjusted by `adj` before the computation and, for benefits, a non-resident cohabiting spouse's income `spouseInc`
(cents) counted in the family's adjusted income (ITA s. 122.6 "adjusted income", s. 122.5). -/
def hh26 (c : HouseholdLine) (adj : Nat → CaTax26.Person → CaTax26.Person) (spouseInc : Int) : CaTax26.HouseholdOut :=
  let o : CaTax26.Options := {}
  let y := CaTax26.ypFor c.year
  let yb := CaTax26.benefitParams c.year
  let ps := (CaTax26.toPersons c o).zipIdx.map fun (p, i) => adj i p
  let incs := ps.map fun p => CaTax26.income p y
  let spouses := CaTax26.isSpouses c
  let ks := CaTax26.kids c
  let nk := ks.length
  let nets := incs.map (·.net)
  let familyNet := if spouses then sumInts nets else nets.headD 0
  let hiIdx : Nat := if spouses && (nets.getD 1 0) > (nets.headD 0) then 1 else 0
  let fams : List CaTax26.Family := (List.range ps.length).map fun i =>
    { spouseNet := if spouses then some (nets.getD (1 - i) 0) else none
      eligibleDependant := !spouses && i = 0 && nk > 0
      onDependants := if i = hiIdx then nk else 0
      familyNet := if spouses then familyNet else nets.getD i 0
      gifts := if i = hiIdx then CaTax26.dol c.charitable else 0 }
  let rows := ((ps.zip incs).zip fams).map fun ((p, inc), f) =>
    ({ p, inc, fed := CaTax26.fedTax p inc f y, on := CaTax26.onTax p inc f y } : CaTax26.PersonOut)
  let afni := (if spouses then familyNet else nets.headD 0) + spouseInc
  let couple := spouses || spouseInc != 0
  let ccbV := CaTax26.ccb ks afni yb
  let ocbV := if nk > 0 then CaTax26.ocb nk afni yb else 0
  let gstV := if couple then CaTax26.gstCredit false nk 0 afni yb
    else sumInts ((List.range ps.length).map fun i =>
      CaTax26.gstCredit true (if i = 0 then nk else 0) (nets.getD i 0) (nets.getD i 0) yb
        (i == 0 && (TaxKernel.K.«gstEligibleDependant1181b».optBool c.raw).getD (!spouses && nk > 0)))
  let ostcV := if couple then CaTax26.ostc (2 + nk) false afni yb
    else sumInts ((List.range ps.length).map fun i =>
      let k := if i = 0 then nk else 0
      CaTax26.ostc (1 + k) (k = 0) (nets.getD i 0) yb)
  -- ITA s. 122.7(1): working income includes "income ... from an office or employment", including non-cash s. 6 benefits.
  let wis := ps.map fun p => pos (p.wages + p.employmentBenefit) + p.se
  -- ITA122.7(1)(c): the co-resident parent alternative also applies to optional income.
  -- Same first-parent reference as ordinary household; only the read 2025/2026 keys.
  -- Source/conditions: owners/CA/cwb_optional_age.json; dependent age/status unchanged.
  let elig : List Bool := ps.mapIdx fun i p =>
    decide (19 ≤ p.age) || ((c.year == 2025 || c.year == 2026) && i == 0 && !c.children.isEmpty)
  let cwbOld := if spouses then CaTax26.cwb true wis nets y
    else sumInts ((List.range ps.length).map fun i =>
      if elig.getD i true then CaTax26.cwb (i = 0 && nk > 0) [wis.getD i 0] [nets.getD i 0] y else 0)
  -- ITA122.7(1)/(2)/(5)/(10): separate CWB status and under19 dependant facts, both native years.
  let cwbV := CaCwbStatus.calculate c spouses wis nets cwbOld (fun f w a => CaTax26.cwb f w a y)
  { persons := rows, fedTax := sumInts (rows.map (·.fed.tax)), cwb := cwbV,
    onTax := sumInts (rows.map (·.on.tax)), ohp := sumInts (rows.map (·.on.ohp)),
    social := sumInts (incs.map (·.social.total)), ccb := ccbV, ocb := ocbV, gst := gstV, ostc := ostcV, afni }

/-- Income tax (federal less CWB, Ontario, health premium) and benefits in dollars, each as the 1.x `out` rounds them;
each person's net income, taxable income, basic federal tax and Ontario tax + premium (cents). -/
def res26 (c : HouseholdLine) (adj : Nat → CaTax26.Person → CaTax26.Person) (spouseInc : Int) : Res :=
  let h := hh26 c adj spouseInc
  { tax := CaTax26.toDollars (h.fedTax - h.cwb) + CaTax26.toDollars h.onTax + CaTax26.toDollars h.ohp,
    onTax := CaTax26.toDollars h.onTax, ohp := CaTax26.toDollars h.ohp,
    ben := CaTax26.toDollars (h.ccb + h.ocb + h.gst + h.ostc),
    social := CaTax26.toDollars h.social, socialParts := h.persons.map (fun p => p.inc.social.total),
    -- CPP Act s. 9(1), (1.1), (1.2): contributions are "in respect of each employee".
    -- Match the existing per-person whole-dollar employer charge when forming the optional delta.
    employerCpp := sumInts (h.persons.map (fun p => divR .down (p.inc.social.base + p.inc.social.enhanced) 100)),
    nets := h.persons.map (·.inc.net), taxables := h.persons.map (·.inc.taxable),
    grossUps := h.persons.map (·.inc.grossUp),
    fedBasic := h.persons.map (·.fed.tax), fedNrtc := h.persons.map (·.fed.nrtc),
    cppEnhanced := h.persons.map (·.inc.social.enhanced),
    onBasicTax := h.persons.map (·.on.basicTax), onNrtc := h.persons.map (·.on.nrtc),
    onSurtax := h.persons.map (·.on.surtax), onPlus := h.persons.map (fun r => r.on.tax + r.on.ohp),
    credits := h.persons.map (fun r => r.inc.social.creditBase),
    eligiblePensions := h.persons.map (fun r => pos r.p.pension), -- APITA10: eligible pension of this individual.
    -- OASA s. 2 income (d), ITA ss. 121, 126(7)(a): credit in excess of federal tax before s. 121.
    unusedDividendCredit := h.persons.map (fun r =>
      pos (r.fed.dtc - pos (r.fed.basicTax - r.fed.nrtc - r.fed.giftCredit))) }

/-! ## Inputs of one adult -/

def adultsOf (c : HouseholdLine) : List Json := arr (c.raw.getObjValD TaxKernel.K.«adults».name)
/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company (absent: the law of the tax year) -/
def lawAsOf (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) "9999-12-31"))
def lawBeforeD (g : CanonGlobal) (d : String) : Bool := decide (lawAsOf g < d)
/-- a record carries the line's `lawAsOf` (only when the line gives one) -/
def withLaw (g : CanonGlobal) (r : Json) : Json :=
  if lawAsOf g == "9999-12-31" then r else match r with | .obj _ => r.setObjVal! TaxKernel.K.«lawAsOf».name (Json.str (lawAsOf g)) | _ => r
def recBefore (r : Json) (x : String) : Bool := decide (TaxKernel.K.«lawAsOf».str r "9999-12-31" < x)
def disposalsJ (g : CanonGlobal) : List Json := (arr (g.raw.getObjValD TaxKernel.K.«disposals».name)).map (withLaw g)

/-- ITA ss. 7(1), 110(1)(d)(i.1),(ii),(d.1), 110.11, held official I-3.3.txt
current 2026-10-29, SHA256 23e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e:
"an amount equal to 1/2 of the amount of the benefit" applies only when the
security and grant-price or CCPC holding conditions hold. The ordinary branch
checks the explicit fair-market-value grant-price flag; the CCPC branch checks
sale and at least 24 months ("within two years" is excluded in (d.1)(ii)).
`stockOptionDeductionConditionsMet` declares the other applicable prescribed-share,
arm's-length, agreement, and employer facts. Missing declarations give no deduction.
The non-qualified portion has no deduction; s.7(1.1) defers the CCPC inclusion
until sale. These conditions apply to both 2025 and 2026. -/
def stockOption (a : Json) : Int × Int :=
  let b := pos (TaxKernel.K.«stockOptionBenefit».int a)
  let ccpc := TaxKernel.K.«stockOptionCcpc».bool a
  let incl := if ccpc && !TaxKernel.K.«stockOptionSharesSold».bool a then 0 else b
  let nq := min incl (pos (TaxKernel.K.«stockOptionNonQualified».int a))
  let ok := TaxKernel.K.«stockOptionDeductionConditionsMet».bool a &&
    (TaxKernel.K.«stockOptionPriceAtFmv».bool a || (ccpc && TaxKernel.K.«stockOptionHeldMonths».int a 0 ≥ 24))
  (incl, if ok then divR .down (incl - nq) 2 else 0)

/-- ITA s. 146.6: FHSA contributions deductible up to the participation room ($8,000 a year plus up to $8,000 carried
forward) and $40,000 over the lifetime. -/
def fhsaDeduction (a : Json) : Int :=
  min (pos (TaxKernel.K.«fhsaContribution».int a))
    (min (8000 + min 8000 (pos (TaxKernel.K.«fhsaCarryForward».int a))) (pos (40000 - TaxKernel.K.«fhsaLifetimeUsed».int a)))

/-- Income Tax Act s. 66.1 (3) (a) (Justice Laws consolidation of 29 October 2026): a taxpayer that is not a
principal-business corporation "may ... deduct such amount as the taxpayer claims not exceeding ... the taxpayer's
cumulative Canadian exploration expense at the end of the year"; s. 66.1 (6): the cumulative expense is the expense
incurred (s. 66 (12.61): renounced expense is the shareholder's) less the amounts deducted in earlier years. Adult
keys: `flowThroughCee` (renounced to the investor in the year), `cceeOpening` (the cumulative expense carried in from
earlier years) and `cceeClaim` (the amount claimed; absent or 0: the whole pool, as before). -/
def cceeDeduction (a : Json) : Int :=
  let pool := pos (TaxKernel.K.«flowThroughCee».int a) + pos (TaxKernel.K.«cceeOpening».int a)
  let claim := pos (TaxKernel.K.«cceeClaim».int a)
  if claim > 0 then min claim pool else pool

/-- Ordinary income added to an adult (dollars; negative: a deduction). -/
def ordinary (a : Json) : Int :=
  let (incl, ded) := stockOption a
  incl - fhsaDeduction a + pos (TaxKernel.K.«rrspWithdrawal».int a) - cceeDeduction a
  + pos (TaxKernel.K.«oasPension».int a) + pos (TaxKernel.K.«companyCarStandbyBenefit».int a)

/-- s. 127 (5), (9): 15 % of flow-through mining expenditure renounced to the investor, a federal credit (cents). -/
def metc (a : Json) : Int := 15 * pos (TaxKernel.K.«flowThroughMiningExpenditure».int a)

/-! ## Disposals read by the optional inputs -/

def housingKind (d : Json) : Bool := ["home", "realEstate", "land"].contains (TaxKernel.K.«kind».str d)
def gainOf (d : Json) : Int := TaxKernel.K.«proceeds».int d - TaxKernel.K.«cost».int d - TaxKernel.K.«costs».int d
/-- s. 12 (12)-(14): a housing unit (or the right to acquire one) held less than 365 days is business inventory, its
gain fully taxable and not a principal residence, unless a life event of s. 12 (14) occurred. -/
def flipped (d : Json) : Bool :=
  TaxKernel.K.«heldDays».has d && TaxKernel.K.«heldDays».int d < 365 && (housingKind d || TaxKernel.K.«newHomeAssignment».bool d) && !TaxKernel.K.«lifeEvent».has d
  && !TaxKernel.K.«flippingRuleBefore2023».bool d && !TaxKernel.K.«assignmentRuleBefore2022».bool d
/-- s. 12 (1) (z.7), s. 248 (1) "derivative forward agreement": the return is ordinary income. -/
def dfa (d : Json) : Bool := TaxKernel.K.«derivativeForwardAgreement».bool d && !(TaxKernel.K.«dfaRuleBefore2013».bool d || recBefore d "2013-03-21")
/-- s. 131 (4.1): a switch between classes of a mutual fund corporation is a disposition at fair market value, except
between series of the same class. -/
def rollover (d : Json) : Bool := TaxKernel.K.«fundClassSwitch».bool d && (TaxKernel.K.«sameClassSeries».bool d || TaxKernel.K.«fundSwitchRuleBefore2017».bool d || recBefore d "2017-01-01")
def handled (d : Json) : Bool := flipped d || dfa d || rollover d

/-- Ordinary income from disposals for adult `i` (dollars). -/
def dispOrdinary (g : CanonGlobal) (i : Nat) : Int :=
  isum (((disposalsJ g).filter fun d => (flipped d || dfa d) && TaxKernel.K.«person».int d 0 == (i : Int)).map gainOf)

/-- The capital-gains family runs on the disposals not handled here; a straddle loss is deferred to the extent of the
unrecognised gain on the offsetting position (s. 18 (17)-(23)). -/
def forCapital (g : CanonGlobal) : CanonGlobal :=
  let ds := disposalsJ g
  if ds.length != g.disposals.length || !(ds.any fun d => handled d || TaxKernel.K.«straddleUnrealisedGain».has d) then g else
  { g with disposals := ((g.disposals.zip ds).filter (fun (_, d) => !handled d)).map fun (x, d) =>
      if TaxKernel.K.«straddleUnrealisedGain».has d && !(TaxKernel.K.«straddleRuleBefore2017».bool d || recBefore d "2017-03-22") && x.gain < 0 then
        { x with cost := x.cost - min (-x.gain) (pos (TaxKernel.K.«straddleUnrealisedGain».int d)) } else x }

/-! ## The adjusted household -/

def spousalShift (c : HouseholdLine) : Int × Int :=
  let s := c.raw.getObjValD TaxKernel.K.«spousalLoan».name
  if !TaxKernel.K.«spousalLoan».has c.raw then (0, 0) else
  let valid := TaxKernel.K.«rateBp».int s ≥ TaxKernel.K.«prescribedRateBp».int s && TaxKernel.K.«interestPaid».bool s
  let moved := if valid then pos (TaxKernel.K.«loanInterest».int s) else pos (TaxKernel.K.«income».int s)
  (moved * 100, TaxKernel.K.«lender».int s 0)

def spouseIncome (c : HouseholdLine) : Int := 100 * pos (TaxKernel.K.«nonResidentSpouseIncome».int c.raw)

def keyedC (c : HouseholdLine) : Bool :=
  (adultsOf c).any (fun a => ["stockOptionBenefit", "companyCarStandbyBenefit", "fhsaContribution", "rrspWithdrawal", "hbpWithdrawal", "flowThroughCee",
    "oasPension", "gisEligible", "tfsaIncome", "tfsaAdvantage", "rrspNonQualifiedInvestment", "rrspAdvantage",
    "investmentLoanInterest"].any (has a ·))
  || (adultsOf c).any (fun a => TaxKernel.K.«rrspPreviouslyUndeductedPremiums».int a > 0)
  -- ITA s. 20(1)(c)(i): a qualifying interest expense activates the annual income-tax deduction.
  || TaxKernel.K.«investmentLoanInterest».has c.raw || TaxKernel.K.«spousalLoan».has c.raw || TaxKernel.K.«provinceDec31».has c.raw || TaxKernel.K.«nonResidentSpouseIncome».has c.raw || TaxKernel.K.«inclusionRateProposal2024».has c.raw

def keyed (g : CanonGlobal) : Bool :=
  keyedC g.household || (disposalsJ g).any (fun d => handled d || TaxKernel.K.«straddleUnrealisedGain».has d || TaxKernel.K.«newHomeAssignment».bool d)
  || (g.entity == .company && (["specifiedPartnershipIncome", "tenEightPolicyInterest", "interCorporateDividends", "forgivenDebt",
       "trustDeemedDisposition"].any (has (co g) ·) || TaxKernel.K.«entityKind».str g.raw == "trust"
       || (arr ((co g).getObjValD TaxKernel.K.«paymentsAbroad».name)).any (fun p => TaxKernel.K.«armsLength».has p || TaxKernel.K.«couponStrippingArrangement».has p)))

/-- ITA38(a), ordinary gains in 2025 and 2026: "is 1/2 of the taxpayer's capital gain".
The legacy proposal field cannot change enacted inclusion; the existing statutory
exceptions and minimum-tax rules remain separate. Official ITA current 2026-10-29:
https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html,
SHA256 23e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e.
CRA2025 Schedule3 line23 "Inclusion rate x 50%":
https://www.canada.ca/content/dam/cra-arc/formspubs/pbg/5000-s3/5000-s3-25e.pdf,
SHA256 ec701834cf36e16319a2d44cd208819f1508ca6a80ec9b95110dc481cdeaabc1. -/
def propExtra (_c : HouseholdLine) (_cg : Int) : Int := 0

/-- ITA146(5)(a)-(b), both2025/2026: eligible premiums paid after1990 and before the
60-day deadline may be claimed except amounts previously deducted or otherwise excluded.
Official https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html, held ca/law/I-3.3.txt,
current2026-10-29, SHA25623e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e:
"a premium paid by the taxpayer after1990"; "other than the portion ... deducted ... for a preceding taxation year".
`rrspPriorPremiumsEligible1465` declares own registered-plan/annuitant/deadline facts and all
146(5)(a)(i)-(v) exclusions resolved. `rrspPreviouslyUndeductedPremiums` is the remaining
eligible paid balance. `rrspRemainingDeductionLimit` is room after current deductions and
employer PRPP contributions, with146(1) prior-income/PA/PSPA/PAR adjustments already resolved.
`rrspPriorPremiumsClaim` defaults to the full eligible balance, capped by that remaining room.
Monthly PartX.1 excess-contribution tax and automatic cross-record balance transfer are separate. -/
def rrspPriorDeduction (year : Nat) (a : Json) : Int :=
  if (year != 2025 && year != 2026) || !TaxKernel.K.«rrspPriorPremiumsEligible1465».bool a then 0 else
    let available := pos (TaxKernel.K.«rrspPreviouslyUndeductedPremiums».int a)
    min (min available (pos (TaxKernel.K.«rrspPriorPremiumsClaim».int a available)))
      (pos (TaxKernel.K.«rrspRemainingDeductionLimit».int a))

/-- ITA s. 18(11)(j), both 2025 and 2026: "no amount is deductible under paragraph
20(1)(c) ..." when borrowed money is used for "making a contribution under a TFSA".
ITA s. 20(1)(c)(i) also excludes borrowed money used to acquire property whose income
would be exempt. `investmentLoanInterestUse = tfsa` declares this use of the funds;
`privateResidence` or `personal` declares a private expense excluded by ITA 18(1)(h).
An absent use retains the existing income-producing-property input convention.
Official https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html, held
ca/law/I-3.3.txt, current 2026-10-29, SHA256
23e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e.
ITA ss. 12(1)(c), 20(1)(c)(i), both 2025/2026: "received or receivable by the
 taxpayer ... as ... interest" and "pursuant to a legal obligation to pay interest on ...
 borrowed money used for the purpose of earning income from a business or property".
 Adult `investmentLoanInterest` amounts declare each borrower's own expense; if any
 adult supplies one, those amounts take precedence over the household total. A household
 total is attributable without a per-borrower declaration only for a sole adult.
 ITA20(1): "in computing a taxpayer's income ... wholly applicable to that source";
 ITA18(1)(a),67 also require that taxpayer's income purpose and a reasonable expense.
 Undeclared multi-adult allocation is unpriced, for both2025/2026. Official
 I-3.3 FullText URL, version and hash above. -/
def investmentLoanDeduction (c : HouseholdLine) (i : Nat) : Int :=
  let ads := adultsOf c
  let a := ads.getD i Json.null
  let individuallyDeclared := ads.any (fun p => TaxKernel.K.«investmentLoanInterest».has p)
  let amount := if individuallyDeclared then pos (TaxKernel.K.«investmentLoanInterest».int a)
    else if ads.length == 1 && i == 0 then pos (TaxKernel.K.«investmentLoanInterest».int c.raw) else 0 -- ITA20(1)(c)(i): each borrower's own interest.
  let use := if TaxKernel.K.«investmentLoanInterestUse».has a then TaxKernel.K.«investmentLoanInterestUse».str a
    else TaxKernel.K.«investmentLoanInterestUse».str c.raw
  -- ITA ss. 18(1)(h), 20(1)(c)(i), 2025/2026: personal residence interest is
  -- not "borrowed money used for the purpose of earning income from a business or property".
  if use == "tfsa" || use == "TFSA" || use == "privateResidence" || use == "personal" then 0 else amount

def resOf (y : Nat) (c : HouseholdLine) (adj : Nat → Int → Int → Int) (spouseInc : Int) (prop : Bool := false) (recovery : List Int := []) : Res :=
  let ex (cg : Int) : Int := if prop then propExtra c cg else 0
  if y ≥ 2026 then
    res26 { c with year := 2026 } (fun i p =>
      let so := if prop then stockOption ((adultsOf c).getD i Json.null) else (0, 0)
      let cb := if prop then pos (intField ((adultsOf c).getD i Json.null) "companyCarStandbyBenefit") else 0
      { p with rent := adj i p.rent 0 + ex p.capitalGains, interest := adj i p.interest 1,
               employmentBenefit := 100 * (so.1 + cb), divisionCDeduction := 100 * so.2,
               -- ITA s. 20(1)(c)(i): each borrower's qualifying interest reduces net income, not pensionable wages.
               netIncomeDeduction := 100 * (recovery.getD i 0 + (if prop then investmentLoanDeduction c i else 0)
                 + (if prop then rrspPriorDeduction c.year ((adultsOf c).getD i Json.null) else 0)) }) spouseInc
  else res25 c (fun i p =>
      let so := if prop then stockOption ((adultsOf c).getD i Json.null) else (0, 0)
      let cb := if prop then pos (intField ((adultsOf c).getD i Json.null) "companyCarStandbyBenefit") else 0
      { p with rent := adj i p.rent 0 + ex p.capitalGains, interest := adj i p.interest 1,
               employmentBenefit := 100 * (so.1 + cb), divisionCDeduction := 100 * so.2,
               -- ITA s. 20(1)(c)(i): each borrower's qualifying interest reduces net income, not pensionable wages.
               netIncomeDeduction := 100 * (recovery.getD i 0 + (if prop then investmentLoanDeduction c i else 0)
                 + (if prop then rrspPriorDeduction c.year ((adultsOf c).getD i Json.null) else 0)) }) spouseInc

/-- The adjustment: field 0 (rent, ordinary income) and field 1 (interest), cents. -/
def adjOf (g : CanonGlobal) : Nat → Int → Int → Int := fun i x f =>
  let c := g.household
  let a := (adultsOf c).getD i Json.null
  if f == 0 then x + 100 * (ordinary a + dispOrdinary g i)
  else
    let (m, lender) := spousalShift c
    if m == 0 || c.adults.length != 2 then x else if (i : Int) == lender then x + m else x - m

def plainAdj : Nat → Int → Int → Int := fun _ x _ => x

/-! ## Alberta (residence on 31 December, Reg. 2601) -/

def abSched (y : Nat) : Schedule :=
  if y ≥ 2026 then Schedule.ofList [(0, 800), (6120000, 1000), (15425900, 1200), (18511100, 1300), (24681300, 1400), (37022000, 1500)]
  else Schedule.ofList [(0, 800), (6000000, 1000), (15123400, 1200), (18148100, 1300), (24197400, 1400), (36296100, 1500)]
/-- Alberta tax of one person (cents): the 2025-2026 tariff less 8 % of the basic personal amount ($22,323; 2026 $22,769)
and the CPP/EI credit base, plus the 2 % supplemental credit on credit amounts above $60,000. -/
def abTax (y : Nat) (taxable creditBase eligibleDividendGrossUp : Int) (eligiblePension : Int := 0) : Int :=
  -- APITA4: "2025 taxation year and subsequent taxation years is 8%";10(1): "A x B",
  -- B is the lesser of the annual cap and eligible pension;10(2) imports ITA118(7)-(8).
  -- Official TD1AB2025 line3: "enter whichever is less: $1,719 or your estimated annual pension";
  -- TD1AB2026 line3: "enter whichever is less: $1,753 or your estimated annual pension".
  -- https://www.canada.ca/content/dam/cra-arc/formspubs/pbg/td1ab/td1ab-{25,26}e.pdf
  -- Held jobs/owncab/td1ab_{2025,2026}.pdf; URL/year/SHA256 in corresponding .json.
  let pensionBase := min (if y == 2026 then 175300 else 171900) (pos eligiblePension)
  let amt := (if y ≥ 2026 then 2276900 else 2232300) + creditBase + pensionBase
  let beforeDividendCredit := pos ((abSched y).tax {} (pos taxable) - bp amt 800 - bp (pos (amt - 6000000)) 200)
  -- Alberta Personal Income Tax Act s. 21(c)(ii), 2021 and subsequent years: ITA s. 121(b) "6/11"
  -- is read as "227/770" on the eligible-dividend gross-up; the credit cannot exceed tax payable.
  pos (beforeDividendCredit - divR .halfUp (227 * pos eligibleDividendGrossUp) 770)

/-! ## The family -/

def oasThreshold (y : Nat) : Int := if y ≥ 2026 then 95323 else 93454

/-- OAS Act ss. 11-13 (single, not a couple): GIS for the July 2026 - June 2027 period (base year 2025: $1,138.90 a
month, nil from $23,112): the basic part reduced by $1 for each $2 of income and the top-up by $1 for each $4 of income
above $2,000; income excludes the OAS pension. OASA s. 2 income (a), (b), (b.1): employment and positive
self-employment earnings are reduced by CPP/EI contributions before the exemption; (b.1)(i) says "the lesser of
$5,000 and the combined amount", and (ii) says "the lesser of $5,000 and half of the amount by which the combined
amount exceeds $5,000". This structure applies to benefits after June 2020, including the 2025 and 2026 keys. -/
def gis (netDollars oas combinedEarned : Int) : Int :=
  let ex := min (pos combinedEarned) 5000 + divR .down (min (pos (combinedEarned - 5000)) 10000) 2
  let i := pos (netDollars - oas - ex)
  pos (11556 - divR .down i 2) + pos (2111 - divR .down (pos (i - 2000)) 4)

/-- OASA ss. 2, 10, 12(6)(a), 14 (2025 and 2026): supplied annual income after ALL
s. 2 adjustments, including the employment exclusion and unused-dividend-credit deduction.
`gisBaseYearIncome` maps calendar-year strings to whole CAD statutory income, not ITA net income.
Official ss. 10/12/14, current 2026-11-12, held in jobs/owncab/oasa_section*.html;
s. 10: "the last calendar year ending before the current payment period";
s. 12(6)(a): "one-twelfth of the income ... for the base calendar year".
The Jan-June half uses y-2 and July-Dec uses y-1. A s. 14 special estimate or partial OAS pension
is outside scope. Quarterly amounts below the top-up cut-off or at/above the overall cut-off
are computed from the official tables; the intervening income band remains approximate. -/
def gisIncomeYear (a : Json) (year : Nat) : Option Int :=
  match ((a.getObjValD TaxKernel.K.«gisBaseYearIncome».name).getObjValD (toString year)).getInt? with
  | .ok income => some (pos income)
  | .error _ => none

/-- OASA12(2),12.1(3): indexed quarter maxima and published income cut-offs.
Official ESDC "Maximum Benefit Amounts and Related Figures", each of eight2025/2026 quarters;
https://www.canada.ca/en/employment-social-development/programs/pensions/pension/statistics/
{year}-quarterly-{quarter}.html. Held copies, actual URLs, dates and SHA256:
jobs/owncab/gis_quarter_sources.json. Full OAS, single, full-year reference recipient. -/
def gisQuarterRates (y : Nat) : List (Int × Int × Int) :=
  if y == 2025 then [
    -- january-march: ESDC Single person who receives an OAS pension $1,086.88 $22,056 $10,112 (maximum / income cut-off / top-up cut-off).
    (108688, 22056, 10112),
    -- april-june: ESDC Single person who receives an OAS pension $1,086.88 $22,056 $10,112 (maximum / income cut-off / top-up cut-off).
    (108688, 22056, 10112),
    -- july-september: ESDC Single person who receives an OAS pension $1,097.75 $22,272 $10,208 (maximum / income cut-off / top-up cut-off).
    (109775, 22272, 10208),
    -- october-december: ESDC Single person who receives an OAS pension $1,105.43 $22,440 $10,256 (maximum / income cut-off / top-up cut-off).
    (110543, 22440, 10256)]
  else if y == 2026 then [
    -- january-march: ESDC Single person who receives an OAS pension $1,108.74 $22,488 $10,256 (maximum / income cut-off / top-up cut-off).
    (110874, 22488, 10256),
    -- april-june: ESDC Single person who receives an OAS pension $1,109.85 $22,512 $10,256 (maximum / income cut-off / top-up cut-off).
    (110985, 22512, 10256),
    -- july-september: ESDC Single person who receives an OAS pension $1,123.17 $22,800 $10,352 (maximum / income cut-off / top-up cut-off).
    (112317, 22800, 10352),
    -- october-december: ESDC Single person who receives an OAS pension $1,138.90 $23,112 $10,496 (maximum / income cut-off / top-up cut-off).
    (113890, 23112, 10496)]
  else []

/-- OASA12(5)-(6): monthly base income rounded to the "next lower multiple of two dollars",
then D/2; OASA12.1(1)(a): income above$2000 /12 rounded to "next lower multiple of four dollars",
then C/4. Hence whole-CAD reductions are floor(income/24) and floor((income-2000)/48).
Below the published top-up cut-off both components remain payable. At/above the overall
cut-off both are zero. The intervening band needs the separate indexed top-up maximum. -/
def gisQuarterCents (income : Int) (q : Int × Int × Int)
    (baseMaximum : Option Int := none) : Option Int :=
  let (maximum, cutoff, topupCutoff) := q
  if income ≥ cutoff then some 0
  else match baseMaximum with
    | some basic =>
      -- OASA ss. 12(5)-(6), 12.1(1)(a): apply each monthly reduction to its own component.
      some (pos (basic - 100 * divR .down (pos income) 24)
        + pos (maximum - basic - 100 * divR .down (pos (income - 2000)) 48))
    | none =>
      if income < topupCutoff then
        some (pos (maximum - 100 * (divR .down (pos income) 24 + divR .down (pos (income - 2000)) 48)))
      else none

def gisExactPaymentYearCents (y : Nat) (a : Json) : Option Int := do
  if (y != 2025 && y != 2026) || TaxKernel.K.«gisSection14Estimate».bool a || TaxKernel.K.«gisPartialOasPension».bool a then none else
    let first ← gisIncomeYear a (y - 2)
    let second ← gisIncomeYear a (y - 1)
    let qs := gisQuarterRates y
    let q1 ← gisQuarterCents first (qs.getD 0 default)
    let q2 ← gisQuarterCents first (qs.getD 1 default)
    let q3 ← gisQuarterCents second (qs.getD 2 default)
    -- ESDC Table 1, October-December 2026: "t1income_from" 12000, "t1income_to" 12023.99,
    -- "t1gistotal" 462.49. OASA 12(5): the monthly reduction is 500, so the basic maximum is 962.49.
    -- The published combined maximum 1138.90 implies the separate top-up 176.41 (OASA 12.1).
    -- https://open.canada.ca/data/en/dataset/dfa4daf1-669e-4514-82cd-982f27707ed0
    -- Official 2026Q4 CSV SHA256 2dfe0d750a2222382aefbbad433b7c13d136f1a9a0a69d57b41449d0a6ada12c.
    -- Earlier quarter-specific maxima remain unread; no 2026Q4 amount is carried into 2025.
    let q4 ← gisQuarterCents second (qs.getD 3 default) (if y == 2026 then some 96249 else none)
    pure (3 * (q1 + q2 + q3 + q4)) -- Three monthly payments in each OASA2 payment quarter.

def gisPaymentYear (y : Nat) (a : Json) : Option Int := do
  if TaxKernel.K.«gisSection14Estimate».bool a || TaxKernel.K.«gisPartialOasPension».bool a then none else
    let first ← gisIncomeYear a (y - 2)
    let second ← gisIncomeYear a (y - 1)
    match gisExactPaymentYearCents y a with
    | some cents => pure (divR .halfUp cents 100)
    | none => pure (divR .halfUp (gis first 0 0 + gis second 0 0) 2)

def citTotal (co : Company) (dp : Int) : Int :=
  let c := { co with profit := co.profit + dp }
  (Corporate.federal c).citTax c + (Corporate.ontario c).citTax c

/-- Trust tax: s. 122 (1) 33 % federal; Ontario at the top rate (13.16 %) with its surtax (20 % and 36 % of the basic tax
above $5,710 and $7,307). -/
def trustTax (ti : Int) : Int :=
  let on := bp ti 1316
  bp ti 3300 + on + bp (pos (on - 5710)) 2000 + bp (pos (on - 7307)) 3600

def companyCharges (y : Nat) (g : CanonGlobal) : List Charge :=
  let c := co g
  let cp := g.company
  let ccpc := Corporate.isCcpc cp
  let sbd := if !ccpc || !TaxKernel.K.«specifiedPartnershipIncome».has c || TaxKernel.K.«sbdRulesBefore2016».bool c || lawBeforeD g "2016-03-22" then 0 else
    let s := c.getObjValD TaxKernel.K.«specifiedPartnershipIncome».name
    let allowed := min 500000 (pos (cp.profit - TaxKernel.K.«income».int s) + pos (TaxKernel.K.«businessLimitShare».int s))
    bp (pos (min cp.profit 500000 - allowed)) 1430
  let addBack := if TaxKernel.K.«tenEightRuleBefore2014».bool c || lawBeforeD g "2014-01-01" then 0 else pos (TaxKernel.K.«tenEightPolicyInterest».int c)
  let icd := c.getObjValD TaxKernel.K.«interCorporateDividends».name
  let old := TaxKernel.K.«dividendRulesBefore2019».bool c || lawBeforeD g "2019-05-01"
  let ded := if !TaxKernel.K.«interCorporateDividends».has c || (!old && (TaxKernel.K.«syntheticEquity».bool icd || (TaxKernel.K.«markToMarket».bool icd && y ≥ 2024 && !lawBeforeD g "2024-01-01"))) then 0
             else pos (TaxKernel.K.«amount».int icd)
  let fd := c.getObjValD TaxKernel.K.«forgivenDebt».name
  let incl := if !TaxKernel.K.«forgivenDebt».has c || TaxKernel.K.«inBankruptcy».bool fd then 0
              else divR .down (pos (TaxKernel.K.«amount».int fd - TaxKernel.K.«attributesReduced».int fd)) 2
  let d := citTotal cp (addBack + incl - ded) - citTotal cp 0
  (if sbd == 0 then [] else [flatCharge .cit "Federal and Ontario CIT: small business deduction on specified partnership income" sbd
      (statute := "ITA s. 125 (1) (a) (i), (7) 'specified partnership income', 'specified partnership business limit': the partner's share of the partnership's $500,000 only (federal 15 % - 9 %, Ontario 11.5 % - 3.2 %)")])
  ++ (if d == 0 then [] else [flatCharge .cit "Federal and Ontario CIT on the optional inputs" d (base := addBack + incl - ded)
      (statute := s!"ITA s. 20 (2.01) and s. 248 (1) '10/8 policy' (interest {addBack} not deductible); s. 112 (1) deduction {ded} (denied by s. 112 (2.3) synthetic equity / dividend rental arrangements and s. 112 (2.01) mark-to-market property after 2023); s. 80 (13) one half of the forgiven amount {incl} (s. 80 (1): nil in bankruptcy)")])

def trustCharges (g : CanonGlobal) : List Charge :=
  let c := co g
  let dd := c.getObjValD TaxKernel.K.«trustDeemedDisposition».name
  let gain := if TaxKernel.K.«trustDeemedDisposition».has c then divR .down (pos (TaxKernel.K.«fmv».int dd - TaxKernel.K.«cost».int dd)) 2 else 0
  let ti := pos (g.company.profit - pos (TaxKernel.K.«distributedToBeneficiaries».int c)) + gain
  [flatCharge .pit "Income tax of a trust (federal + Ontario)" (trustTax ti) (base := ti)
    (statute := "ITA s. 104 (2), (6) (amounts paid to beneficiaries deducted), s. 104 (4) (deemed disposition at fair market value on each 21st anniversary; 1/2 inclusion, s. 38 (a)), s. 122 (1) (33 %); Taxation Act, 2007 (Ont.) trust rate 13.16 % and surtax")]

def whtCharges (g : CanonGlobal) : List Charge :=
  (arr ((co g).getObjValD TaxKernel.K.«paymentsAbroad».name)).zipIdx.map fun (p, i) =>
    let amt := pos (TaxKernel.K.«amount».int p)
    let kind := TaxKernel.K.«kind».str p
    let r := if kind == "interest" then
        (if TaxKernel.K.«couponStrippingArrangement».bool p && !(TaxKernel.K.«couponRuleBefore2022».bool p || lawBeforeD g "2022-04-07") then TaxKernel.K.«relatedLenderRateBp».int p 2500
         else if TaxKernel.K.«armsLength».bool p then 0 else 2500)
      else if kind == "services" && TaxKernel.K.«armsLength».bool p then 0 else 2500
    charge .incomeOther "Part XIII tax" amt id (fun x => bp x r) (event := s!"payment {i + 1} ({kind})") (bearer := .withheld) (chargeId := some CaGlobal.ChargeIds.PartXiii)
      (statute := "ITA s. 212 (1) (b): interest to an arm's-length non-resident exempt unless participating; s. 212 (3.94): interest on a coupon stripping arrangement taxed as if paid to the non-arm's-length lender; s. 212 (1) (a), (2), (4): 25 %")

def hstAssignment (g : CanonGlobal) : List Charge :=
  ((disposalsJ g).zipIdx.filter fun (d, _) => TaxKernel.K.«newHomeAssignment».bool d && !TaxKernel.K.«assignmentRuleBefore2022».bool d).map fun (d, i) =>
    let x := pos (TaxKernel.K.«assignmentConsideration».int d (gainOf d))
    charge .vat "HST on the assignment of a new-home purchase agreement" x id (fun b => bp b 1300) (event := s!"disposal {i + 1}") (onDisposal := true)
      (statute := "ETA s. 123 (1) 'residential complex', 'builder' as amended (Budget 2022, from 7 May 2022): the assignment of an agreement of purchase and sale of a new home is a taxable supply; s. 165 (1)-(2), Sch. VIII (13 % in Ontario)")

def svt (g : CanonGlobal) (r : Res) : List Charge :=
  let c := g.household
  if !TaxKernel.K.«nonResidentSpouseIncome».has c.raw || TaxKernel.K.«spouseIncomeReported».bool c.raw then [] else
  let reported := isum r.nets
  let satellite := spouseIncome c > reported
  if !satellite then [] else
  ((arr (g.raw.getObjValD TaxKernel.K.«assets».name)).zipIdx.filter fun (a, _) => (TaxKernel.K.«region».str a).startsWith "BC" && TaxKernel.K.«kind».str a == "home").map fun (a, i) =>
    let v := pos (TaxKernel.K.«assessed».int a (TaxKernel.K.«value».int a))
    charge .propertyRecurrent "Speculation and vacancy tax (B.C.)" v id (fun b => bp b 300) (event := s!"asset {i + 1}") (level := .state)
      (statute := "Speculation and Vacancy Tax Act (B.C.) s. 1 'satellite family' (most of the spouses' worldwide income not reported in Canada), s. 4 (3 % from 2023 for foreign owners and satellite families)")

def oasRecovery (y : Nat) (c : HouseholdLine) (r : Res) : List Int :=
  (adultsOf c).zipIdx.map fun (a, i) =>
    min (pos (TaxKernel.K.«oasPension».int a)) (bp (pos (divR .down (nthD r.nets i) 100 - oasThreshold y)) 1500)

/-- ITA s.118.1(1): a charitable gift must be "to a qualified donee"; a private
unrelated recipient has no credit. ITA s.69(1)(b)(ii) deems fair-market-value
proceeds for property transferred "to any person by way of gift". An explicitly
identified cash gift has no gain to add to the option-only minimum-tax profile;
other gifts need asset and cost facts. Both 2025/2026. Official I-3.3 FullText,
https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html, held ca/law/I-3.3.txt,
current 2026-10-29, SHA256
23e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e. -/
def optionNeutralCashTransfers (g : CanonGlobal) : Bool :=
  let ts := arr (g.raw.getObjValD TaxKernel.K.«transfers».name)
  ts.length == g.transfers.length && ts.all (fun t =>
    TaxKernel.K.«kind».str t == "gift" && (TaxKernel.K.«assetKind».str t == "cash" || !TaxKernel.K.«assetKind».has t)
      && TaxKernel.K.«relation».str t == "unrelated" && TaxKernel.K.«person».has t
      && TaxKernel.K.«person».int t 0 == 0 && TaxKernel.K.«value».int t > 0
      && CaGlobal.MinimumTax.known t ["kind", "assetKind", "relation", "person", "value"])

/-- ITA ss.127.51,127.52(1)(h),127.531, Ontario Taxation Act s.19.2.
For an ordinary Ontario return with only a qualified s.7(1) employment
security benefit, with one adult or a supported zero-income spouse, s.110(1)(d)
is absent from the list of deductions retained
in minimum-tax adjusted income (“the only amounts deductible under sections
110 to 110.7 ... were” the listed items). The qualifying benefit is therefore
included before that deduction. The annual exemption, half enhanced-CPP
adjustment, half basic credits and provincial supplement use the existing
MinimumTax.amounts rule for 2025 and 2026. The narrow profile excludes all
other nonzero income, deductions, credits, disposals and household members;
only explicitly declared private cash gifts are neutral to this profile.
ITA s.118(1)(a) supplies the ordinary credit for the supported cohabiting spouse;
its half remains under s.127.531(a) in the minimum calculation.
Official ITA https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html,
current 2026-10-29, held ca/law/I-3.3.txt SHA256
23e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e;
Ontario https://www.ontario.ca/laws/statute/07t11, consolidation 2026-07-01,
held ca/law/on_07t11.json SHA256
45e0fd05eb21d2a984c40255e8cf61245c745f1b15db915757472673edb79cb1. -/
def optionMinimumProfile (y : Nat) (g : CanonGlobal) : Bool :=
  let h := g.household.raw
  let a := (adultsOf g.household).headD Json.null
  let b := (adultsOf g.household).getD 1 Json.null
  let (_, deduction) := stockOption a
  let known := CaGlobal.MinimumTax.known
  let neutral := CaGlobal.MinimumTax.neutral
  let field := CaGlobal.MinimumTax.field
  let province := TaxKernel.K.«provinceDec31».str h
  let single := g.household.adults.length == 1 && !TaxKernel.K.«married».bool h
  -- ITA s.118(1)(a): the supported spouse's zero-income ordinary credit is
  -- included by the household PIT and one-half is retained by s.127.531(a).
  let supportedCouple := g.household.adults.length == 2 && TaxKernel.K.«married».bool h
    && TaxKernel.K.«age».int b >= 25 && TaxKernel.K.«age».int b <= 64
    && TaxKernel.K.«wages».int b == 0
    && (field b TaxKernel.K.«taxResident».name == .null || (field b TaxKernel.K.«taxResident».name).getBool?.toOption == some true)
    && (field b TaxKernel.K.«yearsResident».name == .null || ((field b TaxKernel.K.«yearsResident».name).getInt?.toOption.any (· >= 1)))
    && known b ["age", "wages", "taxResident", "yearsResident"]
  (y == 2025 || y == 2026) && g.entity == .household
    && g.year == y && g.household.year == y
    && (single || supportedCouple) && g.household.adult1.age >= 25
    && g.household.adult1.age <= 64 && (province == "" || province == "ON")
    -- ITA ss. 127.51, 127.52 (1), 127.531: wages enter net income, the CPP/EI credits enter the basic minimum tax
    -- credit (fedNrtc) and the enhanced CPP deduction is carried (cppEnhancedCents), so wages do not leave the profile
    && TaxKernel.K.«wages».int a >= 0 && TaxKernel.K.«stockOptionBenefit».int a > 0
    -- HouseholdConcepts maps employeeShareBenefit into stockOptionBenefit while retaining the alias field.
    && (neutral 20 (field a TaxKernel.K.«employeeShareBenefit».name)
      || (field a TaxKernel.K.«employeeShareBenefit».name).getInt?.toOption.any (fun v => v >= 0 && v <= TaxKernel.K.«stockOptionBenefit».int a))
    -- ITA ss. 2(1), 127.5: resident individual throughout the year (true/absent; yearsResident >= 1 or absent).
    && (field a TaxKernel.K.«taxResident».name == .null || (field a TaxKernel.K.«taxResident».name).getBool?.toOption == some true)
    && (field a TaxKernel.K.«yearsResident».name == .null || ((field a TaxKernel.K.«yearsResident».name).getInt?.toOption.any (· >= 1)))
    && deduction > 0 && TaxKernel.K.«stockOptionPriceAtFmv».bool a
    && TaxKernel.K.«stockOptionDeductionConditionsMet».bool a
    -- ITA s. 127.52 (1) adds back no ordinary business or rental loss (only the listed shelter and CCA items), so
    -- a line that also states self-employment or rental income, a loss included, stays within this profile.
    && known a ["age", "wages", "stockOptionBenefit", "employeeShareBenefit", "stockOptionPriceAtFmv", "stockOptionDeductionConditionsMet", "taxResident", "yearsResident", "selfEmployment"]
    && (neutral 20 (field h TaxKernel.K.«country».name) || (field h TaxKernel.K.«country».name).getStr?.toOption == some "CA")
    && (neutral 20 (field h TaxKernel.K.«kind».name) || (field h TaxKernel.K.«kind».name).getStr?.toOption == some "household")
    && known h ["id", "year", "country", "kind", "adults", "provinceDec31", "married", "rentalIncome", "interest", "investmentLoanInterest"]
    && (neutral 20 (field g.raw TaxKernel.K.«country».name) || (field g.raw TaxKernel.K.«country».name).getStr?.toOption == some "CA")
    && (neutral 20 (field g.raw TaxKernel.K.«kind».name) || (field g.raw TaxKernel.K.«kind».name).getStr?.toOption == some "household")
    && known g.raw ["id", "schema", "year", "date", "country", "kind", "entity", "household", "caOrdinaryMinimumReturn", "transfers"]
    && g.incomes.isEmpty && g.disposals.isEmpty && optionNeutralCashTransfers g

def optionMinimum (y : Nat) (g : CanonGlobal) (r : Res) : List Charge :=
  let a := (adultsOf g.household).headD Json.null
  let (_, deduction) := stockOption a
  if !optionMinimumProfile y g then [] else
    let p := Json.mkObj [
      ("netIncomeCents", toJson (nthD r.taxables 0 + 100 * deduction)),
      ("taxableCapitalGainsCents", toJson (0 : Int)),
      ("cppEnhancedCents", toJson (nthD r.cppEnhanced 0)),
      -- the interest deducted is at most the household's stated investment interest expense
      ("investmentLoanInterestCents", toJson (100 * (if TaxKernel.K.«investmentLoanInterest».int g.household.raw > 0 then TaxKernel.K.«investmentLoanInterest».int g.household.raw else 0))),
      ("fedNrtcCents", toJson (nthD r.fedNrtc 0)),
      ("fedTaxCents", toJson (nthD r.fedBasic 0)),
      ("onBasicTaxCents", toJson (nthD r.onBasicTax 0)),
      ("onNrtcCents", toJson (nthD r.onNrtc 0)),
      ("onSurtaxCents", toJson (nthD r.onSurtax 0))]
    let (fed, ontario) := CaGlobal.MinimumTax.amounts y p
    if fed == 0 then [] else
      [flatCharge .pit "Federal minimum income tax supplement" (divR .halfUp fed 100)
        (statute := "ITA ss.127.5,127.51,127.52(1)(h),(j),127.531; qualified s.110(1)(d) deduction restored in adjusted income"),
       flatCharge .pit "Ontario minimum income tax supplement" (divR .halfUp ontario 100)
        (level := .local)
        (statute := "Ontario province: Taxation Act, 2007 s.19.2(1),(2),(3.1),(4),(5); full Ontario allocation")]

def pitCharges (y : Nat) (args : List String) (g : CanonGlobal) : List Charge :=
  -- ITA ss. 3, 7(1), 38(a), 110(1)(d), 117; Ontario Taxation Act, 2007 ss. 6, 16:
  -- employment benefits and taxable capital income enter the same annual tax base.
  let c := addToRaw g.household (CaGlobal.Capital.addAll (forCapital g))
  let si := spouseIncome c
  let r0 := resOf y c plainAdj 0
  let rGross := resOf y c (adjOf g) si true
  let recovery := oasRecovery y c rGross
  let r1 := resOf y c (adjOf g) si true recovery
  let ads := adultsOf c
  let metcC := isum (ads.zipIdx.map fun (a, i) => min (metc a) (nthD r1.fedBasic i))
  let dTax := r1.tax - r0.tax - divR .halfUp metcC 100
  -- Ontario Taxation Act, 2007 s. 4(1): an Alberta resident with no Ontario-source income owes no Ontario tax;
  -- s. 24(1) limits the Health Premium to Ontario residents. Reg. 2601(1) allocates the provincial base by residence.
  let alberta := TaxKernel.K.«provinceDec31».str c.raw == "AB"
  let rawOnDelta := r1.onTax - r0.onTax
  let rawOhpDelta := r1.ohp - r0.ohp
  let dFed := dTax - rawOnDelta - rawOhpDelta
  let dOn := if alberta then -r0.onTax else rawOnDelta
  let dOhp := if alberta then -r0.ohp else rawOhpDelta
  let ab := if alberta then divR .halfUp
      (isum ((List.range r1.taxables.length).map fun i => abTax y (nthD r1.taxables i) (nthD r1.credits i) (nthD r1.grossUps i)
        (if c.year == 2025 || c.year == 2026 then nthD r1.eligiblePensions i else 0))) 100 else 0
  let oas := ads.zipIdx.filterMap fun (a, i) =>
    if !TaxKernel.K.«oasPension».has a then none else
    let o := pos (TaxKernel.K.«oasPension».int a)
    some (charge .pit "OAS recovery tax" o id (fun _ => recovery.getD i 0)
      (event := s!"adult {i + 1}") (statute := s!"ITA s. 180.2: 15 % of net income above ${oasThreshold y} (2025 threshold; 2026 indexed by 2.0 %, B), at most the OAS pension"))
  let tfsa := ads.zipIdx.flatMap fun (a, i) =>
    let t := a.getObjValD TaxKernel.K.«tfsaIncome».name
    (if TaxKernel.K.«tfsaIncome».has a && TaxKernel.K.«business».bool t then
      [flatCharge .pit "Tax on a TFSA's business income" (trustTax (pos (TaxKernel.K.«amount».int t))) (event := s!"adult {i + 1}")
        (statute := "ITA s. 146.2 (6): a TFSA trust is taxable on income from a business it carries on (s. 122 (1) trust rate)")] else [])
    ++ (if (TaxKernel.K.«tfsaAdvantage».has a || TaxKernel.K.«rrspAdvantage».has a) && !TaxKernel.K.«registeredPlanRulesBefore2011».bool a then
      [flatCharge .pit "Tax on an advantage (registered plan)" (pos (TaxKernel.K.«tfsaAdvantage».int a) + pos (TaxKernel.K.«rrspAdvantage».int a)) (event := s!"adult {i + 1}")
        (statute := "ITA s. 207.05: 100 % of the fair market value of an advantage (swap transactions, deliberate overcontributions, extraction of plan property)")] else [])
    ++ (if TaxKernel.K.«rrspNonQualifiedInvestment».has a && !TaxKernel.K.«registeredPlanRulesBefore2011».bool a then
      [flatCharge .pit "Tax on a non-qualified or prohibited RRSP investment" (bp (pos (TaxKernel.K.«rrspNonQualifiedInvestment».int a)) 5000) (event := s!"adult {i + 1}")
        (statute := "ITA s. 207.04 (1), (4): 50 % of the fair market value of the investment when acquired")] else [])
  (if dFed == 0 then [] else
    [flatCharge .pit "Income tax on optional inputs (1.x household code, stacked)" dFed
      (statute := "ITA s. 7 (1), (1.1), s. 110 (1) (d), (d.1), s. 110.11; s. 146.6, s. 146 (8), s. 146.01; s. 66 (12.6), s. 66.1 (3), s. 127 (9); s. 56 (1) (a) (i); s. 74.1, s. 74.5 (2); s. 12 (12)-(14), s. 12 (1) (z.7); computed with the 1.x household code (CaTax.household, 2026 copy)")])
  ++ (if dOn == 0 then [] else
    [flatCharge .pit "localIncomeTax" dOn (level := .local)
      (statute := "Ontario province: Taxation Act, 2007 ss. 4(1), 6, 16-17; provincial income tax on the optional inputs")])
  ++ (if dOhp == 0 then [] else
    [flatCharge .pit "OntarioHealthPremium" dOhp (chargeId := some CaGlobal.ChargeIds.ohp)
      (statute := "Ontario province: Taxation Act, 2007 s. 24(0.1),(1),(2); premium on combined income")])
  ++ (if ab == 0 then [] else [flatCharge .pit "Alberta income tax in place of Ontario (residence on 31 December)" ab (level := .state)
      (statute := "Income Tax Regulations s. 2601 (1) (residence on the last day of the year); Alberta Personal Income Tax Act ss. 4, 21(c)(ii) (8 % to $60,000 / $61,200; 10, 12, 13, 14, 15 %; eligible-dividend credit 227/770 of gross-up), BPA $22,323 / $22,769, supplemental credit; Ontario tax and health premium removed")])
  ++ (if r1.social == r0.social then [] else
      [flatCharge .sscEmployee "CPP on employment option benefits" (r1.social - r0.social) (level := .social)
        (statute := "Canada Pension Plan ss.8,12; ITA s.7; stock option benefits are not EI insurable earnings")])
  ++ (if r1.employerCpp == r0.employerCpp then [] else
      [flatCharge .sscEmployer "Employer CPP on employment option benefits" (r1.employerCpp - r0.employerCpp)
        (bearer := .employer) (level := .social) (statute := "Canada Pension Plan s.9; ITA s.7 employment benefits")])
  ++ oas ++ tfsa ++ svt g r1 ++ optionMinimum y g r1

def coverF (y : Nat) : Family :=
  { name := "1100 optional inputs (stock options, registered plans, attribution, residence, trusts, Part XIII)", covers := [],
    run := fun args g _ =>
      if !keyed g then [] else
      if g.entity == .company then
        (if TaxKernel.K.«entityKind».str g.raw == "trust" then trustCharges g else companyCharges y g)
        ++ (if (arr ((co g).getObjValD TaxKernel.K.«paymentsAbroad».name)).any (fun p => TaxKernel.K.«armsLength».has p || TaxKernel.K.«couponStrippingArrangement».has p) then whtCharges g else [])
      else pitCharges y args g ++ hstAssignment g }

/-- Benefits of a keyed household: the 1.x benefits recomputed with the adjusted persons and the non-resident spouse's
income, plus the GIS (single seniors). -/
def benefitsDelta (y : Nat) (c : HouseholdLine) (dg : List Json) : Int :=
  let g : CanonGlobal := { id := c.id, household := c, raw := Json.mkObj [("household", c.raw), ("disposals", Json.arr dg.toArray)] }
  let r0 := resOf y c plainAdj 0
  let rGross := resOf y c (adjOf g) (spouseIncome c) true
  let r1 := resOf y c (adjOf g) (spouseIncome c) true (oasRecovery y c rGross)
  let single := c.adults.length == 1
  let gisV := isum ((adultsOf c).zipIdx.map fun (a, i) =>
    if single && TaxKernel.K.«gisEligible».bool a then
      if y == 2025 || y == 2026 then
        (gisPaymentYear y a).getD 0 -- OASA ss. 10, 12(6)(a), 14: no current-income substitution.
      else
      let p := c.adults.getD i default
      let earnedCents := 100 * (pos p.wages + pos p.selfEmployment + (stockOption a).1
        + pos (TaxKernel.K.«companyCarStandbyBenefit».int a))
      let combinedEarned := divR .down (pos (earnedCents - nthD r1.socialParts i)) 100
      -- OASA s. 2 income (a), (b): credit-base CPP/EI contributions are not already deducted in ITA net income.
      -- OASA s. 2 income (d): deduct "three times the amount" by which the ITA s. 121 credit exceeds
      -- the ITA s. 126(7)(a) tax before s. 121; the 2022 and current official texts agree.
      let lawNet := divR .down (nthD r1.nets i - nthD r1.credits i - 3 * nthD r1.unusedDividendCredit i) 100
      gis lawNet (pos (TaxKernel.K.«oasPension».int a)) combinedEarned
    else 0)
  -- OASA ss. 3(1), 7(2): a supplied OAS pension is a paid benefit as well as taxable income.
  let oasV := isum ((adultsOf c).map fun a => pos (TaxKernel.K.«oasPension».int a))
  r1.ben - r0.ben + gisV + oasV

def wrapFam (f : Family) : Family :=
  if (f.id == some CaGlobal.FamilyIds.fam1100CapitalIncomeAndGainsAllDisposals) then
    { f with run := fun a g p => if !keyed g then f.run a g p else f.run a (forCapital g) p }
  else if (f.id == some CaGlobal.FamilyIds.fam1200FederalAndOntarioCitPartXiii) then
    { f with run := fun a g p =>
        if !keyed g then f.run a g p else
        let cs := f.run a g p
        let cs := if TaxKernel.K.«entityKind».str g.raw == "trust" then cs.filter (fun ch => CaGlobal.ChargeIds.isPartXiii ch) else cs
        if (arr ((co g).getObjValD TaxKernel.K.«paymentsAbroad».name)).any (fun q => TaxKernel.K.«armsLength».has q || TaxKernel.K.«couponStrippingArrangement».has q)
        then cs.filter (fun ch => !CaGlobal.ChargeIds.isPartXiii ch) else cs }
  else f

def unsupported (g : CanonGlobal) : List String :=
  if !keyed g then [] else
  []
  ++ when (TaxKernel.K.«inclusionRateProposal2024».bool g.household.raw)
    "Capital gains: legacy inclusionRateProposal2024 input does not change enacted ITA38(a) ordinary one-half inclusion; minimum-tax conditions are assessed separately"
  -- ITA s.110(1)(d)(i.1),(ii),(d.1): missing qualifying facts cannot establish the half deduction.
  ++ when ((adultsOf g.household).any (fun a => TaxKernel.K.«stockOptionBenefit».int a > 0 &&
      (!TaxKernel.K.«stockOptionDeductionConditionsMet».has a ||
       (!TaxKernel.K.«stockOptionPriceAtFmv».has a && !(TaxKernel.K.«stockOptionCcpc».bool a && TaxKernel.K.«stockOptionHeldMonths».has a)))) )
    "Stock option deduction unpriced without explicit s. 110(1)(d)/(d.1) conditions and grant-price or CCPC holding facts; taxable benefit included, deduction not inferred (grade C)"
  -- ITA ss. 12(1)(c), 20(1)(c)(i), both 2025/2026: interest is received or
  -- receivable "by the taxpayer"; borrowed money must be used by that taxpayer
  -- to earn income. With two adults a household total does not name the borrower.
  -- Official I-3.3 FullText, current 2026-10-29, SHA256
  -- 23e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e.
  -- ITA ss.69(1)(b)(ii), 118.1(1): an unspecified gift asset may have deemed
  -- proceeds and only qualified-donee gifts receive the charitable credit.
  ++ when ((adultsOf g.household).any (fun a => TaxKernel.K.«stockOptionBenefit».int a > 0) &&
      !g.transfers.isEmpty && !optionNeutralCashTransfers g)
    "Option minimum tax with a gift: private cash transfer not established. Supply assetKind=cash and unrelated recipient, or the asset and cost facts for a property gift (ITA ss. 69(1)(b), 118.1(1); grade C)"
  -- CRA T4127 (122nd ed., 1 January 2026) ch. 2: claim code 0 means no claim amount (TC and K1 nil), and a non-resident
  -- may have no claim amount on Form TD1. That is the employer's source deduction (ITA s. 153), a payment on account;
  -- the tax of the year keeps the basic personal amount of s. 118 (1) (c) (s. 118.94 for a non-resident). The model
  -- has no source-deduction head: a line that states a claim code is told so, and for 2026 the deduction of
  -- T4127 Option 1 is given in pit.detail (srcDeduction26).
  ++ when ((adultsOf g.household).any (fun a => TaxKernel.K.«claimCode».has a) || TaxKernel.K.«claimCode».has g.household.raw || TaxKernel.K.«claimCode».has g.raw)
    "claimCode: payroll source deductions by TD1 claim code (CRA T4127; claim code 0: no personal amounts in the deduction) are not in the tax heads; for the 2026 key the annual federal and Ontario deductions of each adult are in pit.detail (sourceDeductionFederalCents, sourceDeductionOntarioCents; divide by the pay periods); the 1100 figures are the tax assessed for the year with the personal amounts of ITA s. 118 (s. 118.94 for a non-resident), not the amount withheld"
  ++ when (g.household.adults.length == 2 && TaxKernel.K.«investmentLoanInterest».int g.household.raw > 0 &&
      !(adultsOf g.household).any (fun a => TaxKernel.K.«investmentLoanInterest».has a))
    "Investment-loan interest allocation unpriced: supply each adult's own investmentLoanInterest; no deduction assigned from an undeclared multi-adult household total (ITA ss. 12(1)(c), 20(1)(c)(i); grade C)"
  -- OASA ss. 7, 7.1; ESDC OAS quarterly maximum, 2025 Q4: "age 75 and over ... $814.10";
  -- 2026 Q4: "age 75 and over ... $838.75"; both footnotes: "increased by 0.6% for
  -- every month it is delayed, up to 36% at age 70". A conservative ordinary
  -- 12-month ceiling is ceil(12 * Q4 monthly maximum * 1.36): $13,287 in 2025,
  -- $13,689 in 2026. Earlier quarters are lower. Arrears and corrections need
  -- separate facts; this flag does not cap taxable amounts supplied by the user.
  -- Official Canada.ca pages modified 2025-09-29 / 2026-09-29, respectively:
  -- https://www.canada.ca/en/employment-social-development/programs/pensions/pension/statistics/2025-quarterly-october-december.html
  -- SHA256 ac15a4359e7c8f2448990b1da1dfe57eb02e77e374f107b95855fee917cfe11e
  -- https://www.canada.ca/en/employment-social-development/programs/pensions/pension/statistics/2026-quarterly-october-december.html
  -- SHA256 502586b6e22e729f4f2042deae29a422ca5c9e952a1d48e2767276143f8cf598
  ++ when ((g.household.year == 2025 || g.household.year == 2026) &&
      (adultsOf g.household).any (fun a =>
        TaxKernel.K.«oasPension».int a > (if g.household.year == 2026 then 13689 else 13287)))
    "Reported annual OAS pension exceeds the published ordinary-payment upper bound including full 36% deferral; arrears or corrections require separate facts (OASA ss. 7, 7.1; grade C)"
  ++ when (g.household.adults.length != 1 && (adultsOf g.household).any (fun a => TaxKernel.K.«gisEligible».bool a)) "GIS for couples not modelled (grade C)"
  ++ when ((g.household.year == 2025 || g.household.year == 2026) &&
      (adultsOf g.household).any (fun a => TaxKernel.K.«gisEligible».bool a && (gisPaymentYear g.household.year a).isNone))
    "GIS payment-year amount unpriced: supply gisBaseYearIncome for both preceding calendar years after OASA s. 2 adjustments; s. 14 special estimates and partial OAS pensions not modelled (grade C)"
  ++ when ((g.household.year == 2025 || g.household.year == 2026) &&
      (adultsOf g.household).any (fun a => TaxKernel.K.«gisEligible».bool a && (gisPaymentYear g.household.year a).isSome &&
        (gisExactPaymentYearCents g.household.year a).isNone))
    "GIS amount approximate: separate indexed top-up maximum for income between top-up and overall cut-offs not supplied; existing annual tariff retained in that band (grade C)"
  ++ when ((adultsOf g.household).any (fun a => TaxKernel.K.«rrspPreviouslyUndeductedPremiums».int a > 0 &&
      (!TaxKernel.K.«rrspPriorPremiumsEligible1465».bool a || !TaxKernel.K.«rrspRemainingDeductionLimit».has a)))
    "RRSP prior-premium deduction unpriced: declare rrspPriorPremiumsEligible1465 and remaining deduction limit after current claims/PRPP contributions (ITA146(5))"
  ++ when ((adultsOf g.household).any (fun a => TaxKernel.K.«rrspPreviouslyUndeductedPremiums».int a > 0))
    "RRSP prior-premium balance is supplied per year; monthly Part X.1 excess-contribution tax is not computed from this annual balance"
  ++ when (TaxKernel.K.«provinceDec31».str g.household.raw == "AB") "Alberta allocation: income earned in Ontario and other provincial establishments is not represented by the input"
  ++ when (TaxKernel.K.«entityKind».str g.raw == "trust") "trust: graduated rates of a graduated rate estate, the s. 104 (13) designations and the s. 107 (2) roll-out are not modelled; distributions read from distributedToBeneficiaries"

/-- ITA s. 147.1(8)(a)(i)-(ii), held I-3.3.txt current 2026-10-29:
"pension adjustment ... exceeds the lesser of ... the money purchase limit ... and ...
18% of the member’s compensation from the employer". CRA annual "Money purchase limit"
rows (page modified 2026-10-28) give $33,810 for 2025 and $35,390 for 2026.
ITA s. 147.1(1) limits compensation to employment amounts included by ss. 5 or 6;
s. 7(1) option benefits are not added to the reported-compensation estimate.
Reported wages, ordinary taxable housing and the s. 6 company-car standby benefit form that estimate;
actual pension adjustment, employer allocation, plan type and prescribed exceptions are
not supplied. The review does not establish revocation or wage income. -/
def pensionAdjustmentReview (g : CanonGlobal) : List String :=
  let annualLimit : Int := if g.year == 2026 then 35390 else 33810
  when (g.entity == .household && (g.year == 2025 || g.year == 2026) &&
    (adultsOf g.household).any (fun a =>
      -- ITA147.1(1), compensation(a), and6(1)(a): ordinary taxable board/lodging is employer compensation.
      -- "by section 5 or 6 to be included in computing the individual's income"; both2025/2026.
      -- Official I-3.3 FullText, current2026-10-29, SHA25623e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e.
      let reportedComp := pos (TaxKernel.K.«wages».int a) + pos (TaxKernel.K.«companyCarStandbyBenefit».int a)
        + pos (TaxKernel.K.«employerHousingValue».int a)
      let reviewLimit := min annualLimit (divR .down (18 * reportedComp) 100)
      TaxKernel.K.«employerPensionContribution».int a > reviewLimit))
    "Employer registered-pension contribution above the lesser of the annual money-purchase limit and 18% of reported compensation: actual pension adjustment, employer allocation, plan type, prescribed exceptions and registration status unpriced (ITA s. 147.1(8)(a), grade C); no wage payment inferred"

/-- ITA12(1)(c): interest is received or receivable "by the taxpayer";
ITA74.1(1) can attribute transferred-property income to the transferor.
Two household members do not establish equal ownership. Both2025/2026.
Review ordinary households independently of optional-input activation.
Official https://laws-lois.justice.gc.ca/eng/acts/I-3.3/FullText.html,
held ca/law/I-3.3.txt, current2026-10-29, last amended2026-06-18,
SHA25623e41fca7534ba64748ba496b52eb4e2d280a379a8e551ed93a190efd2a73f0e. -/
def interestOwnershipReview (g : CanonGlobal) : List String :=
  when (g.entity == .household && (g.year == 2025 || g.year == 2026) &&
      g.household.adults.length == 2 && g.household.interest > 0 &&
      !(g.household.int? "investmentShare1").any (fun share => share >= 0 && share <= 10000))
    "Household interest ownership unpriced: supply investmentShare1 (first adult's share, 0 to 10000) from ownership and applicable attribution facts; the numeric tax uses a reference allocation until a valid share is declared (ITA ss. 12(1)(c), 74.1(1); grade C)"

/-- Payroll source deductions for 2026 by TD1 claim code (ITA s. 153 (1); Income Tax Regulations s. 102). CRA T4127
"Payroll Deductions Formulas", 122nd edition, effective 1 January 2026, Option 1, for an employee in Ontario with
regular pay only: A = P × (I − F5A), F5 = C × (0.0100/0.0595) + C2; T3 = (R × A) − K − K1 − K2 − K4 with K1 = 0.14 × TC,
K2 = 0.14 × (P × C × (0.0495/0.0595), maximum $3,519.45) + 0.14 × (P × EI, maximum $1,123.07), K4 = the lesser of
0.14 × A and 0.14 × CEA ($1,501); T4 = (V × A) − KP − K1P − K2P with the 5.05 % rate; T2 = T4 + V1 + V2 − S (Ontario
surtax 20 % above $5,818 and 36 % above $7,446 of T4, the health premium on A, the tax reduction with S2 = $300 and
Y = 0). Tables 8.1, 8.3-8.7, 8.9 and 8.18: claim code 0 "No claim amount" (TC and TCP nil), code 1 the basic personal
amount (BPAF formula: $16,452, falling to $14,829 between $181,440 and $258,482; Ontario $12,989), codes 2-10 the
mid-points ($17,868.50 and $14,388.00, steps of $2,833 and $2,798). Returns the annual federal and Ontario deductions
in cents (T1, T2); the amount of a pay period is that divided by P. Amounts inside are millionths of a dollar. -/
def srcDeduction26 (wages : Int) (code : Nat) : Int × Int :=
  let M : Int := 1000000
  let w := wages * M
  let cpp := min (max 0 (595 * (min w (74600 * M) - 3500 * M) / 10000)) (4230450000)
  let cpp2 := min (max 0 (4 * (min w (85000 * M) - 74600 * M) / 100)) (416 * M)
  let a := max 0 (w - (cpp * 100 / 595 + cpp2))
  let ei := min (163 * (min w (68900 * M)) / 10000) 1123070000
  let credits := min (cpp * 495 / 595) 3519450000 + ei
  let pick (t : List (Int × Int × Int)) : Int × Int :=
    match t.find? (fun r => a ≥ r.1 * M) with
    | some r => (r.2.1, r.2.2)
    | none => (0, 0)
  let (r, k) := pick [(258482, 3300, 26024), (181440, 2900, 15685), (117045, 2600, 10241), (58523, 2050, 3804), (0, 1400, 0)]
  let bpaf : Int := if a ≤ 181440 * M then 16452 * M else if a ≥ 258482 * M then 14829 * M
    else 16452 * M - (a - 181440 * M) * 1623 / 77042
  let tc : Int := if code == 0 then 0 else if code == 1 then bpaf else 17868500000 + ((min code 10 : Nat) - 2 : Int) * 2833 * M
  let t3 := max 0 (r * a / 10000 - k * M - 14 * tc / 100 - 14 * credits / 100 - 14 * (min w (1501 * M)) / 100)
  let (v, kp) := pick [(220000, 1316, 8076), (150000, 1216, 5876), (107785, 1116, 4376), (53891, 915, 2210), (0, 505, 0)]
  let tcp : Int := if code == 0 then 0 else if code == 1 then 12989 * M else 14388 * M + ((min code 10 : Nat) - 2 : Int) * 2798 * M
  let t4 := max 0 (v * a / 10000 - kp * M - 505 * tcp / 10000 - 505 * credits / 10000)
  let v1 := 20 * max 0 (t4 - 5818 * M) / 100 + 36 * max 0 (t4 - 7446 * M) / 100
  let v2 : Int :=
    if a ≤ 20000 * M then 0
    else if a ≤ 36000 * M then min (300 * M) (6 * (a - 20000 * M) / 100)
    else if a ≤ 48000 * M then min (450 * M) (300 * M + 6 * (a - 36000 * M) / 100)
    else if a ≤ 72000 * M then min (600 * M) (450 * M + 25 * (a - 48000 * M) / 100)
    else if a ≤ 200000 * M then min (750 * M) (600 * M + 25 * (a - 72000 * M) / 100)
    else min (900 * M) (750 * M + 25 * (a - 200000 * M) / 100)
  let s := max 0 (min (t4 + v1) (600 * M - (t4 + v1)))
  let t2 := max 0 (t4 + v1 + v2 - s)
  ((t3 + 5000) / 10000, (t2 + 5000) / 10000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard srcDeduction26 52000 1 == (424391, 238152) ∧ srcDeduction26 52000 0 == (654719, 303747) ∧ srcDeduction26 0 1 == (0, 0)

/-- T4127 (122nd edition, 1 January 2026) Table 8.1 per province: rows (threshold A $, rate V in 1/10000, constant KP $),
from the top bracket down; read by `srcProvince26`. -/
def provRows26 (prov : String) : List (Int × Int × Int) :=
  match prov with
  | "AB" => [(370220, 1500, 12331), (246813, 1400, 8628), (185111, 1300, 6160), (154259, 1200, 4309), (61200, 1000, 1224), (0, 800, 0)]
  | "BC" => [(265545, 2050, 23428), (190405, 1680, 13603), (140430, 1470, 9604), (115648, 1229, 6220), (100728, 1050, 4150), (50363, 770, 1330), (0, 506, 0)]
  | "MB" => [(100000, 1740, 5567), (47000, 1275, 917), (0, 1080, 0)]
  | "NB" => [(193861, 1950, 11286), (104666, 1600, 4501), (52333, 1400, 2407), (0, 940, 0)]
  | "NL" => [(1141275, 2180, 22823), (570638, 2130, 17117), (285319, 2080, 14263), (223340, 1980, 11410), (159528, 1780, 6943), (89354, 1580, 3753), (44678, 1450, 2591), (0, 870, 0)]
  | "NS" => [(157124, 2100, 9283), (97417, 1750, 3784), (61991, 1667, 2976), (30995, 1495, 1909), (0, 879, 0)]
  | "NT" => [(172346, 1405, 8436), (106009, 1220, 5247), (53003, 860, 1431), (0, 590, 0)]
  | "NU" => [(181439, 1150, 8442), (111602, 900, 3906), (55801, 700, 1674), (0, 400, 0)]
  | "PE" => [(142520, 1900, 6464), (106890, 1762, 4497), (65820, 1660, 3407), (33928, 1347, 1347), (0, 950, 0)]
  | "SK" => [(155805, 1450, 4207), (54532, 1250, 1091), (0, 1050, 0)]
  | "YT" => [(500000, 1500, 18193), (181440, 1280, 7193), (117045, 1090, 3745), (58523, 900, 1522), (0, 640, 0)]
  | _ => []

/-- T4127, 123rd edition (1 July 2026; law/cra_t4127_123rd_20260701.txt), Table 8.1 rows for the first payroll in July 2026
on, read by `srcProvince26`; only Prince Edward Island is modelled (MQ6, 12.12.2026): PEI Income Tax Act s. 7 (f)
(2026, c. 12, s. 1; law/pei_income_tax_act_consol_20260529_mq6_20261212.txt) "plus 20.00% of the amount by which the
amount taxable exceeds $200,000" for the 2026 and subsequent taxation years; the 123rd edition: "Since the employers have
used a lower tax rate for the first six months of the year, a prorated rate of 21% will apply for the remaining six
months" (KP 10,464 = 6,464 + (0.21 - 0.19) x 200,000). The rows below $200,000 are those of the January table. -/
def provRowsJul26 (prov : String) : List (Int × Int × Int) :=
  match prov with
  | "PE" => [(200000, 2100, 10464), (142520, 1900, 6464), (106890, 1762, 4497), (65820, 1660, 3407), (33928, 1347, 1347), (0, 950, 0)]
  | _ => provRows26 prov

-- source: the 123rd edition (law/cra_t4127_123rd_20260701.pdf, sha256 69d86d952cb14c786fdcc0321ec293f66db1529276ef310217b3ade47db25671) for PE's corrected 5th bracket
-- provenance: statute (expected table parsed from the official source law/cra_t4127_122nd_20260101.pdf (CRA T4127, 122nd edition, Table 8.1), sha256 72fdfe17ebf4d88c8447300c014c6691e1134ef8cfdb6e91c140430b95de1854; parser the build tools)
/-- The provincial brackets the model reads are CRA's Table 8.1 for 1 January 2026, for every province but Ontario (its rows
are inline in `srcDeduction26`) and Prince Edward Island. PE: the 122nd edition prints the 5th threshold as 142,250 (KP
6,460); the 123rd edition (1 July 2026) prints 142,520 (KP 6,464), which is 140,000 indexed by 1.8 %; the model holds
142,520, checked here against the 123rd edition's PE rows below its new 6th bracket (200,000, PEI budget of 14 April
2026, prorated 21 % from July); that bracket is read from July by `srcProvince26` through `provRowsJul26` (MQ6). Not in
this January-edition model: BC's lowest rate 5.60 % (6.14 % prorated) and NL's basic amount 13,094 (15,000 prorated)
of the 123rd edition. -/
theorem provRows26_matches_source :
    (CaTableAnchors.expectedT4127Jan2026.filter (fun r => r.1 != "ON" && r.1 != "PE")).length = 10 ∧
    (CaTableAnchors.expectedT4127Jan2026.filter (fun r => r.1 != "ON" && r.1 != "PE")).all
      (fun (p, rs) => provRows26 p == rs) = true ∧
    ((CaTableAnchors.expectedT4127Jul2026.find? (·.1 == "PE")).map (fun (_, rs) => rs.drop 1)) == some (provRows26 "PE") := by
  decide +kernel


/-- Payroll source deductions for 2026 outside Ontario and Quebec (ITA s. 153 (1); Income Tax Regulations s. 102).
CRA T4127, 122nd edition (1 January 2026), Option 1: T4 = (V × A) − KP − K1P − K2P − K4P − K5P with K1P = the lowest
provincial rate × TCP and K2P = that rate × the CPP and EI amounts; T2 = T4 + V1 + V2 − S. Table 8.1 (rates V,
thresholds A, constants KP), Table 8.2 (basic amounts) and Tables 8.10 to 8.21 (claim codes: 0 no claim amount, 1 the
basic amount, 2 to 10 the mid-points). Province rules: Alberta K5P = ((K1P + K2P) − $4,896) × 0.25; British Columbia
S = the lesser of T4 and $575, falling by 3.56 % of A above $25,570, nil above $41,722; Manitoba BPAMB $15,780 to
$200,000 of net income, nil from $400,000; Yukon BPAYT = BPAF and K4P = the lesser of 0.064 × A and 0.064 × $1,501.
Labour-sponsored fund credits (LCP) need a deduction the line does not state. Quebec has no T2 in T4127 (Revenu
Québec). Prince Edward Island (MQ6, 12.12.2026): the 123rd edition (1 July 2026) applies from the first payroll in July
(`provRowsJul26`, 21 % prorated above $200,000), so with the wages paid evenly over the year the annual deduction is half
the T4 of the January rows plus half the T4 of the July rows (equal from both below an annual A of $200,000). The
123rd edition's changes for British Columbia and Newfoundland and Labrador are not modelled. Returns the annual
provincial or territorial deduction in cents; amounts inside are millionths of a dollar. -/
def srcProvince26 (wages : Int) (code : Nat) (prov : String) : Option Int :=
  let M : Int := 1000000
  let w := wages * M
  let cpp := min (max 0 (595 * (min w (74600 * M) - 3500 * M) / 10000)) (4230450000)
  let cpp2 := min (max 0 (4 * (min w (85000 * M) - 74600 * M) / 100)) (416 * M)
  let a := max 0 (w - (cpp * 100 / 595 + cpp2))
  let ei := min (163 * (min w (68900 * M)) / 10000) 1123070000
  let credits := min (cpp * 495 / 595) 3519450000 + ei
  let bpaf : Int := if a ≤ 181440 * M then 16452 * M else if a ≥ 258482 * M then 14829 * M
    else 16452 * M - (a - 181440 * M) * 1623 / 77042
  let bpamb : Int := if a ≤ 200000 * M then 15780 * M else if a ≥ 400000 * M then 0
    else 15780 * M - (a - 200000 * M) * 15780 / 200000
  -- (rows (threshold $, V in ten-thousandths, KP $), lowest rate, basic amount, code 2 mid-point, step) per province
  let table : Option (List (Int × Int × Int) × Int × Int × Int × Int) :=
    if prov == "AB" then some (provRows26 "AB", 800, 22769 * M, 24397500000, 3257 * M)
    else if prov == "BC" then some (provRows26 "BC", 506, 13216 * M, 14703 * M, 2974 * M)
    else if prov == "MB" then some (provRows26 "MB", 1080, bpamb, 16626500000, 1693 * M)
    else if prov == "NB" then some (provRows26 "NB", 940, 13664 * M, 15062500000, 2797 * M)
    else if prov == "NL" then some (provRows26 "NL", 870, 11188 * M, 12396 * M, 2416 * M)
    else if prov == "NS" then some (provRows26 "NS", 879, 11932 * M, 12770 * M, 1676 * M)
    else if prov == "NT" then some (provRows26 "NT", 590, 18198 * M, 19762500000, 3129 * M)
    else if prov == "NU" then some (provRows26 "NU", 400, 19659 * M, 21248500000, 3179 * M)
    else if prov == "PE" then some (provRows26 "PE", 950, 15000 * M, 15800 * M, 1600 * M)
    else if prov == "SK" then some (provRows26 "SK", 1050, 20381 * M, 21627500000, 2493 * M)
    else if prov == "YT" then some (provRows26 "YT", 640, bpaf, 17868500000, 2833 * M)
    else none
  match table with
  | none => none
  | some (rows, low, basic, mid2, step) =>
    let vkOf (rs : List (Int × Int × Int)) : Int × Int := match rs.find? (fun r => a ≥ r.1 * M) with
      | some r => (r.2.1, r.2.2)
      | none => (0, 0)
    let tcp : Int := if code == 0 then 0 else if code == 1 then basic else mid2 + ((min code 10 : Nat) - 2 : Int) * step
    let k1p := low * tcp / 10000
    let k2p := low * credits / 10000
    let k4p : Int := if prov == "YT" then 640 * (min w (1501 * M)) / 10000 else 0
    let k5p : Int := if prov == "AB" then max 0 (k1p + k2p - 4896 * M) / 4 else 0
    let t4Of (rs : List (Int × Int × Int)) : Int :=
      let vk := vkOf rs
      max 0 (vk.1 * a / 10000 - vk.2 * M - k1p - k2p - k4p - k5p)
    -- PE: January table for the first six months, the 123rd edition's July table for the last six (MQ6)
    let t4 := if prov == "PE" then (t4Of rows + t4Of (provRowsJul26 "PE")) / 2 else t4Of rows
    let s : Int :=
      if prov != "BC" then 0
      else if a ≤ 25570 * M then min t4 (575 * M)
      else if a ≤ 41722 * M then min t4 (max 0 (575 * M - 356 * (a - 25570 * M) / 10000))
      else 0
    some ((max 0 (t4 - s) + 5000) / 10000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard srcProvince26 0 1 "AB" == some 0 ∧ srcProvince26 52000 1 "ON" == none ∧ srcProvince26 52000 1 "QC" == none

-- MQ6 statute tests: begin
/- MQ6 (B8 lead "expectedT4127Jul2026 is read only for PE", PEI part): PEI Income Tax Act s. 7 (e)-(f) for 2026 (2026, c. 12,
s. 1; law/pei_income_tax_act_consol_20260529_mq6_20261212.txt): 19.00 % from $142,520 to $200,000, 20.00 % above; CRA
T4127 123rd edition (law/cra_t4127_123rd_20260701.txt, Table 8.1 PE: A 200,000, V 0.2100, KP 10,464) from the first
payroll in July, the 122nd edition's PE rows before. Annual wages paid evenly: half of each year's T4. By hand, claim code
1 (TCP 15,000, K1P = 9.50 % x 15,000 = 1,425), wages 300,000: CPP 5.95 % x 71,100 = 4,230.45 (maximum), F5 = 4,230.45 x
1/5.95 = 711.00, CPP2 4 % x 10,400 = 416, A = 298,873; EI 1.63 % x 68,900 = 1,123.07; K2P = 9.50 % x (3,519.45 + 1,123.07)
= 441.0394; January T4 = 19 % x 298,873 - 6,464 - 1,425 - 441.0394 = 48,455.8306; July T4 = 21 % x 298,873 - 10,464 -
1,425 - 441.0394 = 50,433.2906; annual 49,444.5606 -> $49,444.56 (was 48,455.83). Code 0, wages 500,000 (A 498,873):
87,880.8306 and 93,858.2906 -> 90,869.56. Wages 200,000 (A 198,873, below the new bracket): 19 % x 198,873 - 6,464 -
1,425 - 441.0394 = 29,455.8306 -> 29,455.83 from both tables. -/
-- provenance: statute (PEI Income Tax Act s. 7 (f), 2026 c. 12; CRA T4127 123rd edition, 1 July 2026, Table 8.1 PE)
#guard srcProvince26 300000 1 "PE" == some 4944456
#guard srcProvince26 500000 0 "PE" == some 9086956
#guard srcProvince26 200000 1 "PE" == some 2945583
-- provenance: statute (expected table parsed from law/cra_t4127_123rd_20260701.pdf by the build tools)
theorem provRowsJul26_PE_matches_source :
    (CaTableAnchors.expectedT4127Jul2026.find? (·.1 == "PE")).map (·.2) = some (provRowsJul26 "PE") := by
  decide +kernel
-- MQ6 statute tests: end

/-- Federal source deduction for 2026 of an employee in Quebec. CRA T4127, 122nd edition (1 January 2026), Option 1:
«Only for employees in Quebec: F5Q = C × (0.0100/0.0630) + C2»; «K2Q = [(0.14 × (0.0530 × (I1 – $3,500.00), maximum
$3,768.30 × (PM/12))) + (0.14 × (0.0130 × I1, maximum $895.70)) + (0.14 × (0.0043 × I1, maximum $442.90))]» (Quebec
Pension Plan, employment insurance at the Quebec rate, Quebec Parental Insurance Plan); «T1 = (T3 – LCF) – (0.165 × T3)»
(the Quebec abatement). QPP contribution 6.30 % of pay above $3,500 up to $74,600 (maximum $4,479.30), second
contribution 4 % from $74,600 to $85,000. Rates, constants, TC and the Canada employment amount as for the other
provinces. LCF nil. Returns the annual deduction in cents; amounts inside are millionths of a dollar. -/
def srcFederalQc26 (wages : Int) (code : Nat) : Int :=
  let M : Int := 1000000
  let w := wages * M
  let qpp := min (max 0 (630 * (min w (74600 * M) - 3500 * M) / 10000)) (4479300000)
  let qpp2 := min (max 0 (4 * (min w (85000 * M) - 74600 * M) / 100)) (416 * M)
  let a := max 0 (w - (qpp * 100 / 630 + qpp2))
  let ei := min (130 * (min w (68900 * M)) / 10000) 895700000
  let qpip := min (43 * w / 10000) 442900000
  let credits := min (qpp * 530 / 630) 3768300000 + ei + qpip
  let rk : Int × Int :=
    match [(258482, 3300, 26024), (181440, 2900, 15685), (117045, 2600, 10241), (58523, 2050, 3804), ((0 : Int), (1400 : Int), (0 : Int))].find? (fun r => a ≥ r.1 * M) with
    | some r => (r.2.1, r.2.2)
    | none => (0, 0)
  let bpaf : Int := if a ≤ 181440 * M then 16452 * M else if a ≥ 258482 * M then 14829 * M
    else 16452 * M - (a - 181440 * M) * 1623 / 77042
  let tc : Int := if code == 0 then 0 else if code == 1 then bpaf else 17868500000 + ((min code 10 : Nat) - 2 : Int) * 2833 * M
  let t3 := max 0 (rk.1 * a / 10000 - rk.2 * M - 14 * tc / 100 - 14 * credits / 100 - 14 * (min w (1501 * M)) / 100)
  let t1 := max 0 (t3 - 165 * t3 / 1000)
  (t1 + 5000) / 10000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard srcFederalQc26 0 1 == 0

def wrapModel (y : Nat) (m : GlobalModel) : GlobalModel :=
  { m with
    pit := fun args c =>
      let j := m.pit args c
      let j := match j with
        | .obj _ =>
          let as := adultsOf c
          if y != 2026 || !(as.any (fun a => TaxKernel.K.«claimCode».has a) || TaxKernel.K.«claimCode».has c.raw) then j else
          let codeOf (a : Json) : Nat := TaxKernel.K.«claimCode».nat (if TaxKernel.K.«claimCode».has a then a else c.raw)
          let ds := as.map fun a => srcDeduction26 (TaxKernel.K.«wages».int a) (codeOf a)
          let ontario := !TaxKernel.K.«provinceDec31».has c.raw || c.raw.getObjValD TaxKernel.K.«provinceDec31».name == Json.str "ON"
          let d0 := j.getObjValD TaxKernel.K.«detail».name
          let quebec := c.raw.getObjValD TaxKernel.K.«provinceDec31».name == Json.str "QC"
          let fed := if quebec then as.map (fun a => srcFederalQc26 (TaxKernel.K.«wages».int a) (codeOf a)) else ds.map (·.1)
          let d := d0.setObjVal! TaxKernel.K.«sourceDeductionFederalCents».name (toJson fed)
          let d := if ontario then d.setObjVal! TaxKernel.K.«sourceDeductionOntarioCents».name (toJson (ds.map (·.2))) else d
          let prov := TaxKernel.K.«provinceDec31».str c.raw
          let ps := as.filterMap fun a => srcProvince26 (TaxKernel.K.«wages».int a) (codeOf a) prov
          let d := if !ontario && !as.isEmpty && ps.length == as.length then
              d.setObjVal! TaxKernel.K.«sourceDeductionProvincialCents».name (toJson ps) else d
          j.setObjVal! TaxKernel.K.«detail».name d
        | _ => j
      if !keyedC c then j else
      match j with
      | .obj _ =>
        let out := j.setObjVal! TaxKernel.K.«benefits».name (toJson ((TaxKernel.K.«benefits».int j) + benefitsDelta y c []))
        let priorClaims := (adultsOf c).map (rrspPriorDeduction c.year)
        let out := if isum priorClaims == 0 then out else
          out.setObjVal! TaxKernel.K.«detail».name ((out.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«rrspPriorPremiumsDeductedCents».name
            (toJson (priorClaims.map (fun amount => 100 * amount))))
        let a := (adultsOf c).getD 0 Json.null
        if c.adults.length != 1 || !TaxKernel.K.«gisEligible».bool a then out else
        match gisExactPaymentYearCents y a with
        | none => out
        | some cents => out.setObjVal! TaxKernel.K.«detail».name ((out.getObjValD TaxKernel.K.«detail».name).setObjVal! TaxKernel.K.«gisCents».name (toJson cents))
      | _ => j,
    families := m.families.map wrapFam ++ [coverF y],
    unsupported := fun a g =>
      let baseNotes := m.unsupported a g
      let baseNotes := if optionMinimumProfile y g then
        baseNotes.filter (fun note => !note.startsWith "minimum tax: declared ordinary-return profile invalid")
        else baseNotes
      baseNotes ++ pensionAdjustmentReview g ++ interestOwnershipReview g ++ unsupported g }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard trustTax 1000000 == 330000 + 131600 + bp (131600 - 5710) 2000 + bp (131600 - 7307) 3600
#guard gis 0 0 0 == 13667
#guard gis 23112 0 0 == 0
#guard fhsaDeduction (Json.mkObj [("fhsaContribution", toJson (20000 : Int)), ("fhsaCarryForward", toJson (8000 : Int))]) == 16000

end CaGlobal.Cover



-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : CaGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : CaGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : CaGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
