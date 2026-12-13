import UsGlobal.StatePitUsb2
import TaxCode.Individual.D.DependentCare
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# United States: state personal income taxes of Ohio (2025 and 2026) and, later, GA NC MI VA AZ IN MD

Kept apart from `UsGlobal.States` (builder usb2b, 30 Nov 2026); `States.statePit` dispatches here. Every amount is
read from the provision named beside it, for tax years 2025 and 2026 only. Ohio here replaces the 2025-only Ohio
of `UsGlobal.StatePitUsb2` (same rules, plus 2026 and the items below).

Ohio (R.C. Chapter 5747), household keys (all optional; amounts are parts of federal AGI unless said otherwise):
| key | provision |
|---|---|
| adults[] `selfEmployment` (business income, 5747.01 (B)); `nonOhBusinessIncome` (the part apportioned outside Ohio) | 5747.01 (A) (28), 5747.05 (B) (3) |
| `nonOhMuniBondInterest` | 5747.01 (A) (1) |
| `bonusDepreciation` (IRC 168(k) and qualifying 179 expense deducted); `ohWithholdingIncreased10pct`, `bonusDepreciationNol` | 5747.01 (A) (17) (5/6, 2/3, whole) |
| `ohBonusAddbackPrior5y` (sum of the 5/6 add-backs of the five preceding years) | 5747.01 (A) (18) (a) (i) (one fifth) |
| `oh529Contribution`, `oh529Beneficiaries` (default 1) | 5747.70 (A) ($4,000 a beneficiary) |
| `ohHomebuyerPlusContribution`, `ohHomebuyerPlusAccounts` (default 1) | 5747.01 (A) (42), 5747.85 (B) ($5,000; $10,000 joint, an account) |
| `militaryPension` (household or adults[]; part of pension) | 5747.01 (A) (23) |
| `activeDutyMilitaryWagesOutOfState` (part of wages, active duty while stationed outside Ohio) | 5747.01 (A) (21) |
| `medicalExpenses` (unreimbursed medical care, IRC 213) | 5747.01 (A) (10) (b) (over 7.5 % of federal AGI) |
| `ohVentureCapitalGain` (Ohio businesses), `ohVentureCapitalGainOther` (2026 on) | 5747.01 (A) (35) (100 %, 50 %) |
| `ohSportsGamingWinnings`, `ohCasinoWinnings` (Ohio gaming; added to federal AGI, the federal model has no gambling input) | 5747.20 (B) (7) |
| `resident` = false with `ohSourceIncome`, `ohWages`, `ohBusinessIncome`; `residentState` | 5747.05 (A) (1), (2), 5747.01 (A) (33) (IN KY MI PA WV) |
| `otherStateIncome`, `otherStateTax` (resident) | 5747.05 (B) |
| `childCareExpenses` | 5747.054 (federal IRC 21 credit, 100 % / 25 %) |
| `homeschoolExpenses`, `homeschoolStudents` (default 1) | 5747.72 ($250 a student) |
| `ohSgoContribution` | 5747.73 ($750; $1,500 joint) |
| `ohNonpublicTuition` | 5747.75 ($1,000 / $1,500) |
-/

namespace UsGlobal.StatePitB2
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean
open UsGlobal.StatePitB (arr hr fedAgiEitc? hhAdultSum zeroAdultKeys ohRetirementCredit nonresidentAny anyKey srcOrWages partYearAny partYearNoteFor)

def hasKey (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

/-- The input line with the given adult keys set to zero, whether the adults sit in the line's `household` object
(global/2.0 lines) or at its top. -/
def zeroKeys (keys : List String) (j : Json) : Json :=
  if TaxKernel.K.«household».hasEntry j then UsGlobal.StatePitB.setKey j "household" (zeroAdultKeys keys (j.getObjValD TaxKernel.K.«household».name))
  else zeroAdultKeys keys j

/-! ## Ohio -/

/-- R.C. 5747.025 (A), 5747.05 (E) (2): exemptions and the joint filing credit only below MAGI $750,000 (2025),
$500,000 (2026 and after). -/
def ohMagiCap (y : Nat) : Int := if y == 2025 then 750000 else 500000

/-- R.C. 5747.025 (A), (C): the amounts as last adjusted, $2,400 / $2,150 / $1,900 (Ohio IT 1040 2025 instructions
p. 17). H.B. 96 (136th G.A.) Section 757.120 (A) suspends the 5747.025 (C) and 5747.02 (A) (5) inflation adjustments
for taxable years 2025 and 2026 (LSC final analysis of H.B. 96, p. 457), so the same amounts apply in 2026. -/
def ohExemption (y : Nat) (magi : Int) : Int :=
  if magi ≥ ohMagiCap y then 0 else if magi ≤ 40000 then 2400 else if magi ≤ 80000 then 2150 else 1900

/-- R.C. 5747.02 (A) (3), in 1/100000 dollar: nothing up to $26,050; (b) 2025: $342.00 + 2.75 % over $26,050 to
$100,000, $2,394.32 + 3.125 % over $100,000; (c) 2026 and after: $332.00 + 2.75 % over $26,050 ($26,050 not adjusted
in 2026: H.B. 96 Section 757.120 (A)). -/
def ohNonbusiness (y : Nat) (b : Int) : Int :=
  if b ≤ 26050 then 0
  else if y == 2026 then 33200000 + 2750 * (b - 26050)
  else if b ≤ 100000 then 34200000 + 2750 * (b - 26050)
  else 239432000 + 3125 * (b - 100000)

/-- R.C. 5747.02 (A) (1)-(2), (A) (3) (c) (as amended by H.B. 96, 136th G.A.): 2026 fiduciary tax on
trusts (modified Ohio taxable income) and estates (Ohio taxable income): 1.27448% on income up to
$26,050; $332.00 plus 2.75% of the excess over $26,050. -/
def ohFiduciary2026 (b : Int) : Int :=
  if b ≤ 0 then 0
  else if b ≤ 26050 then divR .halfUp (127448 * b) 10000000
  else divR .halfUp (33200000 + 2750 * (b - 26050)) 100000

/-- 26 CFR § 1.72-9 Table V (Ordinary Life Annuities One Life — Expected Return Multiples), in tenths
of a year, used by R.C. 5747.055 (C) for the Ohio lump sum retirement credit. -/
def ohTableVLifeTenth (age : Int) : Int :=
  let table : Array Int := #[
    766, 756, 747, 737, 727, 717, 707, 697, 688, 678,
    668, 658, 648, 639, 629, 619, 609, 599, 590, 580,
    570, 560, 551, 541, 531, 522, 512, 502, 493, 483,
    473, 464, 454, 444, 435, 425, 415, 406, 396, 387,
    377, 368, 359, 349, 340, 331, 322, 313, 304, 295,
    286, 277, 268, 259, 250, 242, 233, 225, 216, 208,
    200, 192, 184, 176, 168, 160, 153, 146, 139, 132,
    125, 119, 112, 106, 100,  95,  89,  84,  79,  74,
     69,  65,  61,  57,  53,  50,  47,  44,  41,  39,
     37,  34,  32,  30,  28,  27,  25,  23,  21,  19,
     18,  16,  14,  13,  11,  10,   9,   8,   7,   6,
      5
  ]
  let idx := (max 5 (min 115 age) - 5).toNat
  table.getD idx 200

/-- R.C. 5747.055 (C): lump sum retirement credit for taxpayers with MAGI less exemptions under
$100,000. Divide the lump-sum distribution by the taxpayer's remaining life expectancy under 26 CFR
§ 1.72-9 Table V, compute the division (B) retirement income credit on that quotient, and multiply by
that life expectancy. -/
def ohLumpSumRetirementCredit (lumpSum : Int) (age : Int) : Int :=
  if lumpSum ≤ 0 then 0
  else
    let life := ohTableVLifeTenth age
    let q := divR .halfUp (lumpSum * 10) life
    divR .halfUp (ohRetirementCredit q * life) 10

/-- States with an Ohio reciprocity agreement under R.C. 5747.05 (A) (2) (Ohio IT 1040 2025 instructions, Schedule
of Adjustments line 14). -/
def ohReciprocity : List String := ["IN", "KY", "MI", "PA", "WV"]

structure OhR where
  agi : Int
  ohAgi : Int
  magi : Int
  exemption : Int
  nonbusBase : Int
  tbi : Int
  tax : Int
  personal : Int
  nrc : Int
  rc : Int
  additions : Int
  deductions : Int
  deriving Inhabited

def ohCompute (g : CanonGlobal) : Option OhR := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  let (agi0, eitc) ← fedAgiEitc? g g.raw
  let (agiNoSs, _) ← fedAgiEitc? g (zeroKeys ["socialSecurity"] g.raw)
  let (agiNoSsSe, _) ← fedAgiEitc? g (zeroKeys ["socialSecurity", "selfEmployment"] g.raw)
  let married := g.household.married
  let filers := if married then g.household.adults.take 2 else g.household.adults.take 1
  let nonres := nonresidentAny h
  -- 5747.20 (B) (7): Ohio casino and sports gaming winnings (gross income, IRC 61; no federal-model input)
  let gaming := pos (TaxKernel.K.«ohSportsGamingWinnings».int h) + pos (TaxKernel.K.«ohCasinoWinnings».int h)
  -- R.C. 5747.01 (A) (28), 5747.02 (A) (1)-(2), (A) (3) (c): 2026 trust/estate fiduciary schedule (ineligible for BID)
  let ent := TaxKernel.K.«entityType».str h
  if y == 2026 && (ent == "trust" || ent == "estate") then
    let fidInc := pos (TaxKernel.K.«taxableIncome».int h) + pos (TaxKernel.K.«businessIncome».int h) + pos (agi0 + gaming)
    let fidTax := ohFiduciary2026 fidInc
    pure { agi := fidInc, ohAgi := fidInc, magi := fidInc, exemption := 0,
           nonbusBase := fidInc, tbi := 0, tax := fidTax, personal := 0,
           nrc := 0, rc := 0, additions := 0, deductions := 0 }
  else
  let topBi := if y == 2026 then pos (TaxKernel.K.«businessIncome».int h) else 0
  let lumpSum := if y == 2026 then pos (TaxKernel.K.«lumpSumPension».int h) else 0
  let agi := agi0 + gaming + topBi + lumpSum
  let ssIncl := pos (agi0 - agiNoSs)
  let business := pos (agiNoSs - agiNoSsSe) + topBi
  -- additions: (A) (1) other states' bond interest; (A) (17) 5/6 (2/3; whole with a federal NOL) of 168(k)/179
  let bonus := hhAdultSum h "bonusDepreciation"
  let addBonus :=
    if TaxKernel.K.«bonusDepreciationNol».bool h then bonus
    else if TaxKernel.K.«ohWithholdingIncreased10pct».bool h then divR .halfUp (bonus * 2) 3
    else divR .halfUp (bonus * 5) 6
  let additions := pos (TaxKernel.K.«nonOhMuniBondInterest».int h) + addBonus
  -- deductions
  let mfs := TaxKernel.K.«filingStatus».str h == "MFS" || TaxKernel.K.«filingSeparately».bool h
  let bidCap : Int := if y == 2026 && mfs then 125000 else 250000       -- R.C. 5747.01 (A) (28)
  let bid := min business bidCap                                         -- (A) (28)
  let priorBonus := divR .down (pos (TaxKernel.K.«ohBonusAddbackPrior5y».int h)) 5   -- (A) (18) (a) (i)
  let c529 := min (hhAdultSum h "oh529Contribution") (4000 * max 1 (TaxKernel.K.«oh529Beneficiaries».int h 1))   -- 5747.70 (A)
  let homebuyer := min (pos (TaxKernel.K.«ohHomebuyerPlusContribution».int h))
    ((if married then 10000 else 5000) * max 1 (TaxKernel.K.«ohHomebuyerPlusAccounts».int h 1))                  -- 5747.85 (B)
  let pensions := isum (g.household.adults.map (·.pension)) + pos (TaxKernel.K.«retirementIncome».int h)
  let milRet := min (hhAdultSum h "militaryPension") (pos pensions)                                       -- (A) (23)
  let wages := isum (g.household.adults.map (·.wages))
  let milActive := min (hhAdultSum h "activeDutyMilitaryWagesOutOfState") (pos wages)                    -- (A) (21)
  let medical := pos (pos (TaxKernel.K.«medicalExpenses».int h) - divR .down (agi * 75) 1000)                    -- (A) (10) (b)
  let recip := if nonres && ohReciprocity.contains (TaxKernel.K.«residentState».str h)
    then min (pos (TaxKernel.K.«ohWages».int h)) (pos wages) else 0                                              -- (A) (33)
  let vc := if y ≥ 2026 then pos (TaxKernel.K.«ohVentureCapitalGain».int h) + divR .down (pos (TaxKernel.K.«ohVentureCapitalGainOther».int h)) 2 else 0  -- (A) (35)
  let deductions := ssIncl + bid + priorBonus + c529 + homebuyer + milRet + milActive + medical + recip + vc
  let ohAgi := agi + additions - deductions
  let magi := ohAgi + bid
  -- 5747.025: taxpayer, spouse, each dependent; a filer claimable by another has none
  let filerCount : Int :=
    if filers.isEmpty && y == 2026 && (topBi > 0 || lumpSum > 0) then 1 else filers.length
  let nEx : Int := filerCount + g.household.children.length - (if TaxKernel.K.«claimedAsDependent».bool h then 1 else 0)
  let exemption := ohExemption y magi * nEx
  let tbi := business - bid
  let nonbus := ohAgi - tbi
  -- 5747.02 (A) (4): 3 % of taxable business income; exemptions above nonbusiness income reduce it
  let nbBase := pos (nonbus - exemption)
  let tbiTaxed := pos (tbi - pos (exemption - nonbus))
  let tax := divR .halfUp (ohNonbusiness y nbBase + 3000 * tbiTaxed) 100000
  let magiLessEx := magi - exemption
  let small := magiLessEx < 100000
  -- 5747.98 order; (B): each nonrefundable credit at most the tax left after the credits before it
  let take := fun (rem c : Int) => min (pos rem) (pos c)
  let retInc := pos (pensions - milRet) + isum ((arr (h.getObjValD TaxKernel.K.«adults».name)).map (fun a => pos (TaxKernel.K.«iraDistributions».int a)))
  let lsAge : Int := match filers.head? with | some a => a.age | none => TaxKernel.K.«age».int h 65
  let c1 := take tax (if small then
    (if y == 2026 && lumpSum > 0 then ohLumpSumRetirementCredit lumpSum lsAge else ohRetirementCredit retInc)
    else 0)                                                                                -- 5747.055 (B), (C)
  let r1 := tax - c1
  let c2 := take r1 (if small && filers.any (fun a => a.age ≥ 65) then 50 else 0)       -- 5747.055 (F)
  let r2 := r1 - c2
  -- 5747.054: MAGI under $40,000: 25 % (under $20,000: 100 %) of the IRC 21 credit, without the IRC 26 limit
  let kids13 := (g.household.children.filter (fun c => c.age < 13)).length
  let earned := fun (a : Adult) => a.wages + a.selfEmployment
  let eh := (filers.head?.map earned).getD 0
  let es := ((filers.drop 1).head?.map earned).getD 0
  let filing : TaxCode.Individual.Filing := if married then .mfj else if g.household.children.isEmpty then .single else .hoh
  let care := hhAdultSum h "childCareExpenses"
  let fedCdcc := if y == 2026 then TaxCode.Individual.D.cdcc2026 filing kids13 care 0 eh es agi
    else TaxCode.Individual.D.cdcc2025 filing kids13 care 0 eh es agi
  let c3 := take r2 (if magi < 20000 then fedCdcc else if magi < 40000 then divR .halfUp (fedCdcc * 25) 100 else 0)
  let r3 := r2 - c3
  let c4 := take r3 (if magiLessEx < 30000 then 20 * nEx else 0)                       -- 5747.022
  let r4 := r3 - c4
  -- 5747.05 (E): joint return, each spouse at least $500 of non-investment income; 20/15/10/5 %, at most $650
  let earnedOk := fun (a : Adult) => a.wages + a.selfEmployment + a.pension ≥ 500
  let jfcPct : Int := if magiLessEx ≤ 25000 then 20 else if magiLessEx ≤ 50000 then 15 else if magiLessEx ≤ 75000 then 10 else 5
  let c5 := take r4 (if married && filers.length == 2 && filers.all earnedOk && magi < ohMagiCap y
    then min 650 (divR .halfUp (r4 * jfcPct) 100) else 0)
  let r5 := r4 - c5
  let c6 := take r5 (divR .halfUp (eitc * 30) 100)                                      -- 5747.71: 30 % of federal EIC
  let r6 := r5 - c6
  let c7 := take r6 (min (250 * max 1 (TaxKernel.K.«homeschoolStudents».int h 1)) (pos (TaxKernel.K.«homeschoolExpenses».int h)))  -- 5747.72
  let r7 := r6 - c7
  let c8 := take r7 (min (pos (TaxKernel.K.«ohSgoContribution».int h)) (if married then 1500 else 750))   -- 5747.73
  let r8 := r7 - c8
  let c9 := take r8 (min (pos (TaxKernel.K.«ohNonpublicTuition».int h)) (if agi < 50000 then 1000 else 1500))  -- 5747.75
  let r9 := r8 - c9
  -- 5747.05 (A) (1): a nonresident's tax on the part of Ohio AGI not allocable to Ohio (5747.20-.23), as the IT NRC
  -- ratio of the tax left; the BID is taken first against Ohio business income (as 5747.05 (B) (3))
  let ohBi := min (pos (TaxKernel.K.«ohBusinessIncome».int h)) business
  let keyGiven := TaxKernel.K.«ohSourceIncome».hasEntry h || TaxKernel.K.«ohWages».hasEntry h || TaxKernel.K.«ohBusinessIncome».hasEntry h
  let srcGiven := true
  let ohWagesIn := if keyGiven then pos (TaxKernel.K.«ohWages».int h) else pos wages
  let ohPart := min (pos ohAgi) (pos (TaxKernel.K.«ohSourceIncome».int h) + pos (ohWagesIn - recip) + gaming + pos (ohBi - bid))
  let nrc := if nonres && srcGiven && ohAgi > 0 then take r9 (divR .halfUp (r9 * pos (ohAgi - ohPart)) ohAgi) else 0
  let r10 := r9 - nrc
  -- 5747.05 (B): a resident's credit, the lesser of Ohio tax on the income taxed by another state and that state's tax;
  -- (B) (3): the BID is deducted first against business income apportioned to Ohio
  let nonOhBi := min (pos (TaxKernel.K.«nonOhBusinessIncome».int h)) business
  let nonOhTbi := pos (nonOhBi - pos (bid - (business - nonOhBi)))
  let taxedElsewhere := min (pos ohAgi) (pos (TaxKernel.K.«otherStateIncome».int h) + nonOhTbi)
  let otherTax := pos (TaxKernel.K.«otherStateTax».int h)
  let rc := if !nonres && otherTax > 0 && ohAgi > 0 then take r10 (min otherTax (divR .halfUp (r10 * taxedElsewhere) ohAgi)) else 0
  pure { agi, ohAgi, magi, exemption, nonbusBase := nbBase, tbi := tbiTaxed, tax,
         personal := c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9, nrc, rc, additions, deductions }

def ohCharges (g : CanonGlobal) : List Charge :=
  match ohCompute g with
  | none => []
  | some r =>
    [charge .pit "Ohio income tax" r.ohAgi (fun _ => r.nonbusBase + r.tbi) (fun _ => r.tax)
      (credit := r.personal + r.nrc + r.rc) (level := .state)
      (statute := s!"R.C. 5747.01 (A) (federal AGI {r.agi}; additions {r.additions} ((1), (17)); deductions {r.deductions} ((5), (10), (18), (21), (23), (28) business income deduction $250,000, (33), (35), (42), 5747.70); Ohio AGI {r.ohAgi}, MAGI {r.magi}), 5747.025 (exemptions {r.exemption}; $2,400/$2,150/$1,900, none at MAGI {ohMagiCap g.year} or more; H.B. 96 Section 757.120 (A): not adjusted in 2025, 2026), 5747.02 (A) (3) (b) 2025 / (c) 2026 ($332 + 2.75 % over $26,050), (A) (4) (3 % on taxable business income {r.tbi}); 5747.98 order: 5747.055 (B), (F), 5747.054, 5747.022, 5747.05 (E), 5747.71, 5747.72, 5747.73, 5747.75 ({r.personal}), nonresident credit 5747.05 (A) ({r.nrc}), resident credit 5747.05 (B) ({r.rc}); tax years 2025, 2026")]

def ohNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "OH" then [] else
  if g.year != 2025 && g.year != 2026 then ["1100 grade C: Ohio income tax is read only for 2025 and 2026"] else
  (if g.year != 2026 && g.household.married && TaxKernel.K.«filingSeparately».bool h then
    ["1100 grade C: Ohio married-filing-separately ($125,000 business income deduction each, R.C. 5747.01 (A) (28)) is not modelled: the federal model files married couples jointly"] else []) ++
  (if g.year != 2026 && ((h.getObjValD TaxKernel.K.«entityType».name) == Json.str "trust" || (h.getObjValD TaxKernel.K.«entityType».name) == Json.str "estate") then
    ["1100 grade C: Ohio trust and estate income tax (R.C. 5747.02 (A) (1), (2)) is not modelled for a household line"] else []) ++
  (if TaxKernel.K.«lumpSumPension».hasEntry h || TaxKernel.K.«lumpSumDistribution».hasEntry h then
    ["1100 grade C: Ohio lump sum retirement and lump sum distribution credits (R.C. 5747.055 (C)-(G)) are not modelled: no lump-sum input or IRC annuity table"] else []) ++
  (if nonresidentAny h && !(TaxKernel.K.«ohSourceIncome».hasEntry h || TaxKernel.K.«ohWages».hasEntry h || TaxKernel.K.«ohBusinessIncome».hasEntry h) then
    ["1100 grade C: Ohio nonresident with no Ohio-source key (ohSourceIncome, ohWages, ohBusinessIncome): wages read as Ohio-source (5747.20), other income as not allocable to Ohio"] else []) ++
  (if TaxKernel.K.«oh529Contribution».int h > 4000 * max 1 (TaxKernel.K.«oh529Beneficiaries».int h 1) then
    ["1100 grade C: Ohio 529 contributions above $4,000 a beneficiary carry forward (R.C. 5747.70 (A)); later years are not modelled"] else [])

/-! ## North Carolina (G.S. 105-153.4 to 105-153.9), tax years 2025 and 2026

Read from an archived copy of the ncleg.gov section pages (ncleg.gov answers 403). "Code" is the Internal
Revenue Code as enacted as of 1 January 2023 (G.S. 105-228.90 (b) (7)), so IRC 164 real property taxes are capped
at $10,000 (IRC 164 (b) (6) as then enacted). Household keys (optional): `nonNcMuniInterest`,
`municipalBondInterestOutOfState` ((c) (1)); `usTreasuryInterest`, `usBondInterest` ((b) (1) a); adults[]
`socialSecurity` ((b) (3)); `baileyVested` or `baileyPension` ((b) (5)); `militaryRetirement` / `militaryPension`
((b) (5a)); `bonusDepreciation`, `sec179Expense`, `sec179Investment`, `ncAddbackPrior5y` (105-153.6); `mortgageInterest`,
`realEstateTax` / `propertyTaxPaid`, `charitable` / `charitableContributions`, `medicalExpenses`,
`claimOfRightRepayment` ((a) (2)); `nonresidentAlien` ((a) (1)); `resident` = false or `nonresident` with
`ncSourceIncome` / `ncSourceWages` (105-153.4 (b)); `otherStateTaxPaid` / `otherStateTax`, `otherStateIncome`
(105-153.9). -/

/-- G.S. 105-153.7 (a): 4.25 % for taxable years beginning in 2025, 3.99 % after 2025 (in basis points); the
(a1) revenue trigger first acts on taxable years beginning in 2027. -/
def ncRateBp (y : Nat) : Int := if y == 2025 then 425 else 399

/-- G.S. 105-153.5 (a1): deduction a qualifying child by federal AGI and filing status. -/
def ncChildDeduction (status : String) (agi : Int) : Int :=
  let steps : List Int :=
    if status == "mfj" then [40000, 60000, 80000, 100000, 120000, 140000]
    else if status == "hoh" then [30000, 45000, 60000, 75000, 90000, 105000]
    else [20000, 30000, 40000, 50000, 60000, 70000]
  (((steps.zip [3000, 2500, 2000, 1500, 1000, 500]).find? (fun p => agi ≤ p.1)).map (·.2)).getD 0

structure NcR where
  agi : Int
  modAgi : Int
  deduction : Int
  childDed : Int
  ncti : Int
  tax : Int
  credit : Int
  deriving Inhabited

/-- Helper: read a JSON decimal fraction (e.g. 0.01 = 1%) scaled by 10^8, half up. -/
private def ncFracE8? (j : Json) (k : String) : Option Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    some ((2 * n.mantissa * 100000000 + d) / (2 * d))
  | _ => none

private def ncIsFiduciary (h : Json) : Bool :=
  let et := (TaxKernel.K.«entityType».str h).toLower
  et == "trust" || et == "estate" || et == "fiduciary" || TaxKernel.K.«trustIncome».hasEntry h || TaxKernel.K.«fiduciaryTaxableIncome».hasEntry h

def ncCompute (g : CanonGlobal) : Option NcR := do
  let h := hr g
  let y := g.year
  guard (y == 2025 || y == 2026)
  guard (!ncIsFiduciary h)
  let (agi, _) ← fedAgiEitc? g g.raw
  let (agiNoSs, _) ← fedAgiEitc? g (zeroKeys ["socialSecurity"] g.raw)
  -- G.S. 105-153.5(a)(1): MFS standard deduction is $12,750, or $0 if spouse claims itemized deductions (IRC 63(c)(6)(A))
  let fsRaw := (TaxKernel.K.«filingStatus».str h).toLower
  let isMfs := fsRaw == "mfs" || fsRaw == "married_filing_separately" || fsRaw == "marriedfilingseparately" || TaxKernel.K.«filingSeparately».bool h
  let married := g.household.married && !isMfs
  let status :=
    if isMfs then "mfs"
    else if married then "mfj"
    else if g.household.children.isEmpty then "single"
    else "hoh"
  -- (c) (1): other states' obligations' interest; 105-153.6 (a): 85 % of IRC 168(k)/(n); (c): 85 % of IRC 179
  -- expense above the $25,000 dollar limit, reduced by investment over $200,000; 20 % of each add-back deducted in
  -- each of the five following years
  let nonNcMuni := pos (TaxKernel.K.«nonNcMuniInterest».int h) + pos (TaxKernel.K.«municipalBondInterestOutOfState».int h)
  let addBonus := divR .halfUp (hhAdultSum h "bonusDepreciation" * 85) 100
  let s179 := hhAdultSum h "sec179Expense"
  let s179Inv := if TaxKernel.K.«sec179Investment».hasEntry h then pos (TaxKernel.K.«sec179Investment».int h) else s179
  let add179 := divR .halfUp (pos (s179 - pos (25000 - pos (s179Inv - 200000))) * 85) 100
  let priorAdd := divR .down (pos (TaxKernel.K.«ncAddbackPrior5y».int h)) 5
  -- (b) (3) social security and railroad retirement; (b) (1) a U.S. obligations' interest
  let ssIncl := pos (agi - agiNoSs)
  let usOblig := min (pos (TaxKernel.K.«usTreasuryInterest».int h) + pos (TaxKernel.K.«usBondInterest».int h)) (pos agi)
  -- (b) (5) Bailey/Emory/Patton vested government pensions; (b) (5a) uniformed services retirement pay (20 years
  -- or medically retired), not both for one amount
  let pensions := isum (g.household.adults.map (·.pension)) + pos (TaxKernel.K.«retirementIncome».int h) + pos (TaxKernel.K.«pensionIncome».int h)
  let bailey := if TaxKernel.K.«baileyPension».hasEntry h then min (pos (TaxKernel.K.«baileyPension».int h)) pensions
    else if TaxKernel.K.«baileyVested».bool h then pensions else 0
  let milRet := min (hhAdultSum h "militaryRetirement" + hhAdultSum h "militaryPension") (pos (pensions - bailey))
  -- 105-153.5 (c3) (1), (3) (deduction for NC-source income taxed at entity level to taxed S-corp or taxed partnership,
  -- conditioned on entity payment under 105-131.1A (g) / 105-154.1 (f)); (1a), (3a) (resident deduction for out-of-state
  -- PTE income taxed at entity level in another state/DC); (2), (4) (add-back of NC-source net taxable loss from taxed PTE)
  let nonres := nonresidentAny h
  let entityPaid := if TaxKernel.K.«ncPtetEntityPaid».hasEntry h then TaxKernel.K.«ncPtetEntityPaid».bool h else true
  let ptetIncRaw := pos (TaxKernel.K.«ptetDistributiveIncome».int h) + pos (TaxKernel.K.«ncPtetDistributiveIncome».int h)
  let ptetDedNc := if entityPaid then min ptetIncRaw (pos agi) else 0
  let ptetDedOther := if !nonres then min (pos (TaxKernel.K.«otherStatePtetIncome».int h)) (pos (pos agi - ptetDedNc)) else 0
  let ptetLossAdd := pos (TaxKernel.K.«ptetDistributiveLoss».int h) + pos (TaxKernel.K.«ncPtetDistributiveLoss».int h)
  let modAgi := agi + nonNcMuni + addBonus + add179 + ptetLossAdd - priorAdd - ssIncl - usOblig - bailey - milRet - ptetDedNc - ptetDedOther
  -- (a) (1) standard deduction (none for a person not eligible under IRC 63, e.g. a nonresident alien; no amount
  -- for age or blindness); (a) (2) itemized: IRC 163(h) interest + IRC 164 real property tax at most $20,000,
  -- IRC 170, IRC 213 (over 7.5 % of AGI), claim-of-right repayments
  let std : Int :=
    if TaxKernel.K.«nonresidentAlien».bool h || (isMfs && TaxKernel.K.«spouseItemizes».bool h) then 0
    else if married then 25500
    else if status == "hoh" then 19125
    else 12750
  -- IRC 164(b)(6) SALT cap incorporated via G.S. 105-153.5(a)(2)b: $5,000 for MFS, $10,000 otherwise
  let propTax := min (pos (TaxKernel.K.«realEstateTax».int h) + pos (TaxKernel.K.«propertyTaxPaid».int h)) (if isMfs then 5000 else 10000)
  let mortProp := min 20000 (pos (TaxKernel.K.«mortgageInterest».int h) + propTax)
  let charity := min (hhAdultSum h "charitable" + pos (TaxKernel.K.«charitableContributions».int h)) (divR .down (pos agi * 60) 100)
  let medical := pos (pos (TaxKernel.K.«medicalExpenses».int h) - divR .down (pos agi * 75) 1000)
  let rep := pos (TaxKernel.K.«claimOfRightRepayment».int h)
  let claim := if rep > 3000 then rep else pos (rep - divR .down (pos agi * 2) 100)
  let deduction := max std (mortProp + charity + medical + claim)
  -- (a1): each child for whom the IRC 24 credit is allowed (under 17)
  let kids := (g.household.children.filter (fun c => c.age < 17)).length
  let childDed := ncChildDeduction status agi * kids
  let ncti0 := pos (modAgi - deduction - childDed)
  -- 105-153.4 (b): a nonresident's NC taxable income times NC-source gross income over gross income (as modified)
  let src := srcOrWages h ["ncSourceIncome", "ncSourceWages"] (isum (g.household.adults.map (fun a => a.wages + a.selfEmployment)))
  let ncti := if nonres && modAgi > 0 then divR .halfUp (ncti0 * min src modAgi) modAgi else ncti0
  let tax := divR .halfUp (ncti * ncRateBp y) BP
  -- 105-153.9 (a) (2), (d)-(f): residents, credit for tax paid to another state; under (f), no credit is allowed for
  -- taxes paid to another state or DC on income eligible for the G.S. 105-153.5 (c3) deduction
  let otherTaxRegular := pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStateTax».int h)
  let otherPtetTax := pos (TaxKernel.K.«otherStatePtetTaxPaid».int h) + pos (TaxKernel.K.«otherStatePtetPaid».int h)
  let otherTax :=
    (if TaxKernel.K.«otherStateTaxEligibleForC3».bool h then 0 else otherTaxRegular)
    + (if TaxKernel.K.«otherStatePtetIneligibleForC3».bool h then otherPtetTax else 0)
  let otherInc := if TaxKernel.K.«otherStateIncome».hasEntry h then pos (TaxKernel.K.«otherStateIncome».int h) else pos modAgi
  let credit := if !nonres && otherTax > 0 && modAgi > 0 then min tax (min otherTax (divR .halfUp (tax * min otherInc modAgi) modAgi)) else 0
  pure { agi, modAgi, deduction, childDed, ncti, tax, credit }


/-- North Carolina 2026 local property tax rate per $1,000,000 of taxable value ($0.5371 per $100 for Wake County FY 2026-27).
Verified from NCDOR "2026 North Carolina Property Tax Rates for the Last Five Years"
(https://www.ncdor.gov/2026-propertytaxrateslast5yearsxlsx/open, read 2026-12-04, Wake County 2026-27 = $0.5371/$100). -/
def ncLocalRatePerM (o : Json) : Int :=
  if TaxKernel.K.«localRatePerMillion».hasEntry o then pos (TaxKernel.K.«localRatePerMillion».int o)
  else if TaxKernel.K.«localRateBp».hasEntry o then pos (TaxKernel.K.«localRateBp».int o) * 100
  else
    let c := (TaxKernel.K.«county».str o).toLower
    if c == "wake" || c == "" then 5371
    else if c == "dare" then 2632
    else if c == "currituck" then 6000
    else 5371

/-- North Carolina property tax provisions for tax year 2026 only (local ad valorem rates; 0% state rate):
- N.C. Gen. Stat. § 105-277.1 & (a2) (NCDOR 2026 Form AV-9, Part 2): Elderly (age 65+) or totally and permanently disabled
  homestead exclusion of the greater of $25,000 or 50% of appraised value of permanent residence; 2026 prior-year income
  eligibility limit = $38,800.
- N.C. Gen. Stat. § 105-277.1C (NCDOR 2026 Form AV-9, Part 3): Disabled veteran (or unremarried surviving spouse) homestead
  exclusion of the first $45,000 of appraised value of permanent residence; no age or income limit.
- N.C. Gen. Stat. § 105-277.1B (NCDOR 2026 Form AV-9, Part 4): Circuit breaker property tax deferment for owner age 65+ or
  totally/permanently disabled who owned and occupied the residence for at least 5 full years: tax capped at 4% of prior-year
  income if <= $38,800, or 5% if > $38,800 and <= $58,200 (150% of $38,800 for 2026); excess deferred as lien; last 3 years
  due on disqualifying event. Mutually exclusive with §§ 105-277.1 and 105-277.1C (Form AV-9, Part 1).
- N.C. Gen. Stat. §§ 105-277.2, 105-277.4(c) (NCDOR Present-Use Value Program Guide): Agricultural, horticultural, and
  forestland taxed at present-use value with 3-year deferred rollback tax on disqualification.
- N.C. Gen. Stat. § 105-275(33)-(34) (NCDOR Types of Property to be Taxed): Business inventories of manufacturers,
  wholesalers, retailers, and contractors 100% exempt; business equipment appraised Jan 1 at 100% true value.
- N.C. Gen. Stat. § 105-275(31) (NCDOR Types of Property to be Taxed): Intangible personal property and non-business
  household personal effects 100% exempt.
- N.C. Gen. Stat. § 105-333 (NCDOR Public Service Company Section): Public service company property centrally appraised
  annually by NCDOR at 100% true value and allocated to localities for local ad valorem taxation (0% state rate).
- N.C. Gen. Stat. §§ 105-330.2, 105-330.4 (Tag and Tax Together; NCDOR 2026-27 Property Tax Rates workbook, Wake $0.5371/$100,
  Dare $0.2632/$100, Currituck $0.60/$100): "An assessor must appraise a classified motor vehicle at its true value in money as
  prescribed by G.S. 105-283." Taxes on registered classified motor vehicles under the staggered system are due annually at
  registration renewal (15th day of month after expiration). Conditions: year 2026 (modelled); registered classified motor
  vehicle (input flag `registeredVehicleValue`); 100% true value at county/local ad valorem rate (modelled via `ncLocalRatePerM`
  or caller `localRatePerMillion`/`localRateBp`); short-year proration and antique auto $500 cap (§ 105-330.9) not modelled.
- N.C. Gen. Stat. § 20-97(b1), (d): "A city or town may levy an annual municipal vehicle tax upon any vehicle resident in the
  city or town. The aggregate annual municipal vehicle tax levied, including any annual municipal vehicle tax authorized by
  local legislation, may not exceed thirty dollars ($30.00) per vehicle." § 20-97(d): "not more than fifteen dollars ($15.00)
  per year upon each vehicle operated in the city or town as a taxicab." Conditions: year 2026 (modelled); resident in a
  municipality (input flag `municipality` non-empty or `municipalVehicleTaxRate` supplied); statutory cap $30/vehicle ($15/taxicab)
  modelled; municipality-specific rate below cap via `municipalVehicleTaxRate`/`municipalTaxicabTaxRate` (default $30/$15 cap
  when municipality supplied); exempt vehicles not modelled.
- S.L. 1985-525 (SB 716, 1985 Session, grandfathered local acts; Dare County Tax Dept Land Transfer Tax): "The land transfer tax
  rate for Dare County is 1% of the total consideration or value of the interest conveyed." Applies to the 7 grandfathered
  northeastern coastal counties (Dare, Currituck, Camden, Chowan, Pasquotank, Perquimans, Washington) at up to 1% (100 bp).
  Conditions: year 2026 (modelled); real estate conveyance in one of the 7 grandfathered counties (modelled via `county` and
  `realEstateTransferValue`); rate capped at 100 bp (input `localLandTransferRateBp`, default 100 bp); statutory exemptions not modelled. -/
def ncPropertyCharges (y : Nat) (o : Json) (adultAges : List Nat) (adultInc : Int) : List Charge :=
  if y != 2026 then [] else
  let propKeys := ["homeValue", "appraisedValue", "agriculturalLandValue", "presentUseValue",
    "businessInventory", "businessEquipment", "intangibleAssets", "householdPersonalEffects",
    "publicServiceProperty", "registeredVehicleValue", "registeredVehicles", "taxicabs",
    "realEstateTransferValue"]
  if !(propKeys.any (hasKey o ·)) then [] else
  let rate := ncLocalRatePerM o
  let countyLabel := let c := TaxKernel.K.«county».str o; if c == "" then "Wake" else c
  let taxOf (v : Int) : Int := divR .halfUp (pos v * rate) 1000000
  -- 1. Residential homestead property (§§ 105-277.1, 105-277.1(a2), 105-277.1B, 105-277.1C)
  let homeCharges : List Charge :=
    if !(TaxKernel.K.«homeValue».hasEntry o || TaxKernel.K.«appraisedValue».hasEntry o) then [] else
    let homeVal := if TaxKernel.K.«homeValue».hasEntry o then pos (TaxKernel.K.«homeValue».int o) else pos (TaxKernel.K.«appraisedValue».int o)
    let maxAdultAge : Int := adultAges.foldl (fun acc a => max acc (Int.ofNat a)) 0
    let ownerAge : Int := if TaxKernel.K.«age».hasEntry o then TaxKernel.K.«age».int o else maxAdultAge
    let isDisabled := TaxKernel.K.«disabled».bool o || TaxKernel.K.«permanentlyDisabled».bool o || TaxKernel.K.«totallyDisabled».bool o
    let ageOrDisabled := ownerAge >= 65 || isDisabled
    let priorInc : Int :=
      if TaxKernel.K.«priorYearIncome».hasEntry o then pos (TaxKernel.K.«priorYearIncome».int o)
      else if TaxKernel.K.«income».hasEntry o then pos (TaxKernel.K.«income».int o)
      else pos adultInc
    let isDisVet := TaxKernel.K.«disabledVeteran».bool o || TaxKernel.K.«disabledVeteranSurvivingSpouse».bool o
    let prog := (TaxKernel.K.«homesteadProgram».str o).toLower
    let wantCb := TaxKernel.K.«circuitBreaker».bool o || prog == "circuitbreaker" || prog == "circuit_breaker"
    let owned5 := if TaxKernel.K.«yearsOwnedOccupied».hasEntry o then TaxKernel.K.«yearsOwnedOccupied».int o >= 5 else true
    let limit2026 : Int := 38800
    let tier2Limit2026 : Int := 58200
    let elderlyExcl : Int := min homeVal (max 25000 (divR .halfUp homeVal 2))
    let vetExcl : Int := min 45000 homeVal
    let elderlyQual := ageOrDisabled && priorInc <= limit2026
    -- Form AV-9 Part 1: mutually exclusive (owner receives benefit from only one program)
    if wantCb && ageOrDisabled && owned5 && priorInc <= tier2Limit2026 then
      let fullTax := taxOf homeVal
      let capPct := if priorInc <= limit2026 then 4 else 5
      let capAmt := divR .halfUp (priorInc * capPct) 100
      let cappedTax := min fullTax capAmt
      let annualDeferred := pos (fullTax - cappedTax)
      if TaxKernel.K.«circuitBreakerDisqualified».bool o then
        let rollback3 :=
          if TaxKernel.K.«deferredTaxPrior3Years».hasEntry o then pos (TaxKernel.K.«deferredTaxPrior3Years».int o)
          else 3 * annualDeferred
        [charge .propertyRecurrent s!"North Carolina {countyLabel} County residential property tax (circuit breaker rollback)"
          homeVal id (fun _ => fullTax + rollback3) (level := .local)
          (statute := s!"N.C. Gen. Stat. §§ 105-277.1B, 105-277.1(a2): circuit breaker disqualifying event; current tax {fullTax} + 3-year deferred rollback {rollback3} (2026 limits $38,800/$58,200); {y}")]
      else
        [charge .propertyRecurrent s!"North Carolina {countyLabel} County residential property tax (circuit breaker deferment)"
          homeVal id (fun _ => cappedTax) (level := .local)
          (statute := s!"N.C. Gen. Stat. §§ 105-277.1B, 105-277.1(a2): circuit breaker {capPct}% income cap on {priorInc} (2026 limits $38,800/$58,200; full tax {fullTax}, deferred {annualDeferred}); {y}")]
    else if (prog == "veteran" || prog == "disabled_veteran") && isDisVet then
      let taxable := pos (homeVal - vetExcl)
      [charge .propertyRecurrent s!"North Carolina {countyLabel} County residential property tax (disabled veteran exclusion)"
        homeVal (fun _ => taxable) (fun b => taxOf b) (level := .local)
        (statute := s!"N.C. Gen. Stat. § 105-277.1C: disabled veteran homestead exclusion of first $45,000 ({vetExcl} excluded; taxable {taxable}); {y}")]
    else if isDisVet && (!elderlyQual || vetExcl >= elderlyExcl) && prog != "elderly" then
      let taxable := pos (homeVal - vetExcl)
      [charge .propertyRecurrent s!"North Carolina {countyLabel} County residential property tax (disabled veteran exclusion)"
        homeVal (fun _ => taxable) (fun b => taxOf b) (level := .local)
        (statute := s!"N.C. Gen. Stat. § 105-277.1C: disabled veteran homestead exclusion of first $45,000 ({vetExcl} excluded; taxable {taxable}); {y}")]
    else if elderlyQual then
      let taxable := pos (homeVal - elderlyExcl)
      [charge .propertyRecurrent s!"North Carolina {countyLabel} County residential property tax (elderly/disabled exclusion)"
        homeVal (fun _ => taxable) (fun b => taxOf b) (level := .local)
        (statute := s!"N.C. Gen. Stat. §§ 105-277.1, 105-277.1(a2): elderly/disabled homestead exclusion of max($25,000, 50%) = {elderlyExcl} (2026 income limit $38,800; taxable {taxable}); {y}")]
    else
      [charge .propertyRecurrent s!"North Carolina {countyLabel} County residential property tax"
        homeVal id (fun b => taxOf b) (level := .local)
        (statute := s!"N.C. Gen. Stat. § 105-277.1 (no exclusion; 2026 rate {rate}/1,000,000); {y}")]
  -- 2. Present-use value agricultural, horticultural, and forestland (§§ 105-277.2, 105-277.4(c))
  let puvCharges : List Charge :=
    if !(TaxKernel.K.«agriculturalLandValue».hasEntry o || TaxKernel.K.«presentUseValue».hasEntry o) then [] else
    let mkt := pos (TaxKernel.K.«agriculturalLandValue».int o)
    let puv := if TaxKernel.K.«presentUseValue».hasEntry o then pos (TaxKernel.K.«presentUseValue».int o) else mkt
    let mktTax := taxOf mkt
    let puvTax := taxOf puv
    let annualDeferred := pos (mktTax - puvTax)
    if TaxKernel.K.«puvDisqualified».bool o then
      let rollback3 :=
        if TaxKernel.K.«puvDeferred3Years».hasEntry o then pos (TaxKernel.K.«puvDeferred3Years».int o)
        else 3 * annualDeferred
      [charge .propertyRecurrent s!"North Carolina {countyLabel} County present-use value property tax (disqualified rollback)"
        mkt id (fun _ => mktTax + rollback3) (level := .local)
        (statute := s!"N.C. Gen. Stat. §§ 105-277.2, 105-277.4(c): PUV disqualification; current market tax {mktTax} + preceding 3 fiscal years deferred rollback {rollback3}; {y}")]
    else
      [charge .propertyRecurrent s!"North Carolina {countyLabel} County present-use value property tax"
        mkt (fun _ => puv) (fun _ => puvTax) (level := .local)
        (statute := s!"N.C. Gen. Stat. §§ 105-277.2, 105-277.4(c): agricultural/horticultural/forestland taxed at present-use value {puv} (market {mkt}; annual deferred {annualDeferred}); {y}")]
  -- 3. Business inventories exempt (§ 105-275(33)-(34)) and business equipment at 100% true value
  let invCharges : List Charge :=
    if !TaxKernel.K.«businessInventory».hasEntry o then [] else
    let inv := pos (TaxKernel.K.«businessInventory».int o)
    [charge .propertyRecurrent s!"North Carolina {countyLabel} County business inventory property tax (exempt)"
      inv (fun _ => 0) (fun _ => 0) (level := .local)
      (statute := s!"N.C. Gen. Stat. § 105-275(33)-(34): business inventories of manufacturers, wholesalers, retailers, and contractors 100% exempt; {y}")]
  let equipCharges : List Charge :=
    if !TaxKernel.K.«businessEquipment».hasEntry o then [] else
    let eq := pos (TaxKernel.K.«businessEquipment».int o)
    [charge .propertyRecurrent s!"North Carolina {countyLabel} County business equipment property tax"
      eq id (fun b => taxOf b) (level := .local)
      (statute := s!"N.C. Gen. Stat. § 105-275(33)-(34): tangible business equipment appraised Jan 1 at 100% true value ({eq}) at local rate {rate}/1,000,000; {y}")]
  -- 4. Intangible personal property and non-business household personal effects exempt (§ 105-275(31))
  let intangCharges : List Charge :=
    if !(TaxKernel.K.«intangibleAssets».hasEntry o || TaxKernel.K.«householdPersonalEffects».hasEntry o) then [] else
    let val := pos (TaxKernel.K.«intangibleAssets».int o) + pos (TaxKernel.K.«householdPersonalEffects».int o)
    [charge .propertyRecurrent s!"North Carolina {countyLabel} County intangible and non-business personal property tax (exempt)"
      val (fun _ => 0) (fun _ => 0) (level := .local)
      (statute := s!"N.C. Gen. Stat. § 105-275(31): intangible personal property and non-business household personal effects 100% exempt; {y}")]
  -- 5. Public service company property centrally appraised by NCDOR (§ 105-333; local rates, 0% state rate)
  let pscCharges : List Charge :=
    if !TaxKernel.K.«publicServiceProperty».hasEntry o then [] else
    let psc := pos (TaxKernel.K.«publicServiceProperty».int o)
    [charge .propertyRecurrent s!"North Carolina {countyLabel} County public service company property tax"
      psc id (fun b => taxOf b) (level := .local)
      (statute := s!"N.C. Gen. Stat. § 105-333: public service company property centrally appraised by NCDOR at 100% true value ({psc}) and allocated to {countyLabel} County at local rate {rate}/1,000,000 (0% state rate); {y}")]
  -- 6. Registered motor vehicle ad valorem property tax (§§ 105-330.2, 105-330.4, Tag and Tax Together)
  let regVehCharges : List Charge :=
    if !TaxKernel.K.«registeredVehicleValue».hasEntry o then [] else
    let vehVal := pos (TaxKernel.K.«registeredVehicleValue».int o)
    [charge .propertyOther s!"North Carolina {countyLabel} County registered motor vehicle property tax"
      vehVal id (fun b => taxOf b) (level := .local)
      (statute := s!"N.C. Gen. Stat. §§ 105-330.2, 105-330.4: registered classified motor vehicle appraised at 100% true value ({vehVal}) taxed at {countyLabel} County local rate {rate}/1,000,000 via Tag and Tax Together; {y}")]
  -- 7. Municipal motor vehicle license tax (§ 20-97(b1) up to $30/vehicle, § 20-97(d) up to $15/taxicab)
  let muniVehCharges : List Charge :=
    let muni := TaxKernel.K.«municipality».str o
    let muniLabel := if muni == "" then "municipal" else muni
    let vehPart : List Charge :=
      if !TaxKernel.K.«registeredVehicles».hasEntry o then [] else
      if muni == "" && !TaxKernel.K.«municipalVehicleTaxRate».hasEntry o then [] else
      let n := pos (TaxKernel.K.«registeredVehicles».int o)
      let perVeh := if TaxKernel.K.«municipalVehicleTaxRate».hasEntry o then min (pos (TaxKernel.K.«municipalVehicleTaxRate».int o)) 30 else 30
      [charge .useOfGoods s!"North Carolina {muniLabel} municipal motor vehicle license tax"
        n id (fun cnt => cnt * perVeh) (level := .local)
        (statute := s!"N.C. Gen. Stat. § 20-97(b1): municipal motor vehicle tax on {n} resident vehicle(s) in {muniLabel} at ${perVeh}/vehicle (statutory cap $30); {y}")]
    let cabPart : List Charge :=
      if !TaxKernel.K.«taxicabs».hasEntry o then [] else
      if muni == "" && !TaxKernel.K.«municipalTaxicabTaxRate».hasEntry o then [] else
      let tc := pos (TaxKernel.K.«taxicabs».int o)
      let perCab := if TaxKernel.K.«municipalTaxicabTaxRate».hasEntry o then min (pos (TaxKernel.K.«municipalTaxicabTaxRate».int o)) 15 else 15
      [charge .useOfGoods s!"North Carolina {muniLabel} municipal taxicab license tax"
        tc id (fun cnt => cnt * perCab) (level := .local)
        (statute := s!"N.C. Gen. Stat. § 20-97(d): municipal taxicab license tax on {tc} taxicab(s) in {muniLabel} at ${perCab}/taxicab (statutory cap $15); {y}")]
    vehPart ++ cabPart
  -- 8. Local land transfer tax in 7 grandfathered northeastern coastal counties (S.L. 1985-525 / SB 716)
  let lttCharges : List Charge :=
    if !TaxKernel.K.«realEstateTransferValue».hasEntry o then [] else
    let cLower := (TaxKernel.K.«county».str o).toLower
    let grandfathered := ["dare", "currituck", "camden", "chowan", "pasquotank", "perquimans", "washington"]
    if !(grandfathered.contains cLower) then [] else
    let val := pos (TaxKernel.K.«realEstateTransferValue».int o)
    let rateBp := if TaxKernel.K.«localLandTransferRateBp».hasEntry o then min (pos (TaxKernel.K.«localLandTransferRateBp».int o)) 100 else 100
    [charge .transactions s!"North Carolina {countyLabel} County local land transfer tax"
      val id (fun b => divR .halfUp (b * rateBp) BP) (level := .local)
      (statute := s!"S.L. 1985-525 (grandfathered coastal county local acts): {countyLabel} County local land transfer tax at {rateBp} bp (cap 100 bp = 1%) on consideration {val}; {y}")]
  homeCharges ++ puvCharges ++ invCharges ++ equipCharges ++ intangCharges ++ pscCharges ++ regVehCharges ++ muniVehCharges ++ lttCharges

/-- N.C. Gen. Stat. § 105-160.2 (Part 3, §§ 105-160 to 105-160.8): income tax on estates and trusts at the
individual rate levied in G.S. 105-153.7 (4.25% for tax year 2025, 3.99% for tax year 2026). -/
def ncFiduciaryCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if (g.year != 2025 && g.year != 2026) || TaxKernel.K.«usState».str h != "NC" || !ncIsFiduciary h then [] else
  let explicit := pos (TaxKernel.K.«trustIncome».int h) + pos (TaxKernel.K.«fiduciaryTaxableIncome».int h) + pos (TaxKernel.K.«estateIncome».int h)
  let fallback :=
    if TaxKernel.K.«ncTaxableIncome».hasEntry h then pos (TaxKernel.K.«ncTaxableIncome».int h)
    else isum (g.household.adults.map (fun a => a.wages + a.selfEmployment + a.pension))
      + pos g.household.interest + pos g.household.dividends + pos g.household.capitalGains + pos g.household.rentalIncome
  let base := if explicit > 0 then explicit else fallback
  let rateBp := ncRateBp g.year
  let tax := divR .halfUp (base * rateBp) BP
  [charge .pit "North Carolina fiduciary income tax" base (fun _ => base) (fun _ => tax)
    (level := .state)
    (statute := s!"G.S. 105-160.2 (estates and trusts taxable income {base}), 105-153.7(a) ({rateBp} bp; 4.25% in 2025, 3.99% in 2026)")]

/-- N.C. Gen. Stat. § 96-9.2(b)-(c): employer unemployment insurance contribution, experience-rated from
0.06% minimum to 5.76% maximum (1.0% beginning employer rate under (b)); taxable wage base $32,600 (2025)
and $34,200 (2026) (US DOL ETA Significant Provisions of State UI Laws, Jan 2025 / Jan 2026). -/
def ncUiCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if (g.year != 2025 && g.year != 2026) || TaxKernel.K.«usState».str h != "NC" then [] else
  if !(TaxKernel.K.«employer».bool h || TaxKernel.K.«uiExperienceRate».hasEntry h || TaxKernel.K.«uiExperienceRatePct».hasEntry h || TaxKernel.K.«payrollWages».hasEntry h) then [] else
  let wages :=
    if TaxKernel.K.«payrollWages».hasEntry h then pos (TaxKernel.K.«payrollWages».int h)
    else isum (g.household.adults.map (·.wages))
  if wages <= 0 then [] else
  let wageBase : Int := if g.year == 2025 then 32600 else 34200
  let rawRateE8 : Int :=
    if TaxKernel.K.«uiExperienceRate».hasEntry h then (ncFracE8? h "uiExperienceRate").getD 1000000
    else if TaxKernel.K.«uiExperienceRatePct».hasEntry h then divR .halfUp ((ncFracE8? h "uiExperienceRatePct").getD 100000000) 100
    else 1000000
  -- G.S. 96-9.2(c): minimum 0.06% (60,000 / 10^8), maximum 5.76% (5,760,000 / 10^8)
  let rateE8 := min 5760000 (max 60000 rawRateE8)
  let subj := min wages wageBase
  let due := divR .halfUp (subj * rateE8) 100000000
  [charge .sscEmployer "North Carolina employer unemployment insurance" wages (fun _ => subj) (fun _ => due)
    (level := .state)
    (statute := s!"G.S. 96-9.2(b)-(c) (experience-rated 0.06%-5.76%, rateE8={rateE8} on taxable wages {subj} of {wages}, base ${wageBase}); tax years 2025, 2026")]

/-- N.C. Gen. Stat. § 105-163.2(a)-(b) and NCDOR Publication NC-30 (Annualized Wages Method):
employer income tax withholding rate equals the G.S. 105-153.7 rate plus 0.1% (4.35% in 2025, 4.09% in 2026),
applied to annualized wages less standard deduction ($19,125 HOH; $12,750 Single/Married/Surviving Spouse) and
$2,500 per NC-4 withholding allowance, rounded to the nearest whole dollar. -/
def ncWithholdingCharges (g : CanonGlobal) : List Charge :=
  let h := hr g
  if (g.year != 2025 && g.year != 2026) || TaxKernel.K.«usState».str h != "NC" then [] else
  if !(TaxKernel.K.«withholding».bool h || TaxKernel.K.«ncWithholdingAllowances».hasEntry h) then [] else
  let fsRaw := (TaxKernel.K.«filingStatus».str h).toLower
  let isHoh := fsRaw == "hoh" || fsRaw == "head_of_household" || (!g.household.married && !g.household.children.isEmpty && fsRaw == "")
  let stdDed : Int := if isHoh then 19125 else 12750
  let whRateBp : Int := ncRateBp g.year + 10
  let hhAllow := pos (TaxKernel.K.«ncWithholdingAllowances».int h)
  let ads := arr (h.getObjValD TaxKernel.K.«adults».name)
  let adultCharges := ads.zipIdx.filterMap fun (a, i) =>
    let w := pos (TaxKernel.K.«wages».int a)
    if w <= 0 then none else
    let allow := if TaxKernel.K.«ncWithholdingAllowances».hasEntry a then pos (TaxKernel.K.«ncWithholdingAllowances».int a) else hhAllow
    let net := pos (w - stdDed - allow * 2500)
    let due := divR .halfUp (net * whRateBp) BP
    some (charge .payroll "North Carolina employer wage withholding" w (fun _ => net) (fun _ => due)
      (event := s!"adult {i + 1}") (level := .state)
      (statute := s!"G.S. 105-163.2(a)-(b)(1) ({whRateBp} bp = G.S. 105-153.7 + 0.1%); NCDOR Pub. NC-30 Annualized Wages Method (std ${stdDed}, {allow} allowances x $2,500)"))
  if !adultCharges.isEmpty then adultCharges else
  let hw := pos (TaxKernel.K.«wages».int h)
  if hw <= 0 then [] else
  let net := pos (hw - stdDed - hhAllow * 2500)
  let due := divR .halfUp (net * whRateBp) BP
  [charge .payroll "North Carolina employer wage withholding" hw (fun _ => net) (fun _ => due)
    (level := .state)
    (statute := s!"G.S. 105-163.2(a)-(b)(1) ({whRateBp} bp = G.S. 105-153.7 + 0.1%); NCDOR Pub. NC-30 Annualized Wages Method (std ${stdDed}, {hhAllow} allowances x $2,500)")]

def ncCharges (g : CanonGlobal) : List Charge :=
  let pit := match ncCompute g with
    | none => []
    | some r =>
      [charge .pit "North Carolina income tax" r.modAgi (fun _ => r.ncti) (fun _ => r.tax)
        (credit := r.credit) (level := .state)
        (statute := s!"G.S. 105-153.4 (federal AGI {r.agi}; nonresident share (b)), 105-153.5 (b), (c), 105-153.6 (AGI as modified {r.modAgi}), 105-153.5 (a) (standard $12,750/$19,125/$25,500 or itemized; {r.deduction}), (a1) (child deduction {r.childDed}), 105-153.7 (a) ({ncRateBp g.year} bp on {r.ncti}), 105-153.9 (other states {r.credit}); tax years 2025, 2026")]
  let h := hr g
  let prop :=
    if g.year == 2026 && TaxKernel.K.«usState».str h == "NC" then
      let ages := g.household.adults.map (·.age)
      let inc := isum (g.household.adults.map (fun a => a.wages + a.selfEmployment + a.pension))
        + g.household.interest + g.household.dividends + g.household.capitalGains + g.household.rentalIncome
      ncPropertyCharges g.year h ages inc
    else []
  pit ++ ncFiduciaryCharges g ++ ncUiCharges g ++ ncWithholdingCharges g ++ prop

def ncNotes (g : CanonGlobal) : List String :=
  let h := hr g
  if TaxKernel.K.«usState».str h != "NC" then [] else
  partYearNoteFor h "North Carolina" "ncSourceIncome" ++
  if g.year != 2025 && g.year != 2026 then ["1100 grade C: North Carolina income tax is read only for 2025 and 2026"] else
  (if nonresidentAny h && !anyKey h [TaxKernel.K.«ncSourceIncome».name, TaxKernel.K.«ncSourceWages».name] then
    ["1100 grade C: North Carolina nonresident with no ncSourceIncome / ncSourceWages: wages and self-employment income read as NC-source (105-153.4 (b))"] else []) ++

  (if (pos (TaxKernel.K.«otherStateTaxPaid».int h) + pos (TaxKernel.K.«otherStateTax».int h)) > 0 && !TaxKernel.K.«otherStateIncome».hasEntry h then
    ["1100 grade C: North Carolina credit for tax paid to another state without otherStateIncome: all income read as taxed there (G.S. 105-153.9 (a) (2) fraction)"] else [])

/-- North Carolina corporate franchise tax (G.S. 105-122(d2)), C-corporation income tax (G.S. 105-130.3),
and elective pass-through entity taxes for taxed partnerships (G.S. 105-154.1) and taxed S corporations
(G.S. 105-131.1A), tax years 2025 and 2026.
- G.S. 105-122(d2) (eff. taxable years beginning on or after Jan. 1, 2025): C-corp $1.50/$1,000 capped at $500 on
  first $1,000,000 plus $1.50/$1,000 over $1,000,000, minimum $200; S-corp $200 on first $1,000,000 plus $1.50/$1,000
  over $1,000,000, minimum $200.
- G.S. 105-130.3: C-corp State net income tax 2.25% in 2025, 2.00% in 2026 (S-corp not subject).
- G.S. 105-154.1(a)-(b): Taxed partnership PTET at G.S. 105-153.7 rate (4.25% in 2025, 3.99% in 2026) on NC-source
  distributive share of qualifying partners under (a)(1)-(4) only; partners under (a)(5) (pass-through/corporate/tiered)
  are excluded from the base; election barred for publicly traded partnerships (IRC 7704(c)) or ineligible partners.
- G.S. 105-131.1A(b): Taxed S-corporation PTET at G.S. 105-153.7 rate (4.25% in 2025, 3.99% in 2026) on NC-source
  pro rata share of shareholders. -/
def ncCompanyCharges (g : CanonGlobal) : List Charge :=
  let y := g.year
  if g.entity != .company || (y != 2025 && y != 2026) then [] else
  let c := g.raw.getObjValD TaxKernel.K.«company».name
  let pObj := if TaxKernel.K.«ncPtet».hasEntry c then c.getObjValD TaxKernel.K.«ncPtet».name else c
  let isNc := TaxKernel.K.«usState».str c == "NC" || TaxKernel.K.«ncPtet».hasEntry c
  if !isNc then [] else
  let et :=
    let e0 := (TaxKernel.K.«entityType».str pObj).toLower
    if e0 != "" then e0 else (TaxKernel.K.«entityType».str c).toLower
  -- 1. Corporate franchise tax (G.S. 105-122(d2)), skipped if Usb6gTaxes wrapper key is present
  let fran : List Charge :=
    if !TaxKernel.K.«ncNetWorth».hasEntry c then []
    else if et == "s_corp" then
      if TaxKernel.K.«ncSCorpFranchiseTax».hasEntry c then [] else
      let nw := pos (TaxKernel.K.«ncNetWorth».int c)
      [charge .other "North Carolina S-corporation franchise tax" nw id
        (fun x => 200 + divR .halfUp (pos (x - 1000000) * 15) BP)
        (level := .state)
        (statute := s!"N.C. Gen. Stat. § 105-122(d2): S corporation $200 first $1,000,000 + $1.50/$1,000 excess, min $200; {y}")]
    else if et == "c_corp" || et == "corporation" || et == "" then
      if TaxKernel.K.«ncCorporateFranchiseTax».hasEntry c then [] else
      let nw := pos (TaxKernel.K.«ncNetWorth».int c)
      [charge .other "North Carolina corporate franchise tax" nw id
        (fun x =>
          let firstM := min 500 (divR .halfUp (min x 1000000 * 15) BP)
          let excess := divR .halfUp (pos (x - 1000000) * 15) BP
          max (firstM + excess) 200)
        (level := .state)
        (statute := s!"N.C. Gen. Stat. § 105-122(d2): C corporation $1.50/$1,000 capped at $500 on first $1,000,000 + $1.50/$1,000 excess, min $200; {y}")]
    else []
  -- 2. C-corporation corporate income tax (G.S. 105-130.3), skipped if Usb6gTaxes wrapper key is present
  let cit : List Charge :=
    if !TaxKernel.K.«ncNetIncome».hasEntry c || TaxKernel.K.«ncCorporateIncomeTax2026».hasEntry c || TaxKernel.K.«ptetElection».bool c then []
    else if et == "c_corp" || et == "corporation" || et == "" then
      let inc := pos (TaxKernel.K.«ncNetIncome».int c)
      let rate := if y == 2025 then 225 else 200
      [charge .cit "North Carolina corporate income tax" inc id
        (fun x => divR .halfUp (x * rate) BP)
        (level := .state)
        (statute := s!"N.C. Gen. Stat. § 105-130.3: C corporation income tax ({rate} bp); {y}")]
    else []
  -- 3. Elective PTET: taxed partnership (G.S. 105-154.1) and taxed S-corporation (G.S. 105-131.1A)
  let elected := TaxKernel.K.«ptetElection».bool c || TaxKernel.K.«elected».bool pObj || TaxKernel.K.«ptetElection».bool pObj
  let ptet : List Charge :=
    if !elected then [] else
    let inc :=
      if TaxKernel.K.«ncNetIncome».hasEntry pObj then pos (TaxKernel.K.«ncNetIncome».int pObj)
      else if TaxKernel.K.«taxableIncome».hasEntry pObj then pos (TaxKernel.K.«taxableIncome».int pObj)
      else if TaxKernel.K.«ncNetIncome».hasEntry c then pos (TaxKernel.K.«ncNetIncome».int c)
      else pos (TaxKernel.K.«taxableIncome».int c)
    let r := ncRateBp y
    if et == "partnership" then
      let barred := TaxKernel.K.«publiclyTradedPartnership».bool pObj || TaxKernel.K.«publiclyTradedPartnership».bool c
        || TaxKernel.K.«ineligiblePartner».bool pObj || TaxKernel.K.«ineligiblePartner».bool c
      let tiered := TaxKernel.K.«tieredPartner».bool pObj || TaxKernel.K.«tieredPartner».bool c
      let qualBase :=
        if barred then 0
        else if TaxKernel.K.«qualifyingPartnerIncome».hasEntry pObj then
          let q := pos (TaxKernel.K.«qualifyingPartnerIncome».int pObj)
          if inc > 0 then min inc q else q
        else if tiered then
          if TaxKernel.K.«qualifyingPartnerShareBp».hasEntry pObj then
            divR .halfUp (inc * min BP (pos (TaxKernel.K.«qualifyingPartnerShareBp».int pObj))) BP
          else if TaxKernel.K.«tieredPartnerShareBp».hasEntry pObj then
            divR .halfUp (inc * pos (BP - min BP (pos (TaxKernel.K.«tieredPartnerShareBp».int pObj)))) BP
          else 0
        else if TaxKernel.K.«tieredPartnerShareBp».hasEntry pObj then
          divR .halfUp (inc * pos (BP - min BP (pos (TaxKernel.K.«tieredPartnerShareBp».int pObj)))) BP
        else inc
      [charge .cit "North Carolina taxed partnership income tax (PTET)" inc (fun _ => qualBase)
        (fun b => divR .halfUp (b * r) BP)
        (level := .state)
        (statute := s!"N.C. Gen. Stat. §§ 105-154.1(a)-(b), 105-153.7(a): taxed partnership PTET at {r} bp on qualifying (a)(1)-(4) partners' NC-source income ({qualBase}); (a)(5) tiered/pass-through/corporate partners excluded; {y}")]
    else if et == "s_corp" then
      [charge .cit "North Carolina taxed S-corporation income tax (PTET)" inc id
        (fun b => divR .halfUp (b * r) BP)
        (level := .state)
        (statute := s!"N.C. Gen. Stat. §§ 105-131.1A(b), 105-153.7(a): taxed S-corporation PTET at {r} bp on shareholders' NC-source income ({inc}); {y}")]
    else []
  let prop := if y == 2026 then ncPropertyCharges y c [] 0 else []
  fran ++ cit ++ ptet ++ prop

end UsGlobal.StatePitB2

-- B7 statute tests: begin (dollars, tax year 2026, wage-only resident households, federal AGI = wages; expected values by arithmetic from the anchored rate (UsGlobal/Anchors.lean) and the quoted provisions; not the model's output)
section B7Nc
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- N.C.G.S. § 105-153.7 (a): 3.99 % for taxable years beginning after 2025; § 105-153.5 (a) (1): standard deduction
   $12,750 single, $25,500 married filing jointly. Single on 112,750: (112,750 - 12,750) x 3.99 % = 3,990; on 122,750:
   4,389 (3.99 % of 10,000 more = 399); joint on 62,750 + 62,750: (125,500 - 25,500) x 3.99 % = 3,990. -/
-- provenance: statute (N.C.G.S. §§ 105-153.7 (a), 105-153.5 (a) (1), via anchor anchor_UsGlobal_StatePitB2_ncRateBp)
#guard [112750, 122750].map (fun w => (UsGlobal.StatePitB2.ncCompute (b7g s!"\{\"id\":\"u\",\"year\":2026,\"household\":\{\"usState\":\"NC\",\"adults\":[\{\"age\":40,\"wages\":{w}}]}}")).map (·.tax)) == [some 3990, some 4389]
#guard (UsGlobal.StatePitB2.ncCompute (b7g "{\"id\":\"u\",\"year\":2026,\"household\":{\"usState\":\"NC\",\"married\":true,\"adults\":[{\"age\":40,\"wages\":62750},{\"age\":40,\"wages\":62750}]}}")).map (·.tax) == some 3990
end B7Nc
-- B7 statute tests: end
