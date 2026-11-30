import UsGlobal.StatePitUsb2
import TaxCode.Individual.D.DependentCare

/-!
# United States: state personal income taxes of Ohio (2025 and 2026) and, later, GA NC MI VA AZ IN MD

Kept apart from `UsGlobal.States`; `States.statePit` dispatches here. Every amount is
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
open UsGlobal.StatePitB (arr hr fedAgiEitc? hhAdultSum zeroAdultKeys ohRetirementCredit)

def hasKey (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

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
  let (agiNoSs, _) ← fedAgiEitc? g (zeroAdultKeys ["socialSecurity"] g.raw)
  let (agiNoSsSe, _) ← fedAgiEitc? g (zeroAdultKeys ["socialSecurity", "selfEmployment"] g.raw)
  let married := g.household.married
  let filers := if married then g.household.adults.take 2 else g.household.adults.take 1
  let nonres := (h.getObjValD "resident") == Json.bool false
  -- 5747.20 (B) (7): Ohio casino and sports gaming winnings (gross income, IRC 61; no federal-model input)
  let gaming := pos (intField h "ohSportsGamingWinnings") + pos (intField h "ohCasinoWinnings")
  let agi := agi0 + gaming
  let ssIncl := pos (agi0 - agiNoSs)
  let business := pos (agiNoSs - agiNoSsSe)
  -- additions: (A) (1) other states' bond interest; (A) (17) 5/6 (2/3; whole with a federal NOL) of 168(k)/179
  let bonus := hhAdultSum h "bonusDepreciation"
  let addBonus :=
    if boolField h "bonusDepreciationNol" then bonus
    else if boolField h "ohWithholdingIncreased10pct" then divR .halfUp (bonus * 2) 3
    else divR .halfUp (bonus * 5) 6
  let additions := pos (intField h "nonOhMuniBondInterest") + addBonus
  -- deductions
  let bid := min business 250000                                         -- (A) (28)
  let priorBonus := divR .down (pos (intField h "ohBonusAddbackPrior5y")) 5   -- (A) (18) (a) (i)
  let c529 := min (hhAdultSum h "oh529Contribution") (4000 * max 1 (intField h "oh529Beneficiaries" 1))   -- 5747.70 (A)
  let homebuyer := min (pos (intField h "ohHomebuyerPlusContribution"))
    ((if married then 10000 else 5000) * max 1 (intField h "ohHomebuyerPlusAccounts" 1))                  -- 5747.85 (B)
  let pensions := isum (g.household.adults.map (·.pension)) + pos (intField h "retirementIncome")
  let milRet := min (hhAdultSum h "militaryPension") (pos pensions)                                       -- (A) (23)
  let wages := isum (g.household.adults.map (·.wages))
  let milActive := min (hhAdultSum h "activeDutyMilitaryWagesOutOfState") (pos wages)                    -- (A) (21)
  let medical := pos (pos (intField h "medicalExpenses") - divR .down (agi * 75) 1000)                    -- (A) (10) (b)
  let recip := if nonres && ohReciprocity.contains (strField h "residentState")
    then min (pos (intField h "ohWages")) (pos wages) else 0                                              -- (A) (33)
  let vc := if y ≥ 2026 then pos (intField h "ohVentureCapitalGain") + divR .down (pos (intField h "ohVentureCapitalGainOther")) 2 else 0  -- (A) (35)
  let deductions := ssIncl + bid + priorBonus + c529 + homebuyer + milRet + milActive + medical + recip + vc
  let ohAgi := agi + additions - deductions
  let magi := ohAgi + bid
  -- 5747.025: taxpayer, spouse, each dependent; a filer claimable by another has none
  let nEx : Int := filers.length + g.household.children.length - (if boolField h "claimedAsDependent" then 1 else 0)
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
  let retInc := pos (pensions - milRet) + isum ((arr (h.getObjValD "adults")).map (fun a => pos (intField a "iraDistributions")))
  let c1 := take tax (if small then ohRetirementCredit retInc else 0)                   -- 5747.055 (B)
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
  let c7 := take r6 (min (250 * max 1 (intField h "homeschoolStudents" 1)) (pos (intField h "homeschoolExpenses")))  -- 5747.72
  let r7 := r6 - c7
  let c8 := take r7 (min (pos (intField h "ohSgoContribution")) (if married then 1500 else 750))   -- 5747.73
  let r8 := r7 - c8
  let c9 := take r8 (min (pos (intField h "ohNonpublicTuition")) (if agi < 50000 then 1000 else 1500))  -- 5747.75
  let r9 := r8 - c9
  -- 5747.05 (A) (1): a nonresident's tax on the part of Ohio AGI not allocable to Ohio (5747.20-.23), as the IT NRC
  -- ratio of the tax left; the BID is taken first against Ohio business income (as 5747.05 (B) (3))
  let ohBi := min (pos (intField h "ohBusinessIncome")) business
  let srcGiven := hasKey h "ohSourceIncome" || hasKey h "ohWages" || hasKey h "ohBusinessIncome" || gaming > 0
  let ohPart := min (pos ohAgi) (pos (intField h "ohSourceIncome") + pos (pos (intField h "ohWages") - recip) + gaming + pos (ohBi - bid))
  let nrc := if nonres && srcGiven && ohAgi > 0 then take r9 (divR .halfUp (r9 * pos (ohAgi - ohPart)) ohAgi) else 0
  let r10 := r9 - nrc
  -- 5747.05 (B): a resident's credit, the lesser of Ohio tax on the income taxed by another state and that state's tax;
  -- (B) (3): the BID is deducted first against business income apportioned to Ohio
  let nonOhBi := min (pos (intField h "nonOhBusinessIncome")) business
  let nonOhTbi := pos (nonOhBi - pos (bid - (business - nonOhBi)))
  let taxedElsewhere := min (pos ohAgi) (pos (intField h "otherStateIncome") + nonOhTbi)
  let otherTax := pos (intField h "otherStateTax")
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
  if strField h "usState" != "OH" then [] else
  if g.year != 2025 && g.year != 2026 then ["1100 incomplete: Ohio income tax is read only for 2025 and 2026"] else
  (if g.household.married && boolField h "filingSeparately" then
    ["1100 incomplete: Ohio married-filing-separately ($125,000 business income deduction each, R.C. 5747.01 (A) (28)) is not modelled: the federal model files married couples jointly"] else []) ++
  (if (h.getObjValD "entityType") == Json.str "trust" || (h.getObjValD "entityType") == Json.str "estate" then
    ["1100 incomplete: Ohio trust and estate income tax (R.C. 5747.02 (A) (1), (2)) is not modelled for a household line"] else []) ++
  (if hasKey h "lumpSumPension" || hasKey h "lumpSumDistribution" then
    ["1100 incomplete: Ohio lump sum retirement and lump sum distribution credits (R.C. 5747.055 (C)-(G)) are not modelled: no lump-sum input or IRC annuity table"] else []) ++
  (if (h.getObjValD "resident") == Json.bool false && !(hasKey h "ohSourceIncome" || hasKey h "ohWages" || hasKey h "ohBusinessIncome") then
    ["1100 incomplete: Ohio nonresident with no Ohio-source key (ohSourceIncome, ohWages, ohBusinessIncome): all income read as allocable to Ohio, no 5747.05 (A) credit"] else []) ++
  (if intField h "oh529Contribution" > 4000 * max 1 (intField h "oh529Beneficiaries" 1) then
    ["1100 incomplete: Ohio 529 contributions above $4,000 a beneficiary carry forward (R.C. 5747.70 (A)); later years are not modelled"] else [])

end UsGlobal.StatePitB2
