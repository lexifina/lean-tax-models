import UsGlobal.Place
import UsGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import UsGlobal.FamilyIds

/-!
# United States 2025: federal corporate income tax and withholding on foreign persons (1200)

Source: 26 U.S.C. (Cornell LII, current Code; `us/law/usc26_11.txt`, `usc26_881.txt`, `usc26_1442.txt`).
* **§ 11 (b)**: "The amount of the tax imposed by subsection (a) shall be 21 percent of taxable income."
* **§ 881 (a)**: "a tax of 30 percent of the amount received from sources within the United States by a foreign
  corporation" as interest, dividends, rents, royalties and other FDAP income; § 1442 makes the payer withhold it.
  Portfolio interest (§ 881 (c)) is exempt: flagged. California franchise tax (R&TC § 23151) not read.

**Pass 7 (2026-11-21), withholding on payments abroad:** services: a payment abroad for services is taken as for services performed outside the US: § 862 (a) (3) makes it foreign-source and § 881 (a) / § 1442 reach only US-source amounts: a cited 0 (services performed in the US: 30 %, flagged).

**FT review (2026-11-21, third pass): net operating losses.** 26 U.S.C. § 172 (Cornell LII, fetched 2026-11-21,
`us/law/usc26_172.txt`) (a) (2): for a taxable year beginning after December 31, 2020 the deduction is "(A) the
aggregate amount of net operating losses arising in taxable years beginning before January 1, 2018 ... plus (B) the
lesser of— (i) the aggregate amount of net operating losses arising in taxable years beginning after December 31, 2017
... or (ii) 80 percent of the excess (if any) of— (I) taxable income computed without regard to the deductions under
this section and sections 199A and 250, over (II) the amount determined under subparagraph (A)." The entity's
`lossesForward` are read as post-2017 losses (the pre-2018 kind, unlimited, flagged).
-/

namespace UsGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon UsGlobal

def regime : CorpRegime :=
  { name := "Federal corporate income tax", sched := Schedule.flat 2100, lossFull := 0, lossExcessBp := 8000 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

/-- 26 U.S.C. §§ 163 (j) (3), 448 (c): small-business gross receipts threshold ($31,000,000 for 2025, Rev. Proc. 2024-40 § 3.31; $32,000,000 for 2026, Rev. Proc. 2025-32 § 4.30). -/
def grossReceiptsLimit (year : Nat) : Int :=
  if year ≥ 2026 then 32000000 else 31000000

/-- 26 U.S.C. § 163 (j) (1), (3): paragraph (1) limits business interest generally unless the taxpayer (other than a § 448 (a) (3) tax shelter) establishes gross receipts meeting § 448 (c) (explicit numeric `turnover` at or below `grossReceiptsLimit year`). -/
def hasTurnover (co : Company) (coRaw : Lean.Json) : Bool :=
  co.turnover > 0 || match coRaw.getObjVal? TaxKernel.K.«turnover».name with | .ok (.num _) => true | _ => false

def subjectTo163j (year : Nat) (co : Company) (coRaw : Lean.Json := Lean.Json.null) : Bool :=
  TaxKernel.K.«taxShelter».bool coRaw || !hasTurnover co coRaw || co.turnover > grossReceiptsLimit year

/-- 26 U.S.C. § 163 (j) (1) (B), (8) (A) (v) (as amended by Pub. L. 119-21 § 70303 (a) for taxable years beginning after Dec. 31, 2024): business interest deduction capped at 30 % of EBITDA when subject to § 163 (j). -/
def regimeFor (year : Nat) (co : Company) (coRaw : Lean.Json := Lean.Json.null) : CorpRegime :=
  if subjectTo163j year co coRaw then { regime with interestCapBp := 3000 } else regime

/-- 26 U.S.C. § 163 (j) (2): disallowed business interest carried forward is treated as business interest paid or accrued in the succeeding taxable year. -/
def applyCarryforward163j (year : Nat) (co : Company) (coRaw : Lean.Json := Lean.Json.null) : Company :=
  let bf := pos (TaxKernel.K.«interestCarriedForward».int coRaw)
  if bf == 0 then co else
  let eb := CorpRegime.ebitdaOf co
  let ded := if subjectTo163j year co coRaw then
      let cap := divR .down (3000 * pos eb) BP
      min bf (pos (cap - pos co.interestExpense))
    else bf
  if ded == 0 then co
  else { co with profit := co.profit - ded, ebitda := if co.ebitda == 0 then eb else co.ebitda }

def citStatute : String := "26 U.S.C. § 11 (b): 21 %; § 163 (j) (1)-(3), (8) (A) (v) (Pub. L. 119-21 § 70303: business interest limited to 30 % of EBITDA above § 448 (c) gross receipts threshold); § 172 (a) (2) (B) (NOL deduction at most 80 % of taxable income)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 3000, statute := "26 U.S.C. §§ 881 (a), 1442: 30 %" }, { kind := .royalty, rateBp := 3000, statute := "26 U.S.C. §§ 881 (a), 1442: 30 %" }, { kind := .interest, rateBp := 3000, statute := "26 U.S.C. §§ 881 (a), 1442: 30 % (portfolio interest exempt, § 881 (c): not modelled)" }, { kind := .services, rateBp := 0, statute := "26 U.S.C. § 862 (a) (3): compensation for services performed without the United States is foreign-source; § 881 (a) taxes US-source amounts only: none withheld" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- 2025 fix (builder 5, research reviewer I c2025/us.json entry 7): California corporation franchise tax.
Cal. R&TC § 23151 (f) (2): 8.84 percent upon the basis of the net income; § 23153 (d) (1): minimum franchise tax of
$800 (the higher is due). § 24416.24 (a), (c): no net operating loss deduction for taxable years beginning in
2024-2026 for a taxpayer with income subject to tax of $1,000,000 or more (below it, § 24416 / IRC § 172 as
conformed: offset in full here). For a stated California company region, all business is taken as in California (no apportionment). -/
def caRegime (co : Company) : CorpRegime :=
  let r : CorpRegime := { name := "California corporation franchise tax", sched := Schedule.flat 884, minFixed := 800 }
  if r.beforeLosses co ≥ 1000000 then { r with lossFull := 0, lossExcessBp := 0 } else r

/-- A stated California company region ("CA" or "US-CA") supplies the location condition of Cal. R&TC § 23151(a) and 26 U.S.C. § 164(a)(3). -/
def inCalifornia (co : Company) : Bool :=
  (UsGlobal.UsPlace.ofText co.region).isCalifornia

/-- IRC164(a)(3): the California charge is deducted where the company has a stated California region. -/
def federalCompany (co : Company) : Company :=
  if inCalifornia co then { co with profit := co.profit - (caRegime co).citTax co } else co

def runCitF (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let j := g.raw.getObjValD TaxKernel.K.«company».name
  let f := corpFamily "1200 Federal corporate income tax" (fun co => regimeFor g.year co j)
    (fun _ => citStatute ++ "; 26 U.S.C. § 164 (a) (3): modeled California income tax deducted") wht (fun _ => [])
  let co0 := match j.getObjVal? TaxKernel.K.«federalDividendStateTax».name with
    | .ok _ => if inCalifornia g.company then
        { g.company with profit := g.company.profit - TaxKernel.K.«federalDividendStateTax».int j }
      else g.company
    | _ => federalCompany g.company
  let co := applyCarryforward163j g.year co0 j
  f.run args { g with company := co } prev

def citF : Family :=
  let fBase := corpFamily "1200 Federal corporate income tax" (fun co => regimeFor 2025 co)
    (fun _ => citStatute ++ "; 26 U.S.C. § 164 (a) (3): modeled California income tax deducted") wht (fun _ => [])
  { fBase with run := runCitF }

def caStatute : String :=
  "Cal. R&TC § 23151 (f) (2) (8.84 % of net income), § 23153 (d) (1) (minimum franchise tax $800), § 24416.24 (a), (c) (no NOL deduction in taxable years 2024-2026 when income is $1,000,000 or more) (united-states-california-law)"

def caF : Family :=
  let f := corpFamily "1200 California corporation franchise tax" caRegime (fun _ => caStatute)
    { name := "California corporation franchise tax", rules := [] } (fun _ => [])
  { f with id := some UsGlobal.FamilyIds.caFranchise, run := fun args g prev =>
      if inCalifornia g.company then
        (f.run args g prev).map (fun c => { c with level := .state })
      else [] }

def families : List Family := [citF, caF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "§ 163 (j) business interest income / floor plan financing interest (§ 163 (j) (1) (A), (C)) and 3-year prior gross receipts averaging (§ 448 (c)) not separate inputs: 30 % EBITDA cap applied on current turnover above § 448 (c) limit"
  ++ when (g.entity == .company) "the corporate AMT (§ 55, 15 % of adjusted financial statement income above $1 billion) not modelled"
  ++ when (g.entity == .company && inCalifornia g.company) "California franchise tax: all business taken as in California (no apportionment, R&TC § 25128), banks and financial corporations (§ 23186) and the first-year minimum tax exemption (§ 23153 (f)) not inputs, state base = profit plus add-backs minus exempt income before its own NOL rules; modeled state tax paid or accrued deducted from the federal base (26 U.S.C. § 164 (a) (3))"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "services performed in the United States by the foreign recipient (30 %, §§ 881 (a), 1442) not distinguished: payments abroad for services taken as performed abroad"
  ++ when (g.entity == .company && g.company.lossesForward > 0) "losses brought forward read as post-2017 NOLs (§ 172 (a) (2) (B): 80 % limit); pre-2018 NOLs (unlimited) not separated"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 210000
-- 26 U.S.C. § 163 (j) (1)-(3), (8) (A) (v) (Pub. L. 119-21 § 70303; Rev. Proc. 2024-40 § 3.31; Rev. Proc. 2025-32 § 4.30)
#guard (regimeFor 2025 { profit := 6000000, interestExpense := 4000000, ebitda := 10000000, turnover := 50000000 }).interestDisallowed { profit := 6000000, interestExpense := 4000000, ebitda := 10000000, turnover := 50000000 } == 1000000
#guard (regimeFor 2025 { profit := 600000, interestExpense := 400000, ebitda := 1000000, turnover := 31000000 }).interestDisallowed { profit := 600000, interestExpense := 400000, ebitda := 1000000, turnover := 31000000 } == 0
#guard (regimeFor 2026 { profit := 6000000, interestExpense := 4000000, ebitda := 10000000, turnover := 32000000 }).interestDisallowed { profit := 6000000, interestExpense := 4000000, ebitda := 10000000, turnover := 32000000 } == 0
#guard (regimeFor 2026 { profit := 6000000, interestExpense := 4000000, ebitda := 10000000, turnover := 32000001 }).interestDisallowed { profit := 6000000, interestExpense := 4000000, ebitda := 10000000, turnover := 32000001 } == 1000000
#guard regime.citTax (federalCompany { profit := 1000000, region := "CA" }) == 191436
#guard regime.citTax (federalCompany { profit := 1000000, lossesForward := 5000000, region := "CA" }) == 38287
#guard regime.citTax (federalCompany { profit := 5000, region := "CA" }) == 882
#guard wht.amount { kind := .dividend, amount := 1000000 } == 300000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 300000
#guard wht.amount { kind := .interest, amount := 1000000 } == 300000
#guard wht.amount { kind := .services, amount := 1000000 } == 0
#guard regime.citTax { profit := 1000000, lossesForward := 5000000 } == 42000
#guard regime.citTax { profit := 1000000, lossesForward := 500000 } == 105000
-- 2025 fix guards (builder 5): 8.84 %, $800 minimum, § 24416.24 NOL suspension at $1,000,000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (caRegime { profit := 1000000 }).citTax { profit := 1000000 } == 88400
#guard (caRegime { profit := 5000 }).citTax { profit := 5000 } == 800
#guard (caRegime { profit := -20000 }).citTax { profit := -20000 } == 800
#guard (caRegime { profit := 2000000, lossesForward := 500000 }).citTax { profit := 2000000, lossesForward := 500000 } == 176800
#guard (caRegime { profit := 500000, lossesForward := 200000 }).citTax { profit := 500000, lossesForward := 200000 } == 26520
#guard (caRegime { profit := 999999, lossesForward := 999999 }).citTax { profit := 999999, lossesForward := 999999 } == 800

end UsGlobal.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3, applied by B4; not the model's output)
-- provenance: statute (law/usc26_11_olrc_20261211.txt: "imposed for each taxable year on the taxable income of every corporation. (b) Amount of tax The amount of the tax imposed by subsection (a) shall be 21 percent of taxable income. (c) Except", quoted): 21 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 210,000 / 2,100,000
#guard UsGlobal.Corporate.regime.citTax { profit := 1000000, turnover := 0 } == 210000
#guard UsGlobal.Corporate.regime.citTax { profit := 10000000, turnover := 0 } == 2100000
-- B3 statute tests: end

-- B5 statute tests: begin (dollars; expected values from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (26 U.S.C. § 163 (j) (3) with § 448 (c) (1), (4): small business exemption for average gross receipts not exceeding $25,000,000 indexed, $31,000,000 for 2025 (Rev. Proc. 2024-40) and $32,000,000 for 2026 (Rev. Proc. 2025-32), via anchor anchor_UsGlobal_Corporate_grossReceiptsLimit): turnover at the limit and $1 above, 2025 and 2026
#guard UsGlobal.Corporate.subjectTo163j 2026 { turnover := 32000000 } == false
#guard UsGlobal.Corporate.subjectTo163j 2026 { turnover := 32000001 } == true
#guard UsGlobal.Corporate.subjectTo163j 2025 { turnover := 31000000 } == false
#guard UsGlobal.Corporate.subjectTo163j 2025 { turnover := 31000001 } == true
-- B5 statute tests: end
