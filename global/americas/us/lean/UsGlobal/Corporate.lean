import UsGlobal.Pit

/-!
# United States 2025: federal corporate income tax and withholding on foreign persons (1200)

Source: 26 U.S.C. (Cornell LII, current Code; `usc26_881.txt`, `usc26_1442.txt`).
* **§ 11 (b)**: "The amount of the tax imposed by subsection (a) shall be 21 percent of taxable income."
* **§ 881 (a)**: "a tax of 30 percent of the amount received from sources within the United States by a foreign
  corporation" as interest, dividends, rents, royalties and other FDAP income; § 1442 makes the payer withhold it.
  Portfolio interest (§ 881 (c)) is exempt: flagged. California franchise tax (R&TC § 23151) not read.

**Revision of 2026-11-21, withholding on payments abroad:** services: a payment abroad for services is taken as for services performed outside the US: § 862 (a) (3) makes it foreign-source and § 881 (a) / § 1442 reach only US-source amounts: a cited 0 (services performed in the US: 30 %, flagged).

**FT review (2026-11-21): net operating losses.** 26 U.S.C. § 172 (Cornell LII, fetched 2026-11-21,
) (a) (2): for a taxable year beginning after December 31, 2020 the deduction is "(A) the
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

def citStatute : String := "26 U.S.C. § 11 (b): 21 %; § 172 (a) (2) (B) (NOL deduction at most 80 % of taxable income)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .dividend, rateBp := 3000, statute := "26 U.S.C. §§ 881 (a), 1442: 30 %" }, { kind := .royalty, rateBp := 3000, statute := "26 U.S.C. §§ 881 (a), 1442: 30 %" }, { kind := .interest, rateBp := 3000, statute := "26 U.S.C. §§ 881 (a), 1442: 30 % (portfolio interest exempt, § 881 (c): not modelled)" }, { kind := .services, rateBp := 0, statute := "26 U.S.C. § 862 (a) (3): compensation for services performed without the United States is foreign-source; § 881 (a) taxes US-source amounts only: none withheld" }] }

/-- 2025 fix (I entry 7): California corporation franchise tax.
Cal. R&TC § 23151 (f) (2): 8.84 percent upon the basis of the net income; § 23153 (d) (1): minimum franchise tax of
$800 (the higher is due). § 24416.24 (a), (c): no net operating loss deduction for taxable years beginning in
2024-2026 for a taxpayer with income subject to tax of $1,000,000 or more (below it, § 24416 / IRC § 172 as
conformed: offset in full here). For a stated California company region, all business is taken as in California (no apportionment). -/
def caRegime (co : Company) : CorpRegime :=
  let r : CorpRegime := { name := "California corporation franchise tax", sched := Schedule.flat 884, minFixed := 800 }
  if r.beforeLosses co ≥ 1000000 then { r with lossFull := 0, lossExcessBp := 0 } else r

/-- A stated California company region ("CA" or "US-CA") supplies the location condition of Cal. R&TC § 23151(a) and 26 U.S.C. § 164(a)(3). -/
def inCalifornia (co : Company) : Bool :=
  co.region == "CA" || co.region.startsWith "CA-" || co.region == "US-CA" || co.region.startsWith "US-CA-"

/-- IRC164(a)(3): the California charge is deducted where the company has a stated California region. -/
def federalCompany (co : Company) : Company :=
  if inCalifornia co then { co with profit := co.profit - (caRegime co).citTax co } else co

def citF : Family :=
  let f := corpFamily "1200 Federal corporate income tax" (fun _ => regime)
    (fun _ => citStatute ++ "; 26 U.S.C. § 164 (a) (3): modeled California income tax deducted") wht (fun _ => [])
  { f with run := fun args g prev =>
      let j := g.raw.getObjValD "company"
      let co := match j.getObjVal? "federalDividendStateTax" with
        | .ok _ => if inCalifornia g.company then
            { g.company with profit := g.company.profit - intField j "federalDividendStateTax" }
          else g.company
        | _ => federalCompany g.company
      f.run args { g with company := co } prev }

def caStatute : String :=
  "Cal. R&TC § 23151 (f) (2) (8.84 % of net income), § 23153 (d) (1) (minimum franchise tax $800), § 24416.24 (a), (c) (no NOL deduction in taxable years 2024-2026 when income is $1,000,000 or more) (united-states-california-law)"

def caF : Family :=
  let f := corpFamily "1200 California corporation franchise tax" caRegime (fun _ => caStatute)
    { name := "California corporation franchise tax", rules := [] } (fun _ => [])
  { f with run := fun args g prev =>
      if inCalifornia g.company then
        (f.run args g prev).map (fun c => { c with level := .state })
      else [] }

def families : List Family := [citF, caF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company) "interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company) "the corporate AMT (§ 55, 15 % of adjusted financial statement income above $1 billion) not modelled"
  ++ when (g.entity == .company && inCalifornia g.company) "California franchise tax: all business taken as in California (no apportionment, R&TC § 25128), banks and financial corporations (§ 23186) and the first-year minimum tax exemption (§ 23153 (f)) not inputs, state base = profit plus add-backs minus exempt income before its own NOL rules; modeled state tax paid or accrued deducted from the federal base (26 U.S.C. § 164 (a) (3))"
  ++ when (g.entity == .company && !g.company.paymentsAbroad.isEmpty) "services performed in the United States by the foreign recipient (30 %, §§ 881 (a), 1442) not distinguished: payments abroad for services taken as performed abroad"
  ++ when (g.entity == .company && g.company.lossesForward > 0) "losses brought forward read as post-2017 NOLs (§ 172 (a) (2) (B): 80 % limit); pre-2018 NOLs (unlimited) not separated"

#guard regime.citTax { profit := 1000000 } == 210000
#guard regime.citTax (federalCompany { profit := 1000000, region := "CA" }) == 191436
#guard regime.citTax (federalCompany { profit := 1000000, lossesForward := 5000000, region := "CA" }) == 38287
#guard regime.citTax (federalCompany { profit := 5000, region := "CA" }) == 882
#guard wht.amount { kind := .dividend, amount := 1000000 } == 300000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 300000
#guard wht.amount { kind := .interest, amount := 1000000 } == 300000
#guard wht.amount { kind := .services, amount := 1000000 } == 0
#guard regime.citTax { profit := 1000000, lossesForward := 5000000 } == 42000
#guard regime.citTax { profit := 1000000, lossesForward := 500000 } == 105000
-- 2025 fix guards: 8.84 %, $800 minimum, § 24416.24 NOL suspension at $1,000,000
#guard (caRegime { profit := 1000000 }).citTax { profit := 1000000 } == 88400
#guard (caRegime { profit := 5000 }).citTax { profit := 5000 } == 800
#guard (caRegime { profit := -20000 }).citTax { profit := -20000 } == 800
#guard (caRegime { profit := 2000000, lossesForward := 500000 }).citTax { profit := 2000000, lossesForward := 500000 } == 176800
#guard (caRegime { profit := 500000, lossesForward := 200000 }).citTax { profit := 500000, lossesForward := 200000 } == 26520
#guard (caRegime { profit := 999999, lossesForward := 999999 }).citTax { profit := 999999, lossesForward := 999999 } == 800

end UsGlobal.Corporate
