import NzGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# New Zealand 2025-26: company tax and NRWT (1200)

Income Tax Act 2007: company rate read in Sch. 1 Part A cl. 2 (version as at 10 July 2026 via the Internet Archive, unchanged since 2011: A, session 8); NRWT rates read in ss. RF 7 and RF 8 (session 12, A).
* **Sch. 1 Part A cl. 2**: companies 28 %.
* **subpart RF**: s. RF 7 (2) general rate for NRWT "payment x 0.15" (interest, royalties); s. RF 8 (2) dividends not fully
  imputed "dividend payment x 0.3".

**Session 12 (year in force), withholding grade A.** Income Tax Act 2007, version as at 1 January 2026 (legislation.govt.nz
PDF `act/public/2007/97/en/2026-01-01.pdf`, Internet Archive 2026-03-19; extract `nz/law/nz_ita2007_RF7-RF9_v20260101.txt`):
s. RF 7 (general rate 0.15) carries no amendment note and s. RF 8 (dividends 0.3) none after 2017, so both rates applied
throughout 2024-25 and 2025-26: no split. Not modelled: approved issuer levy (s. RF 12, 0 % NRWT with 2 % levy), treaty
rates, fully imputed dividends with supplementary dividends (s. RF 9: 15 % / 0 %), non-resident contractors' tax.
-/

namespace NzGlobal.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime :=
  { name := "Income tax on companies",
    sched := Schedule.flat 2800 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

def citStatute : String := "ITA 2007 Sch. 1 Part A cl. 2"

def wht : Wht :=
  { name := "Withholding tax on payments to non-residents", rules := [
      { kind := .dividend, rateBp := 3000, statute := "ITA 2007 s. RF 8 (2) (dividend not fully imputed, x 0.3)" },
      { kind := .interest, rateBp := 1500, statute := "ITA 2007 s. RF 7 (2) (x 0.15)" },
      { kind := .royalty, rateBp := 1500, statute := "ITA 2007 s. RF 7 (2) (x 0.15)" },
      WhtRule.zero .services "ITA 2007 s. RF 7 (1): NRWT applies only to 'non-resident passive income' (interest, royalties, dividends, YA 1); fees for services are not non-resident passive income; non-resident contractors tax (s. RD 18) only applies to services performed in New Zealand: 0 %" ] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/-- ITA 2007 s DI 5(1) (inserted with effect 22 May 2025, amended 30 March 2026): deduction "0.2 × (expenditure −
contribution)" = 20 %. -/
def investmentBoostPct : Int := 20

/-- Investment Boost (Income Tax Act 2007 subpart DI, in force 22 May 2025), as set out by Inland Revenue, "New assets -
Investment Boost" (ird.govt.nz, pages last updated 8 December 2025 and 31 March 2026): "From 22 May 2025, businesses can
claim 20% of the cost of new assets as an expense, then claim depreciation as usual on the remaining 80%"; "There is no
limit to the value of new investments you can claim Investment Boost for"; not for second-hand assets sourced from New
Zealand, residential buildings or most fixed-life intangible assets. Input: `company.nzInvestmentBoostCost` = cost of
new investment assets first available for use in the income year (business share); the stated profit is the profit
before the deduction. Income on a later change of use is not modelled. -/
def investmentBoost (g : CanonGlobal) : Int :=
  if g.entity != .company || g.year < 2026 then 0 else
  let c := TaxKernel.K.«nzInvestmentBoostCost».int (g.raw.getObjValD TaxKernel.K.«company».name) 0
  if c > 0 then c * investmentBoostPct / 100 else 0

def families : List Family :=
  [{ name := "1200 corporate income tax and withholding", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else
       [cit.citCharge { g.company with profit := g.company.profit - investmentBoost g }
           (citStatute ++ (if investmentBoost g > 0 then s!"; ITA 2007 subpart DI (Investment Boost): deduction {investmentBoost g} = 20 % of the cost of new investment assets first available for use in the year" else ""))]
       ++ wht.charges g.company }]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  (if true then ["imputation credits, the approved issuer levy and the 15 % rate on fully imputed dividends not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 1000000 } == 280000
#guard wht.amount { kind := .dividend, amount := 1000 } == 300
#guard wht.amount { kind := .interest, amount := 1000 } == 150
#guard wht.amount { kind := .royalty, amount := 1000 } == 150

/- O6C probe pins. Investment Boost: 0.2 x 1,234,567 = 246,913.4 -> 246913 (rounded down). NRWT: 0.3 x 7,654,321 =
2,296,296.3 -> 2296296; 0.15 x 7,654,321 = 1,148,148.15 -> 1148148. -/
-- provenance: statute (law/ita2007_di05_mirror.md, ITA 2007 s DI 5(1) in force 2026: "0.2 × (expenditure − contribution)")
def o6cIb : CanonGlobal :=
  { id := "h", household := default, entity := .company, year := 2026,
    raw := Lean.Json.mkObj [(TaxKernel.K.«company».name, Lean.Json.mkObj [(TaxKernel.K.«nzInvestmentBoostCost».name, (1234567 : Int))])] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard investmentBoost o6cIb == 246913
-- provenance: statute (law/nz_ita2007_RF7-RF9_v20260101.txt sha256 e02b75e3da71f3bc...: s RF 7(2) "0.15", s RF 8(2) "0.3"; version 1 January 2026)
#guard (wht.amount { kind := .dividend, amount := 7654321 }, wht.amount { kind := .interest, amount := 7654321 }, wht.amount { kind := .royalty, amount := 7654321 }) == (2296296, 1148148, 1148148)

end NzGlobal.Corporate
