import SlGlobal.Corporate
import TaxKernel.WellFormed

/-!
# Sierra Leone 2026: corporate income tax and withholding on non-residents (1200) after the Finance Act 2026 (builder B15)

Research `y2026/research/sl.json` entries 2 and 3 (reviewer R17, grade A): Finance Act 2026 (Act No. 1 of 2026, in operation
1 January 2026), read in full.
* FA 2026 s. 13 (a): Income Tax Act 2000 First Schedule Part III, resident company rate 25 % -> 30 %.
* FA 2026 s. 5 replaces s. 7A (1): the tax payable by a company is the higher of the income tax on its chargeable income
  and the minimum alternate tax, the Part III percentage of turnover (residents 3 %, FA 2023 s. 6; non-residents 2 %,
  FA 2024 s. 11); before 2026 the MAT applied only to a company with an allowable loss. The s. 7A (4) exclusions (FA 2025:
  the first three years after incorporation and others) and the MAT credit are not in the input: not modelled (flagged).
* FA 2026 s. 14 amends the Second Schedule Part II (rates withheld from payments to non-residents): dividends (s. 118)
  15 -> 20 %, interest (s. 119) 15 -> 20 %, management and professional fees 15 -> 20 %, contractors (s. 117) 10 -> 20 %
  (no payment kind for contracts: not modelled); rents and royalties (s. 120) 15 % untouched.
-/

namespace SlGlobal.Y2026
open TaxKernel TaxKernel.Global

def citR26 : CorpRegime := { SlGlobal.citR with sched := Schedule.flat 3000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR26_valid : TaxKernel.Global.CorpRegime.wf citR26 = true := by decide
def minT26 : R4.MinTax := { SlGlobal.minT with bp := 300 }

def p2 : String := "ITA 2000 Second Schedule Part II as amended by the Finance Act 2026 s. 14"
def whtR26 : Wht :=
  { name := "Withholding on payments to non-residents",
    rules := [{ kind := .dividend, rateBp := 2000, statute := p2 ++ " (b): dividends 20 %" },
              { kind := .interest, rateBp := 2000, statute := p2 ++ " (c): interest 20 %" },
              { kind := .services, rateBp := 2000, statute := p2 ++ " (d): management/professional fees 20 %" },
              { kind := .royalty, rateBp := 1500, statute := "ITA 2000 Second Schedule Part II (FA 2024), not amended by the Finance Act 2026: rents and royalties 15 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR26_valid : TaxKernel.Global.Wht.wf whtR26 = true := by decide

def corporate26 : Family :=
  { name := "1200 Corporate income tax", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else
      [R4.citCharge citR26 minT26 (SlGlobal.companyForCIT g) "Income Tax Act 2000 ss. 5(1), 35 (Finance Act 2021 s.12) and First Schedule Part III as amended by the Finance Act 2026 s. 13 (a) (30 %); s. 7A (1) as replaced by the Finance Act 2026 s. 5: the higher of the income tax and the minimum alternate tax of 3 % of turnover (First Schedule Part III, FA 2023 s. 6)" (step := 1)]
      ++ whtR26.charges g.company }

-- CIT 30 % (2025: 25 %); MAT 3 % of turnover when higher (2025 model: no MAT); WHT 20 % (2025: 15 %), royalties 15 % both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR26 minT26 { profit := 10000000, turnover := 100000000 } 1 == 3000000
#guard R4.corpTax SlGlobal.citR SlGlobal.minT { profit := 10000000, turnover := 100000000 } 1 == 2500000
#guard R4.corpTax citR26 minT26 { profit := 1000000, turnover := 400000000 } 1 == 12000000
#guard R4.corpTax SlGlobal.citR SlGlobal.minT { profit := 1000000, turnover := 400000000 } 1 == 250000
#guard R4.corpTax citR26 minT26 { profit := 0, turnover := 100000000 } 1 == 3000000
#guard whtR26.amount { kind := .dividend, amount := 1000000 } == 200000 && SlGlobal.whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR26.amount { kind := .interest, amount := 1000000 } == 200000 && SlGlobal.whtR.amount { kind := .interest, amount := 1000000 } == 150000
#guard whtR26.amount { kind := .services, amount := 1000000 } == 200000 && SlGlobal.whtR.amount { kind := .services, amount := 1000000 } == 150000
#guard whtR26.amount { kind := .royalty, amount := 1000000 } == 150000 && SlGlobal.whtR.amount { kind := .royalty, amount := 1000000 } == 150000

def corporateNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  SlGlobal.financialCostNotes g ++
  ["ITA s. 7A (1) as replaced by the Finance Act 2026 s. 5: the minimum alternate tax (3 % of turnover for residents) applies when higher than the income tax; the s. 7A (4) exclusions (first three years after incorporation and others) and any MAT credit not modelled",
   "Finance Act 2026 s. 14: withholding on payments to non-resident contractors (s. 117) 10 -> 20 %: no payment kind for contracts: not modelled"]

end SlGlobal.Y2026
