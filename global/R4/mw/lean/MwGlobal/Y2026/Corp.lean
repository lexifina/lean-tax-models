import MwGlobal.Model
import TaxKernel.WellFormed

/-!
# Malawi 2026: company income tax (1200) and the VAT inside the excise base (5121), builder B17

Research `y2026/research/mw.json` entry 4 (reviewer R17, A; errata reviewer R17 "MW | 2, 3"): Taxation (Amendment) (No. 2) Act 2025
(Act No. 36 of 2025, published 30.12.2025, read in the MRA copy `R4/fetch/mw10`) s. 6 (a): Taxation Act Eleventh Schedule
para (c)(ii) the additional 10 % now applies to taxable income above K5 billion (K10 billion in the 2025 model: "deleting
the word 'ten' ... substituting therefor the word 'five'"); the company rate stays 30 %. The new minimum alternate tax (s. 66 (3),
66A, para (j): 0.5 % of total turnover for companies with turnover above K5 billion and at least three years in business) and
its credit (s. 66B) are not modelled: the years in business is not an input (listed).
Entry 3 (excise): the VAT charged on the excise-inclusive price, which the base split strips, is 17.5 % from 30.12.2025
(VAT (Amendment) (No. 2) Act 2025, Act No. 37 of 2025 s. 2), not the 16.5 % of the 2025 model: `vatBp` 1750 on the lines that
carry VAT (fuels stay VAT-exempt: 0).
-/

namespace MwGlobal.Y2026.Corp
open TaxKernel TaxKernel.Global

def citR26 : CorpRegime := { MwGlobal.citR with sched := Schedule.ofUpper [(5000000000, 3000)] 4000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR26_valid : TaxKernel.Global.CorpRegime.wf citR26 = true := by decide

def citStatute26 : String :=
  "Taxation Act Cap. 41:01 Eleventh Schedule para (c) as amended by the Taxation (Amendment) (No. 2) Act 2025 (Act No. 36 of 2025 s. 6 (a), from 30.12.2025): 30 % of taxable income and an additional 10 % above K5 billion (K10 billion before); research mw 4, reviewer R17, A; builder B17"

def corporate26 : Family :=
  { MwGlobal.corporate with
    run := fun _ g _ => if g.entity != .company then [] else [R4.citCharge citR26 MwGlobal.minT g.company citStatute26 (step := 1)] }

def accises26 : List R4.Exc :=
  MwGlobal.accises.map fun e =>
    if e.vatBp == 1650 then
      { e with vatBp := 1750, statute := e.statute ++ "; 2026: VAT inside the price 17.5 % from 30.12.2025 (Act No. 37 of 2025 s. 2; errata reviewer R17, builder B17); no excise change in the 2026-27 Budget Policy Statement paras 118-142 (reviewer R17, B)" }
    else
      { e with statute := e.statute ++ "; 2026: no excise change on this line in the 2026-27 Budget Policy Statement paras 118-142 (reviewer R17, B; builder B17)" }

def excise26 : Family := R4.exciseFamily "Excise duty" accises26

def notes26 (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["priority-industry rates, the 5 % surcharge on companies not incorporated in Malawi and mining resource rent tax are not modelled",
   "Act No. 36 of 2025: the minimum alternate tax (0.5 % of total turnover above K5 billion, business of at least three years; Taxation Act s. 66 (3), 66A, Eleventh Schedule para (j)) and its credit (s. 66B) are not modelled: the years in business is not an input"]

-- additional 10 % above K5 billion: profit 6 000 000 000 pays 30 % of 5 bn + 40 % of 1 bn in 2026, 30 % of all in 2025
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR26 MwGlobal.minT { profit := 6000000000, turnover := 100000000000, lossesForward := 0 } 1 == 1900000000
#guard R4.corpTax MwGlobal.citR MwGlobal.minT { profit := 6000000000, turnover := 100000000000, lossesForward := 0 } 1 == 1800000000
-- both sides of K5 billion in 2026, and K10 billion still bites in 2025
#guard R4.corpTax citR26 MwGlobal.minT { profit := 5000000000, turnover := 100000000000, lossesForward := 0 } 1 == 1500000000
#guard R4.corpTax citR26 MwGlobal.minT { profit := 5000000777, turnover := 100000000000, lossesForward := 0 } 1 == 1500000310
#guard R4.corpTax MwGlobal.citR MwGlobal.minT { profit := 10000000777, turnover := 100000000000, lossesForward := 0 } 1 == 3000000310
-- below K5 billion nothing changes
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR26 MwGlobal.minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 300000
-- excise: beer 40 % ad valorem with the VAT 17.5 % inside the price, against 16.5 % in 2025
#guard (accises26.map (·.vatBp)) == (MwGlobal.accises.map fun e => if e.vatBp == 1650 then 1750 else e.vatBp)
#guard (R4.exciseCharges accises26 [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due) != (R4.exciseCharges MwGlobal.accises [{ good := .beer, amount := 10000, quantity := 1000, abvBp := 500 }] []).map (·.due)
#guard (R4.exciseCharges accises26 [{ good := .petrol, amount := 10000, quantity := 1000 }] []).map (·.due) == (R4.exciseCharges MwGlobal.accises [{ good := .petrol, amount := 10000, quantity := 1000 }] []).map (·.due)

-- provenance: statute (Eleventh Schedule para (c) 30 % and (c)(ii) additional 10 % above K5 billion, Act No. 36 of 2025 s. 6 (a); MRA notice 30.12.2025 "below K5 billion ... 30 percent and those in excess of K5 billion at 40 percent")
-- profit 7,000,000,123: 30 % x 5,000,000,000 = 1,500,000,000; 40 % x 2,000,000,123 = 800,000,049.2; total 2,300,000,049 (kwacha down)
#guard R4.corpTax citR26 MwGlobal.minT { profit := 7000000123, turnover := 100000000000, lossesForward := 0 } 1 == 2300000049

end MwGlobal.Y2026.Corp
