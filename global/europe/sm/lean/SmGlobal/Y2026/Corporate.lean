import SmGlobal.Corporate
import TaxKernel.WellFormed

/-! # SM 2026: IGR persone giuridiche at 18 % (builder 2, y2026 S3)
Legge 12 novembre 2025 n. 141 art. 54 c. 6 (in the coordinated IGR text of 22.12.2025, san-marino-law; research sm.json
entry 3, reviewer C2, A): 18 % instead of the 17 % of Legge 166/2013 art. 43 c. 1 on business income for the tax periods
2026-2030. The withholding families (art. 102-103) are not re-read for 2026 (grade C). -/
namespace SmGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global SmGlobal SmGlobal.Corporate

def cit26 : CorpRegime := { p9cit with sched := Schedule.flat 1800, lossExcessBp := 7000 }

-- provenance: property (well-formedness of the parameter record)
theorem cit26_valid : TaxKernel.Global.CorpRegime.wf cit26 = true := by decide

def st26 : String :=
  "Legge 16 dicembre 2013 n.166 art. 43 c. 1, rate set for the tax periods 2026-2030 by Legge 12 novembre 2025 n.141 art. 54 c. 6 (18%)"

def fam26 : Family :=
  { name := "1200 Imposta generale sui redditi (persone giuridiche) (pass 9)", covers := [.cit],
     run := fun _ g _ => if g.entity == .company then [cit26.citCharge g.company
       (st26 ++ lossCitation g.company
         "L. 141/2025 art. 16 (art. 46 c. 5): in misura non superiore al 70 per cento del reddito imponibile d’impresa per ciascun periodo d’imposta")] else [] }

def families : List Family := [fam26]

def gC : CanonGlobal := { id := "g", household := { id := "g" }, entity := .company, company := { profit := 100000, turnover := 10000000 } }

-- 100 000 profit: 18 000 in 2026, 17 000 through the 2025 definition
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit26.citTax { profit := 100000, turnover := 10000000 } == 18000
#guard p9cit.citTax { profit := 100000, turnover := 10000000 } == 17000
#guard (fam26.run [] gC []).map (·.due) == [18000]
#guard (SmGlobal.Corporate.families.take 1).map (fun f => (f.run [] gC []).map (·.due)) == [[17000]]
-- a household line gets no charge in either year
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (fam26.run [] { gC with entity := .household } []).length == 0

end SmGlobal.Y2026.Corporate
