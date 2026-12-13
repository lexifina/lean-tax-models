import LtGlobal.Corporate
import TaxKernel.Global2
import TaxKernel.WellFormed

/-!
# LT 2026: Pelno mokestis (1200) (builder 2, y2026 S3)

Pelno mokesčio įstatymas 5 str. 1 d. 1 p. as amended by XIV-2774 (read for the 2025 model: 16 % "for 2025 profit only:
17 % from 2026"); TEDB CIT LT 375 situation 2026: 17 % (B). The established independent small-company rate is 7 % from 1.1.2026, with revenue at most EUR300000;
the employee condition is removed (read official VMI2026 guide, slides32-34). Related-unit exclusion remains explicit.
-/

namespace LtGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global

def cit : CorpRegime := { LtGlobal.Corporate.cit with sched := Schedule.flat 1700 }

-- provenance: property (well-formedness of the parameter record)
theorem cit_valid : TaxKernel.Global.CorpRegime.wf cit = true := by decide

/-- VMI 2026 PMĮ 5 str. table: 7 %, revenue ≤ EUR 300000; employee condition removed. -/
def smallCit : CorpRegime := { cit with sched := Schedule.flat 700, lossFull := -1 } -- OWN3 2026-11-29: PMĮ 30 str. 4 d. (2025-01-01 text): small-rate units are outside the 70 % limit

-- provenance: property (well-formedness of the parameter record)
theorem smallCit_valid : TaxKernel.Global.CorpRegime.wf smallCit = true := by decide

def smallEligible (co : Company) : Bool :=
  co.turnover > 0 && co.turnover ≤ 300000 && !co.flags.contains "smallRateExcluded"

def citStatute : String := "Pelno mokesčio įstatymas (IX-675) 5 str. 1 d. 1 p. as amended by XIV-2774: 17 % for profit from 2026 (TEDB CIT LT 2026: 17 %, B)"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Pelno mokestis", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [(if smallEligible g.company then smallCit.citCharge g.company (citStatute ++ "; PMĮ 5 str. 2-3 d.: independent established small units 7 %, revenue ≤ EUR 300000; first-period exemption not inferred") else cit.citCharge g.company citStatute)] else []) }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cit.citTax { profit := 100000, turnover := 10000000 } == 17000
#guard LtGlobal.Corporate.cit.citTax { profit := 100000, turnover := 10000000 } == 16000

/-! Withholding 2026 (builder 5, errata reviewer L3 lt 4, 5): PMĮ 5 str. as amended by XIV-2774 sets 17 % from 2026 for
distributed profits paid to foreign entities (37 str.) and for the 4 str. 4 d. items 4, 6, 7 (real estate, performers
and sportsmen) (2025: 16 %); interest and royalties 10 % and the other rules unchanged (research lt 4, 5, A). -/
def wht26 (w : Wht) : Wht :=
  { w with rules := w.rules.map fun r => if r.rateBp == 1600 then { r with rateBp := 1700, statute := r.statute ++ "; 2026: 17 % (PMĮ 5 str. as amended by XIV-2774; errata reviewer L3 lt 4, 5, A)" } else { r with statute := r.statute ++ "; 2026: unchanged (errata reviewer L3 lt 4, 5)" } }
def p6wht26 : Wht := wht26 LtGlobal.Corporate.p6wht

-- provenance: property (well-formedness of the parameter record)
theorem p6wht26_valid : TaxKernel.Global.Wht.wf p6wht26 = true := by decide
def p8wht26 : Wht := wht26 LtGlobal.Corporate.p8wht2

-- provenance: property (well-formedness of the parameter record)
theorem p8wht26_valid : TaxKernel.Global.Wht.wf p8wht26 = true := by decide

set_option linter.unusedVariables false in
def whtFamilies : List Family :=
  [{ name := "1200 withholding on payments abroad (pass 6)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p6wht26.charges g.company else []) },
   { name := "1200 Pelno mokestis prie šaltinio (paslaugos) (pass 8)", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then p8wht26.charges g.company else []) }]

-- every 16 % rule moves to 17 %, no other rate changes; the dividend rule of the 2025 table is 16 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (p6wht26.rules.map (·.rateBp)) == (LtGlobal.Corporate.p6wht.rules.map fun r => if r.rateBp == 1600 then 1700 else r.rateBp)
#guard (p8wht26.rules.map (·.rateBp)) == (LtGlobal.Corporate.p8wht2.rules.map fun r => if r.rateBp == 1600 then 1700 else r.rateBp)
#guard (LtGlobal.Corporate.p6wht.rules.filter (·.kind == .dividend)).map (·.rateBp) == [1600]
#guard (p6wht26.rules.filter (·.kind == .dividend)).map (·.rateBp) == [1700]
#guard (p8wht26.rules.filter (·.rateBp == 1700)).length == (LtGlobal.Corporate.p8wht2.rules.filter (·.rateBp == 1600)).length

end LtGlobal.Y2026.Corporate

-- B3 statute tests: begin (expected values: arithmetic on the rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/pmi_eseimas_2026_20261211.txt: "snis. Mokesčio tarifai 1. Taikomi šie pelno mokesčio tarifai: 1) Lietuvos vieneto, nuolatinių buveinių apmokestinamasis pelnas apmokestinamas taikant 17 procentų mokesčio tarifą, jeigu šis Į", quoted): 17 % of the profit; a company with profit 1,000,000 / 10,000,000 and no other item owes 170,000 / 1,700,000
#guard LtGlobal.Y2026.Corporate.cit.citTax { profit := 1000000, turnover := 0 } == 170000
#guard LtGlobal.Y2026.Corporate.cit.citTax { profit := 10000000, turnover := 0 } == 1700000
-- B3 statute tests: end
