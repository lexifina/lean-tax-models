import EsGlobal.Corporate

/-!
# ES 2026: Impuesto sobre Sociedades (1200), LIS DT 44.ª 2 (y2026 S3)

Source: spain-law `estatal/ley/2014/BOE-A-2014-12328/dt-6.md` at HEAD (commit 57854db040, 2026-11-05), the LIS
disposición transitoria cuadragésima cuarta, apartado 2: "Con efectos para los períodos impositivos que se inicien
dentro del año 2026": a) entities with a cifra de negocios of the previous period "inferior a 1 millón de euros": 19 %
"entre 0 y 50.000 euros", 21 % on the rest (2025: 21 % / 22 %); b) entidades de reducida dimensión (art. 101) 23 %
(2025: 24 %). Art. 29.1 (25 %), art. 26.1 and art. 21 as in the 2025 model (research entry 6:
no 2025-26 amending norm touches them; RESEARCH_ERRATA 2026-11-22). The withholding part (TRLIRNR) is unchanged.
The tax year 2026 is the period starting in 2026 (the line's `year`).
-/

namespace EsGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global EsGlobal.Corporate

def cit26 : CorpRegime := { cit with smallSched := Schedule.ofList [(0, 1900), (50000, 2100)] }
def citErd26 : CorpRegime := { citErd with sched := Schedule.flat 2300, smallSched := Schedule.flat 2300 }
def citFor26 (t : Int) : CorpRegime := if 1000000 ≤ t ∧ t < 10000000 then citErd26 else cit26

def citStatute26 : String := "Ley 27/2014 art. 29.1 (25 %), DT 44.ª 2 a) (periods starting in 2026: 19 % / 21 % microempresas), 2 b) (23 % entidades de reducida dimensión, art. 101: cifra de negocios < 10 millones), art. 26.1 (70 %, 1 millón), art. 21 (exención 95 %); spain-law dt-6.md at HEAD (2026-11-05)"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Impuesto sobre Sociedades", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [(citFor26 g.company.turnover).citCharge g.company citStatute26] else [])
       ++ (if g.entity == .company then p10esSw.charges g else []) }]

-- microempresa: 2026 19 % / 21 %, the same case through the 2025 definitions 21 % / 22 %
#guard (citFor26 500000).citTax { profit := 100000, turnover := 500000 } == 20000
#guard (citFor 500000).citTax { profit := 100000, turnover := 500000 } == 21500
#guard (citFor26 999999).citTax { profit := 40000, turnover := 999999 } == 7600
-- reducida dimensión: 23 % (2025: 24 %); boundary at 1 millón and 10 millones
#guard (citFor26 1000000).citTax { profit := 100000, turnover := 1000000 } == 23000
#guard (citFor 1000000).citTax { profit := 100000, turnover := 1000000 } == 24000
#guard (citFor26 5000000).citTax { profit := 1000000, turnover := 5000000 } == 230000
#guard (citFor 5000000).citTax { profit := 1000000, turnover := 5000000 } == 240000
#guard (citFor26 10000000).citTax { profit := 1000000, turnover := 10000000 } == 250000
#guard (citFor 10000000).citTax { profit := 1000000, turnover := 10000000 } == 250000

end EsGlobal.Y2026.Corporate
