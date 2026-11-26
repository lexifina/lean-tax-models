import PtGlobal.Corporate

/-!
# PT 2026: IRC (1200) (y2026 S3)

Source: research entries 3-4 (portugal-law at HEAD, A): CIRC art. 87.º n.º 1 taxa geral 19 %
for periods beginning in 2026 (2025: 20 %; 18 % in 2027, 17 % from 2028; Lei 64/2025 art. 3.º n.º 2); n.º 2 PME 15 % on
the first 50 000 € (2025: 16 %; Lei 64/2025 art. 3.º n.º 4). Derrama estadual (art. 87.º-A) unchanged.
-/

namespace PtGlobal.Y2026.Corporate
open TaxKernel TaxKernel.Global PtGlobal.Corporate

def cit26 : CorpRegime := { cit with sched := Schedule.flat 1900, smallSched := Schedule.ofList [(0, 1500), (50000, 1900)] }
def citStatute26 : String := "CIRC art. 87.º n.º 1 (19 %), n.º 2 (15 % sobre os primeiros 50 000 €, PME), na redação da Lei n.º 64/2025 (períodos iniciados em 2026)"

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "1200 Imposto sobre o Rendimento das Pessoas Coletivas", covers := [.cit],
     run := fun args g prev =>
       (if g.entity == .company then [cit26.citCharge g.company citStatute26, derramaCharge g.company] ++ municipalCharges 2026 g else []) }]

#guard cit26.citTax { profit := 100000, turnover := 150000000 } == 19000
#guard cit.citTax { profit := 100000, turnover := 150000000 } == 20000
#guard cit26.citTax { profit := 100000, turnover := 50000000 } == 17000
#guard cit.citTax { profit := 100000, turnover := 50000000 } == 18000
#guard cit26.citTax { profit := 100000, turnover := 50000001 } == 19000

end PtGlobal.Y2026.Corporate
