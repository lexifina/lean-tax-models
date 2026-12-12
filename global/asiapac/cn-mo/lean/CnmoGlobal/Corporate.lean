import CnmoGlobal.Pit
import TaxKernel.WellFormed

/-!
# Macao 2025: complementary tax on income (1200): not reached

Regulamento do Imposto Complementar de Rendimentos (Lei n.º 21/78/M) and the 2025 budget law (12 % above MOP 600,000) were not fetched (bo.io.gov.mo not tried in this pass).
-/

namespace CnmoGlobal.Corporate
open TaxKernel TaxKernel.Global

/-! ## Imposto complementar de rendimentos, income of 2025 (2025 fix, builder 6, research K cn-mo 2, grade A)
Lei n.º 13/2025 (Orçamento de 2026) art. 22 (BO 2025/52, bo.dsaj.gov.mo/bo/i/2025/52/lei13.asp): for the "rendimentos do
ano económico de 2025" the exemption is MOP 600 000 and the income above it is taxed at 12 %. Model: a company's taxable
profit (kernel CorpRegime base) above MOP 600 000 at 12 %; the Lei n.º 21/78/M deductions, and the Tabela that applies
without a budget clause (income of 2026: the 2027 budget law, not published by 22.11.2026), not modelled. -/
def icr : CorpRegime := { name := "Imposto complementar de rendimentos", sched := Schedule.ofList [(0, 0), (600000, 1200)] }

-- provenance: property (well-formedness of the parameter record)
theorem icr_valid : TaxKernel.Global.CorpRegime.wf icr = true := by decide

def icrSt : String :=
  "Lei n.º 21/78/M; Lei n.º 13/2025 art. 22 (rendimentos de 2025: isenção até MOP 600 000, taxa de 12 % acima)"

def families : List Family :=
  [{ name := "1200 imposto complementar de rendimentos", covers := [.cit],
     run := fun _ g _ => if g.entity != .company then [] else [icr.citCharge g.company icrSt] }]

-- both sides of MOP 600 000; 12 % above
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard icr.citTax { profit := 600000 } == 0
#guard icr.citTax { profit := 600100 } == 12
#guard icr.citTax { profit := 1600000 } == 120000

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 0

end CnmoGlobal.Corporate
