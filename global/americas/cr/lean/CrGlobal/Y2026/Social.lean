import CrGlobal.Social
import CrGlobal.Y2026.Pit.Basic
import TaxKernel.WellFormed

/-! Costa Rica 2026: 2200 CCSS and Banco Popular (employer) (builder 5, errata reviewer L5 cr 15, B).
Reglamento del Seguro de Invalidez, Vejez y Muerte (Reglamento 6898, SINALEVI ficha 26485, version 148515) Transitorio
XI, a table published as an image (OCR): row 1.1.2026-31.12.2028 total 11,66 %: patronos 5,58 % (2025: 5,42 %),
trabajadores 4,33 % (4,17 %), Estado 1,75 %; the OCR printed 5,55 for patronos, corrected by the row sum (5,58 + 4,33 +
1,75 = 11,66). Seguro de Salud art. 62 9,25 % and Banco Popular 0,5 % as read in the current SINALEVI versions. -/
namespace CrGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon CrGlobal CrGlobal.Social

def ivm26 : Contribution := { ivm with sched := Schedule.flat 558 }

-- provenance: property (well-formedness of the parameter record)
theorem ivm26_valid : TaxKernel.Contribution.wf ivm26 = true := by decide
def sscF26 : Family := employerFamily "2200 CCSS and Banco Popular (employer)" [sem, ivm26, bp] "Reglamento Seguro de Salud art. 62 (1) (b) 9.25 %; Reglamento IVM Transitorio XI 5.58 % (2026-2028, SINALEVI v148515, OCR of the table, B); Ley 4351 art. 5 (a) 0.5 %; on the 12 monthly salaries" (inBp := 9231)
def families : List Family := [sscF26]

-- guards: employer IVM 5,58 % (2025 5,42 %) on 1 000 000; health and Banco Popular unchanged; employee IVM 4,33 % in the
-- 2026 PIT copy (4,17 % in the 1.x)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ivm26.amount 1000000 == 55800 && ivm.amount 1000000 == 54200
#guard sem.amount 1000000 == 92500 && bp.amount 1000000 == 5000
#guard CrTax26.ivm 1000000 == 43300 && CrTax.ivm 1000000 == 41700

end CrGlobal.Y2026.Social
