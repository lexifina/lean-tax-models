import TaxKernel.Global2
import MyGlobal.Model

/-!
# Malaysia 2026: the Non-Employment Injury Scheme (NIS) is listed, not charged (builder Y3, research my 13, reviewer RW2, B)
The Non-Employment Injury Scheme (Lindung 24 Jam) of SOCSO from 1.6.2026 is borne by the employee, 0.75 % of salary for the first two years (ceiling RM 6,000 a month);
from 13.7.2026 it is optional for Malaysian employees (opt-out by declaration) and mandatory for foreign workers (Cabinet 8.7.2026). The line does not say whether an adult is a
foreign worker, nor the months of the year the salary was paid from, so the employee charge is not computed: it is listed for an adult with wages.
-/

namespace MyGlobal.Y2026.Nis
open TaxKernel TaxKernel.Global

def notes26 (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
    (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (_, k) =>
      s!"2200 SOCSO Non-Employment Injury Scheme (employee, 0.75 % of salary to a RM 6,000 monthly ceiling, from 1.6.2026): adult {k + 1}: not computed (grade C): mandatory only for foreign workers from 13.7.2026 and optional for locals, and neither the worker's status nor the months are inputs"

private def one (w : Int) : CanonGlobal := { id := "t", household := { id := "t", adults := [{ wages := w }] } }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (notes26 (one 100000)).length == 1
#guard (notes26 (one 0)).length == 0

end MyGlobal.Y2026.Nis
