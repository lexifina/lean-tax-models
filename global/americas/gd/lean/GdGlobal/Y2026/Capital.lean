import GdGlobal.Y2026.PitLine
import GdGlobal.Capital

/-!
# GD 2026 capital and rental receipts

The 2026 PIT copy, like 2025, does not read the legacy capital aggregates. The family
leaves these receipts uncomputed; the dated plan carries the country diagnostic.
Source and conditions: GdGlobal.Capital and held Income Tax Act Cap. 149 ss. 8, 25, 29.
-/

namespace GdGlobal.Y2026
open TaxKernel TaxKernel.Global AmerCommon GdGlobal

def capF26 : Family := GdGlobal.Capital.capF

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard capF26.name == GdGlobal.Capital.capF.name
#guard (capF26.run [] { id := "g", household := { id := "g" } } []).length == 0

end GdGlobal.Y2026
