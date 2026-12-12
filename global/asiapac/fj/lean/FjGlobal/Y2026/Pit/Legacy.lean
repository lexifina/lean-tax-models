import FjGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `FjTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace FjTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace FjTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain FjTax26.country args

end FjTax26R
