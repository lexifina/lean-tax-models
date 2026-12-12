import GyGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `GyTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace GyTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace GyTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain GyTax26.country args

end GyTax26R
