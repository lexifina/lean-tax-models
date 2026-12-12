import LvGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `LvTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace LvTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace LvTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain LvTax26.country args

end LvTax26R
