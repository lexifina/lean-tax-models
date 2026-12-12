import SmGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `SmTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace SmTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace SmTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain SmTax26.country args

end SmTax26R
