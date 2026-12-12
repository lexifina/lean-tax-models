import TtGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `TtTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace TtTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace TtTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain TtTax26.country args

end TtTax26R
