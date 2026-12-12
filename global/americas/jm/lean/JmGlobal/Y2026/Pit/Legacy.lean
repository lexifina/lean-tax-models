import JmGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `JmTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace JmTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace JmTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain JmTax26.country args

end JmTax26R
