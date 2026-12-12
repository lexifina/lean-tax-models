import RsGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `RsTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace RsTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace RsTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain RsTax26.country args

end RsTax26R
