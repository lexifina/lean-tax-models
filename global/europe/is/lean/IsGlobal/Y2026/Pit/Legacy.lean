import IsGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `IsTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace IsTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace IsTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain IsTax26.country args

end IsTax26R
