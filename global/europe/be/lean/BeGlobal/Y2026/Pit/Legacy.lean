import BeGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `BETax/Legacy.lean` (namespace BETax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace BETax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain BETax26.country args

end BETax26R
