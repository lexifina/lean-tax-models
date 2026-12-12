import SkGlobal.Y2026.Pit.Country

-- Copied from the vendored 1.x `SkTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace SkTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace SkTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain SkTax26.country args

end SkTax26R
