import SiGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `SiTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace SiTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace SiTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain SiTax26.country args

end SiTax26R
