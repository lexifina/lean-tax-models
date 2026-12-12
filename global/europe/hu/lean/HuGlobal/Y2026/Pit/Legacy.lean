import HuGlobal.Y2026.Pit.Household

-- Copied from the vendored 1.x `HuTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace HuTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace HuTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain HuTax26.country args

end HuTax26R
