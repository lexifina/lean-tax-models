import ChGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `ChTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace ChTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace ChTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain ChTax26.country args

end ChTax26R
