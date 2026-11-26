import CrGlobal.Y2026.Pit.Basic

-- Copied from the vendored 1.x `CrTax/Legacy.lean` (namespace CrTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace CrTax26R
def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain CrTax26.country args

end CrTax26R
