import NoGlobal.Y2026.Pit.Household

-- Copied from the vendored 1.x `NOTax/Legacy.lean` by y2026/tools/pit_copy.py (namespace NOTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
namespace NOTax26R
/-- `notax [--oecd]`: `--oecd` = the OECD Taxing Wages convention (unrounded lines, `NOTax26.linesOecd`). -/
def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain (NOTax26.country (args.contains "--oecd")) args

end NOTax26R
