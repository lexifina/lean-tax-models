import R4Common

/-! # KM 2025: headings not levied, each with the provision or absence evidence (gen_pkgs.py) -/

namespace KmGlobal
open TaxKernel TaxKernel.Global

def absentList : List Absent :=
  [{ oecd := .wealth, why := "KM: the general tax code held (cgi2022.txt) has no charging provision on net wealth (full-text search 'impôt sur la fortune / le patrimoine', 'patrimoine net'); edition as held, later finance laws not all checked" }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absentList.length == 1

end KmGlobal
