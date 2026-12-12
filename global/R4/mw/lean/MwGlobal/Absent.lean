import R4Common

/-! # MW 2025: headings not levied, each with the provision or absence evidence (gen_pkgs.py) -/

namespace MwGlobal
open TaxKernel TaxKernel.Global

def absentList : List Absent :=
  []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absentList.length == 0

end MwGlobal
