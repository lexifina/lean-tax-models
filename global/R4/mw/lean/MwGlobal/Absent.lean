import R4Common

/-! # MW 2025: headings not levied, each with the provision or absence evidence (gen_pkgs.py) -/

namespace MwGlobal
open TaxKernel TaxKernel.Global

def absentList : List Absent :=
  []

#guard absentList.length == 0

end MwGlobal
