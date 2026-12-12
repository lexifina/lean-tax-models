import R4Common

namespace DjGlobal
open TaxKernel TaxKernel.Global

def absentList : List Absent := []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absentList.length == 0

end DjGlobal
