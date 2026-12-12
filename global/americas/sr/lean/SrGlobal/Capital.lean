import SrGlobal.Pit
import SrGlobal.DividendSource

/-!
# Suriname: household capital receipts

Source withholding on specified bond interest is separate from annual personal assessment. The wage computation does not price private capital income.
-/

namespace SrGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

def capF : Family :=
  { name := "1100 household capital receipts", covers := [], run := fun _ input _ => SrGlobal.DividendSource.bondCharges input ++ SrGlobal.DividendSource.settlementCharges input }

def families : List Family := [capF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := (stackUnsupported g).filter fun note => !note.startsWith "additional capital income is routed"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF.run [] { id := "g", household := { id := "g" } } []).isEmpty

end SrGlobal.Capital
