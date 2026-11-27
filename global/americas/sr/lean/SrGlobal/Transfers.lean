import SrGlobal.Pit
import SrGlobal.DeedDuty

/-!
# SR: national deed duty (4400)

SrGlobal.DeedDuty applies the standing Zegelwet to ordinary domestic purchases on both dated keys. Other stamp instruments and recurrent property assessments are not priced here.
-/

namespace SrGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (true) "Other stamp instruments and recurrent property assessments are not computed by the deed-duty family."


end SrGlobal.Transfers
