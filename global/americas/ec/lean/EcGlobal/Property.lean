import EcGlobal.Pit

/-!
# EC 2025: Property family — no dated statute text reached (incomplete)

* Inheritance, gift and wealth taxes (LRTI (herencias, legados y donaciones: impuesto a la renta)): tried not read; would unlock: the act's 2025 text.
-/

namespace EcGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon EcGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (true) "Wealth taxes (4200): statute not reached in a dated form (incomplete): not computed"


end EcGlobal.Property
