import SrGlobal.Pit

/-!
# SR 2025: Property family — no dated statute text reached (incomplete)

* Inheritance, gift and wealth taxes (registry: none levied (not cited from a text)): tried no statute read; would unlock: a text showing the abolition or absence.
* 2025 fix (2026-11-23, FINDINGS SR 2025-FIX-B15; SR 15): the net wealth tax is levied: the Wet
  Staatsbegroting 2026 (S.B. 2026 no. 82) Middelenbegroting books 51020 Vermogensbelasting (SRD 20 m 2025, 30 m 2026), a
  tax on the net wealth of a taxpayer. The 4200 absent row (Grondwet art. 155 convention) is withdrawn; the act and its
  rates were not read: listed, incomplete.
-/

namespace SrGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon SrGlobal

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (true) "Wealth taxes (4200): statute not reached in a dated form (incomplete): not computed"
  ++ ["4200 Vermogensbelasting: levied (Wet Staatsbegroting 2026, S.B. 2026 no. 82, Middelenbegroting item 51020 Vermogensbelasting, a tax on the net wealth of a taxpayer: SRD 20 m in 2025, 30 m in 2026); the act and its rates not read: not computed (incomplete)"]

#guard absent.isEmpty


end SrGlobal.Property
