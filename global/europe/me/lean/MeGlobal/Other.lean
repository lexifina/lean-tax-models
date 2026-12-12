import MeGlobal.Pit

/-!
# ME 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes): covered for modelled vehicles by G3Vehicles7 in 2025 and 2026; missing vehicle attributes are reported conditionally
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 current coverage**: national motor vehicle tax uses vehicle class, engine capacity, fuel and first registration inputs; a vehicle lacking required attributes receives a conditional note

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes
-/

namespace MeGlobal.Other
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  []
  ++ (if true then ["6000 Other taxes: not modelled (grade C: registry row: no other notable tax; no provision read)"] else [])


end MeGlobal.Other
