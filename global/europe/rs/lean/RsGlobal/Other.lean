import RsGlobal.Pit

/-!
# RS 2025: Other family not reached (incomplete)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed; national vs municipal frame to be recorded with the act

* **6000 triage**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes
-/

namespace RsGlobal.Other
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if true then ["5200 Taxes on use of goods (motor vehicle taxes): not modelled (incomplete: not read)"] else [])
  ++ (if true then ["6000 Other taxes: not modelled (incomplete: registry row: no other notable tax; no provision read)"] else [])


end RsGlobal.Other
