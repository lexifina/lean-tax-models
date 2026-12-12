import MkGlobal.Pit
import TaxKernel.Global2

/-!
# MK 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes
-/

namespace MkGlobal.Other
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def vehicleNotes (g : CanonGlobal) : List String :=
  if g.vehicles.isEmpty then [] else
    ["5200 national motor vehicle tax (чл. 6–11): no calculation for reported vehicles; the first taxable event in North Macedonia, prior payment and applicable vehicle evidence are not modelled"]

def withVehicleNotes (model : DatedModel) : DatedModel :=
  { model with years := model.years.map fun yearModel =>
    { yearModel with unsupported := fun args g => yearModel.unsupported args g ++ vehicleNotes g } }

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (match vehicleNotes g with
   | [] => ["5200 Taxes on use of goods (motor vehicle taxes): not modelled (grade C: not read in the P7 pass)"]
   | notices => notices)
  ++ (if true then ["6000 Other taxes: not modelled (grade C: registry row: no other notable tax; no provision read)"] else [])


end MkGlobal.Other
