import BoGlobal.Model
import BoGlobal.Y2026.Model

/- Household contract entry point: use the same tax-year computation as global mode.
   The 2025 computation includes D.S. 5383's May credit change; 2026 has its own module.
   Source evidence and scope: owners/BO/FIXES.md. Generated from owners/BO/MAIN_INPUT.lean. -/
def boHouseholdMain (args : List String) : IO UInt32 :=
  let compute : TaxKernel.HouseholdLine → TaxKernel.Out := fun c =>
    if c.year == 2026 then BoTax26.out c else BoGlobal.out25 c
  let country : TaxKernel.Country :=
    { BoGlobal.country25 with compute := compute, computeWith := fun _ c => compute c }
  TaxKernel.worldMain country args

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain boHouseholdMain BoGlobal.dated args
