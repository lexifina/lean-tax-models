import SdGlobal.Model
import SdGlobal.CxeConcepts
import SdGlobal.HouseholdConcepts
import SdGlobal.Y2026.Model

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain SdGlobal.dated args
