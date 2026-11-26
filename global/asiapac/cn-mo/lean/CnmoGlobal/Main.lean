import CnmoGlobal.Model
import CnmoGlobal.Y2026.Model

/-- No 1.x exe exists for CN-MO: legacy mode runs the global model too (each line read as `ofCanon`). -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain (fun a => TaxKernel.Global.globalRun CnmoGlobal.model ("--global" :: a)) CnmoGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain (fun a => TaxKernel.Global.globalRun CnmoGlobal.model ("--global" :: a)) CnmoGlobal.dated args
