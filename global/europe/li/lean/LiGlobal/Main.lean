import LiGlobal.Model
import LiGlobal.CxxConcepts
import LiGlobal.Y2026.Model
import LiGlobal.Cover
import LiGlobal.CxeConcepts

/-- `liglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain LiGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (LiGlobal.CxeConcepts.wrapD (LiGlobal.CxxConcepts.wrap LiGlobal.Cover.dated)) args
