import LyGlobal.Pit

/-- The 1.x entry point uses the same 2025 PIT line as the dated global model. -/
def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain LyGlobal.country25 args
