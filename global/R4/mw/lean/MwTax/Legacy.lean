import MwTax.PensionBase

def legacyMain (args : List String) : IO UInt32 := TaxKernel.worldMain MwTax.PensionBase.country args
