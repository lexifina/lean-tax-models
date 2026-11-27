import TjGlobal.Model
import TjGlobal.Y2026.Model
import TjGlobal.HouseholdConcepts
import TjGlobal.MF
-- statutory corrections (cover/MF6): TjGlobal.MF.dated wraps TjGlobal.dated; concept layers build on it (MF3 order)

private def householdCountry : TaxKernel.Country :=
  { code := TjTax.country.code, name := TjTax.country.name, currency := TjTax.country.currency,
    year := "2025, 2026", compute := fun canon =>
      if canon.year == 2026 then TjGlobal.Y2026.Budget.out canon -- Budget Law No. 2203, art. 24(1)
      else TjTax.out canon }

def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain (TaxKernel.worldMain householdCountry) (TjGlobal.HouseholdConcepts.dated TjGlobal.MF.dated) args
