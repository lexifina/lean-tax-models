import IeTax.Household
import IeGlobal.Y2026.Pit.Household

/-- Explicit rule-year selection for the household interface. FA2025 s.2
and Act19/2025 s.9 govern2026; other years retain their original dispatch. -/
def householdCountry : TaxKernel.Country :=
  { IeTax.country with
    year := "2022-2026"
    compute := fun c => if c.year == 2026 then IeTax26.country.compute c else IeTax.country.compute c
    computeWith := fun args c =>
      if c.year == 2026 then IeTax26.country.computeWith args c else IeTax.country.computeWith args c }

def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain householdCountry args
