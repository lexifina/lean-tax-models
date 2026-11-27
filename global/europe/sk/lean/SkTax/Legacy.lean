import SkTax.Country
import SkGlobal.Y2026.Pit.Country

/-- Bare household requests retain their actual 2026 tax year.
Zákon580/2004 §38ezk(a), effective2026-01-01 through2027-12-31:
"16 % z vymeriavacieho základu podľa § 13 ods. 7"; reuse the existing dated2026 PIT module
(595/2003 §15) instead of the legacy2025 year clamp. Official copies, versions and hashes:
ownsk/quality-x-1ccd185f.json and ownsk/legacy-2026-tax-provision.json. -/
def legacyCountry : TaxKernel.Country :=
  { SkTax.country with
    compute := fun c => if c.year = 2026 then SkTax26.outWith [] c else SkTax.outWith [] c
    computeWith := fun args c => if c.year = 2026 then SkTax26.outWith args c else SkTax.outWith args c }

def legacyMain (args : List String) : IO UInt32 := TaxKernel.countryMain legacyCountry args
