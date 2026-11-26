import BsGlobal.Pit

/-!
# BS 2025: Property family — no dated statute text reached (incomplete)

* Inheritance, gift and wealth taxes (registry: none levied (not cited from a text)): tried no statute read; would unlock: a text showing the abolition or absence.

**4300 (2026-11-22)**: not levied: Not levied (2026-11-22): the OECD Revenue Statistics detailed table for The Bahamas (DSD_REV_LAC@DF_REVBHS v2.1, sdmx.oecd.org, fetched 2026-11-21, copy): general government heading 4300 (estate, inheritance and gift taxes) = 0.0 in 2021, 2022, 2023 and 2024, no 4310 or 4320 line; Interpretative Guide §52 (4300 = taxes on estates, inheritances and gifts). No estate, inheritance or gift tax is known in the national law. 2025 revenue statistics not yet published.
-/

namespace BsGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon BsGlobal

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .wealth, why := "Not levied (convention R2-P13-CARIB (no tax-legality clause in the constitution: revenue authority's list of the taxes it administers + consolidated index of revenue Acts)): the Department of Inland Revenue (inlandrevenue.finance.gov.bs) list of the taxes it administers, (copy of 2025-02-06), names: Value Added Tax, Business Licence, Real Property Tax, stamp duty (DMTT), Condo-Hotel Tax; consolidated index of revenue Acts not held; none of them is a recurrent tax on net wealth." },
   { oecd := .estate, why := "Not levied (2026-11-22): the OECD Revenue Statistics detailed table for The Bahamas (DSD_REV_LAC@DF_REVBHS v2.1, sdmx.oecd.org, fetched 2026-11-21, copy): general government heading 4300 (estate, inheritance and gift taxes) = 0.0 in 2021, 2022, 2023 and 2024, no 4310 or 4320 line; Interpretative Guide §52 (4300 = taxes on estates, inheritances and gifts). No estate, inheritance or gift tax is known in the national law. 2025 revenue statistics not yet published." }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []


end BsGlobal.Property
