import PaGlobal.Pit

/-!
# PA 2025: Property family — no dated statute text reached (incomplete)

* Inheritance, gift and wealth taxes (none read): tried not read; would unlock: the act's 2025 text.

**4300 (2026-11-22)**: not levied: Not levied (2026-11-22): the OECD Revenue Statistics detailed table for Panama (DSD_REV_LAC@DF_REVPAN v2.1, sdmx.oecd.org, fetched 2026-11-21, copy): general government heading 4300 (estate, inheritance and gift taxes) = 0.0 in 2021, 2022, 2023 and 2024, no 4310 or 4320 line; Interpretative Guide §52 (4300 = taxes on estates, inheritances and gifts). No estate, inheritance or gift tax is known in the national law. 2025 revenue statistics not yet published.
-/

namespace PaGlobal.Property
open TaxKernel TaxKernel.Global AmerCommon PaGlobal

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .estate, why := "Not levied (2026-11-22): the OECD Revenue Statistics detailed table for Panama (DSD_REV_LAC@DF_REVPAN v2.1, sdmx.oecd.org, fetched 2026-11-21, copy): general government heading 4300 (estate, inheritance and gift taxes) = 0.0 in 2021, 2022, 2023 and 2024, no 4310 or 4320 line; Interpretative Guide §52 (4300 = taxes on estates, inheritances and gifts). No estate, inheritance or gift tax is known in the national law. 2025 revenue statistics not yet published." }]

def notes : List String := []

def unsupported (_ : List String) (_ : CanonGlobal) : List String := []


end PaGlobal.Property
