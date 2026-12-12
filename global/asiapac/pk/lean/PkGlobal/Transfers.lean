import PkGlobal.Pit
import TaxKernel.Keys

/-!
# Pakistan: no estate, gift or net wealth tax (4300, 4200)

Wealth tax abolished 2001 (Finance Act 2001); no estate duty since 1979. ITO s. 7E (deemed income on immovable property) is an income tax (1100). Grade B.

2025 fix (builder B15, 2026-11-23, FINDINGS PK 2025-FIX-B15; errata reviewer R18 pk 14): s. 7E (tax year 2026 = key 2025) is
listed as not modelled for lines with immovable property (assets of kind home, real estate or land, or the kernel-2.15
`property` input): the research gives the rate (20 % of 5 % of the fair market value) but not the thresholds and exclusions.
-/

namespace PkGlobal.Transfers
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  [{ oecd := .estate, why := "No estate or gift tax in Pakistan (estate duty abolished 1979); grade B" },
   { oecd := .wealth, why := "Wealth Tax Act 1963 abolished 2001; ITO s. 7E deemed income is classed 1100; grade B" }]

def notes : List String := []

/-- Immovable property on the line: assets of kind home, real estate or land, or the `property` input. -/
def holdsProperty (g : CanonGlobal) : Bool :=
  g.assets.any (fun a => a.kind == .home || a.kind == .realEstate || a.kind == .land) || (g.raw.getObjVal? TaxKernel.K.«property».name).toOption.isSome

def s7eNote : String :=
  "1100 ITO s. 7E: tax on deemed income from immovable property (20 % of a deemed income of 5 % of the fair market value, about 1 % a year, on resident owners; thresholds and exclusions not read): not modelled (grade C); omitted by the Finance Act 2026 from tax year 2027 after the Federal Constitutional Court held it ultra vires (refunds for earlier years not read)"

def unsupported (_ : List String) (g : CanonGlobal) : List String := if holdsProperty g then [s7eNote] else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 2
#guard unsupported [] { id := "t", household := { id := "t" } } == []
#guard unsupported [] { id := "t", household := { id := "t" }, assets := [{ kind := .home, value := 30000000 }] } == [s7eNote]

end PkGlobal.Transfers
