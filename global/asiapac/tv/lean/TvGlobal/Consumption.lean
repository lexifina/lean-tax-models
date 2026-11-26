import TvGlobal.Pit

/-!
# Tuvalu 2025: consumption taxes (P1)

(R3, 2026-11-21): Tuvalu consumption tax (incomplete); Import levies and excise (incomplete). Statutes, what was tried and what would unlock each are in results/taxes/Consumption.json.
-/

namespace TvGlobal.Consumption
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := ["TV P1: consumption taxes not modelled"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.consumption.isEmpty && g.company.sales.isEmpty then [] else ["consumption taxes of Tuvalu not modelled (see results/taxes/Consumption.json)"]

#guard absent.length == 0

end TvGlobal.Consumption
