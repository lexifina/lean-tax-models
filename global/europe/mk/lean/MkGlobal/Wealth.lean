import MkGlobal.Pit

/-!
# MK 2025 and 2026: unpriced inheritance and gift tax

Property Taxes Act arts. 10–18 and City of Skopje Act art. 29. Constitutional Court U.75/2022
(Gazette 226/2024) repealed art. 16(1), not the rate ranges in art. 16(2) or the exemptions in art. 17.
-/

namespace MkGlobal.Wealth
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_args : List String) (g : CanonGlobal) : List String :=
  if !g.transfers.isEmpty then
    ["4300 Inheritance and gift tax: not computed (Property Taxes Act arts. 10–18; legal relationship, residence, taxable basis and applicable local rate not established)"] else []


end MkGlobal.Wealth
