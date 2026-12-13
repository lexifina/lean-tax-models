import TtGlobal.Pit

namespace TtGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon

def capF : Family :=
  { name := "1100 capital income and gains stacked on the 1.x model", covers := [], run := fun _ _ _ => [] }

def families : List Family := [capF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  let hasIncome (kind : IncomeKind) := g.incomes.any fun item => item.kind == kind && item.amount != 0
  AmerCommon.when (hasIncome .interest) "Additional household interest not computed: recipient residence and instrument classification required"
  ++ AmerCommon.when (hasIncome .dividend) "Additional household dividends not computed by the capital income family"
  ++ AmerCommon.when (hasIncome .rent) "Additional household rental income not computed by the capital income family"
  ++ AmerCommon.when (!g.disposals.isEmpty) "Household income tax on disposal gains not computed"
  ++ AmerCommon.when (g.incomes.any fun item => item.kind != .interest && item.kind != .dividend && item.kind != .rent)
    "additional income items other than interest, dividends and rent: not taxed by this family"
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

example (args : List String) (c : HouseholdLine) : capF.run args (CanonGlobal.ofCanon c) [] = [] := rfl
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0

end TtGlobal.Capital
