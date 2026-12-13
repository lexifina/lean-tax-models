import VcGlobal.Pit

/-!
# VC household capital income

The legacy PIT is a zero stub. The stacking family routes additional records to that stub; it does not assess interest. The separate personal income tax family computes earned income without interest. The coverage warning applies to positive household interest, whether aggregate or on an income record, not to companies. It does not determine liability or an exemption. See Income Tax Act Cap. 435 ss. 9, 25, 33, 47 and 75.
-/

namespace VcGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon VcGlobal

def capF : Family := stackFamily pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)"

def interestAssessmentNotes (entity : CanonGlobal) : List String :=
  when (entity.entity == .household && (entity.household.interest > 0 ||
    entity.incomes.any fun item => item.kind == .interest && item.amount > 0))
    "1100 Personal income tax on household interest: no individual assessment computed for this interest. A zero capital line does not establish an exemption. Income Tax Act Cap. 435 ss. 9, 25, 33, 47 and 75."

def families : List Family := [capF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := stackUnsupported g ++ interestAssessmentNotes g
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

example (args : List String) (c : HouseholdLine) : capF.run args (CanonGlobal.ofCanon c) [] = [] := stackFamily_legacy _ _ args c []
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0

end VcGlobal.Capital
