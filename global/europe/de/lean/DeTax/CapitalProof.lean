import Lean

namespace GermanCapitalProof

def amount (person : Lean.Json) : Option Int :=
  match person.getObjVal? "voluntaryGkvVerifiedCapitalNet" with
  | .ok value => some (value.getInt?.toOption.getD (-1))
  | .error _ => none

/-- Selbstzahler §5(2) S.4, §6(5): last verified annual net amount, effective throughout the assessment. -/
def assessed (currentNet : Int) (hasCurrent equal fullYear : Bool) (verified : Option Int) : Option Int :=
  match verified with
  | some net => if fullYear && net ≥ 0 && (!equal || net == currentNet) then some net else none
  | none => if !fullYear && (equal || !hasCurrent) then some currentNet else none

end GermanCapitalProof
