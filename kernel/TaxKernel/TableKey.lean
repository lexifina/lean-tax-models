/-! Typed key for a table row that is limited to one declared sub-category or region.
`any` = the row has no limit; `code c` = the row admits only inputs whose declared code is `c`.
A country's declared value "" means `any` (`TableKey.ofDecl`). Unknown codes are reported by the
country's vocabulary (`<Cc>Sub` / `Place` notes into assumedInputs), not here. -/
namespace TaxKernel

inductive TableKey where
  | any
  | code (c : String)
  deriving Repr, BEq, Inhabited

namespace TableKey

def ofDecl (d : String) : TableKey := if d == "" then .any else .code d

def admits : TableKey → String → Bool
  | .any, _ => true
  | .code c, t => c == t

-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
/-- The typed selection equals the former declared-text selection. -/
theorem admits_ofDecl (d t : String) : (ofDecl d).admits t = (d == "" || d == t) := by
  unfold ofDecl
  by_cases h : d = ""
  · subst h; simp [admits]
  · simp [h, admits]

end TableKey
end TaxKernel
