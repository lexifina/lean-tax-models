import FmGlobal.Pit

/-!
# Micronesia: unresolved capital-income classification, 2025 and 2026
54 F.S.M.C. 112(1),(5), replaced by PL21-250 effective 1 January 2021, defines business and includes
"all receipts, actual or accrued by reason of the capital of the business engaged in, including interest,
rentals, royalties" in gross revenue. Section 141 taxes business gross revenues. Generic investment and
disposal fields do not establish business character or the specific exclusions in section 112(5).
The former general absence claim is withdrawn; this family still computes no monetary charge.
Official enacted source, version, SHA256 and conditions: owners/FM/NOTICES_REVIEW.md.
Country generator input: asiapac/tools/specs/FM_capital.py.
Standard household interest, dividends, rentalIncome and capitalGains also trigger the global warning. The legacy PIT warning and all monetary outputs are unchanged. Both-year contract: owners/FM/CAPITAL_SCOPE_REVIEW.md.
-/

namespace FmGlobal.Capital
open TaxKernel TaxKernel.Global

def families : List Family := []

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.entity != .company && (g.household.interest ≠ 0 || g.household.dividends ≠ 0 || g.household.rentalIncome ≠ 0 || g.household.capitalGains ≠ 0 || g.incomes.any (fun i => [.interest, .dividend, .rent, .royalty].contains i.kind && i.amount ≠ 0) || g.disposals.any (fun d => d.proceeds ≠ 0 || d.gain ≠ 0)) then ["capital income and disposals: business classification and relevant receipt exclusions under 54 F.S.M.C. 112(1),(5) (PL21-250) are unresolved; no tax is computed from these fields, and no general exemption is established; state taxes not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.isEmpty

end FmGlobal.Capital
