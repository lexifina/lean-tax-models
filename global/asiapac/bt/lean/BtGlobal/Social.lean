import BtGlobal.Pit

/-!
# Bhutan 2025/2026: employer pension/provident contribution scope (2200)

MoF notification 19 July 2023, Schedule I clause 103(1): "contribution from the
Government shall be 15% of the basic pay"; clause 103(2): "contribution from the
public servants shall be 11% of the basic pay". Clause 105 maintains the scheme
"at the existing level until revised and notified by the Government".
These are public-service provisions, not a universal employer rate on total wages.
2025/2026 contribution rates remain unread for the unspecified scheme and salary
base. No rate is inferred or carried forward. Official source and conditions:
owners/BT/EMPLOYER_CONTRIBUTION_SCOPE.md. PDF SHA256:
e611625666b1b65441c7d3a578d233a64d401897fa33025db993ebb52aa54c58
https://mof.gov.bt/wp-content/uploads/2023/07/Pay-Structure-Reform-Pay-Revision-Notification-July-2023.pdf
-/

namespace BtGlobal.Social
open TaxKernel TaxKernel.Global

/-- Uncomputed family: no charge and no computed-coverage claim. -/
def fam0 : Family :=
  { name := "2200 employer social contributions", covers := [], run := fun _ _ _ => [] }

def families : List Family := [fam0]

def absent : List Absent := []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
    (g.household.adults.zipIdx.filter fun (a, _) => a.wages > 0).map fun (_, k) =>
      s!"adult {k + 1}: employer pension/provident contributions: not computed; scheme membership, contribution salary base and the dated contribution rules are not represented. The omitted employer component is not a finding of exemption (MoF pay notification 19 July 2023, clauses 103 and 105)"

end BtGlobal.Social
