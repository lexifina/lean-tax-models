import TaxCode.Individual.A.Tests
import TaxCode.Individual.B.Axioms
import TaxCode.Individual.C.All
import TaxCode.Individual.D.Axioms
import UsGlobal.FicaProofs
import UsGlobal.StateParamsAnchors
import UsGlobal.KingLevyProof
import UsGlobal.LaTraProof
import Compare.Anchors  -- A7: anchors of Compare.Extra (lib Compare is not a default target)
import TaxCode.Anchors  -- A24: anchors of the 2025 TaxCode (lib TaxCode is not a default target)

/-!
# The US model's tests and proofs, in the default build

Lib `UsProofs` (a default target): the official-figure tests of group A, group B's properties and form checks with
their axiom audit, and the axiom audits of groups C and D, compiled by every clean `lake build`.
-/
