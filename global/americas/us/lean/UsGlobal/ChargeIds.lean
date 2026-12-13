import TaxKernel.Global.Master
import UsGlobal.UsState

/-!
# UsGlobal.ChargeIds (L057, reviewer D16 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it
(`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which
stays the printed label. Never printed.
-/

namespace UsGlobal.ChargeIds
open TaxKernel.Global

/-- a state's resident income tax charge, by the state (USPS code; codes are distinct): set by the parameter engine
(`StateEngine26`, every state it computes) and by the dedicated makers of the resident charge the state-credit rules read
(VA `StatePitUsb2c`, MD `StatePitUsbA2`, IL `StatePitUsb2`, DE `DelawarePit26` and `States` (2025), IA `IaSurtaxes` and
`States` (2025), MT `States`); nonresident and part-year variants are not tagged (no rule picks them) -/
def statePit (s : UsGlobal.UsState) : ChargeId := ⟨"UsGlobal.statePit." ++ s.code⟩

/-- the California nonresident PIT variants, printed "California personal income tax (nonresident…)" (`States`, two makers);
the resident charge is `statePit .CA` (`CaPit`) -/
def caPitNonresident : ChargeId := ⟨"UsGlobal.caPitNonresident"⟩

end UsGlobal.ChargeIds
