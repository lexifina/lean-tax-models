import TaxKernel.Global.Master

/-!
# LkGlobal.ChargeIds (L057, reviewer D18 2026-12-13)

The typed identities of the charges a later rule of the model picks (`Periods.headings` family selector). The rule
that makes the charge sets it (`charge … (chargeId := some <constant>)`); the selector tests `c.isId`, never the text of
`c.tax`, which stays the printed label. Never printed.
-/

namespace LkGlobal.ChargeIds
open TaxKernel.Global

/-- the charges printed as "Capital gains tax ..." (Capital.fam1, Y2026 Pit, TrustGains, Req53TrustCgt) -/
def CapitalGainsTax : ChargeId := ⟨"LkGlobal.CapitalGainsTax"⟩

end LkGlobal.ChargeIds
