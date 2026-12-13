import TaxKernel.Global.Master

/-!
# IdGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace IdGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "PPh final penjualan saham di bursa (0.1 %)" -/
def PPhFinalPenjualanSahamDiBursa01 : ChargeId := ⟨"IdGlobal.PPhFinalPenjualanSahamDiBursa01"⟩

end IdGlobal.ChargeIds
