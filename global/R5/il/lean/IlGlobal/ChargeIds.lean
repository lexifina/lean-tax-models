import TaxKernel.Global.Master

/-!
# IlGlobal.ChargeIds (L057, reviewer D16 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it
(`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which
stays the printed label. Never printed.
-/

namespace IlGlobal.ChargeIds
open TaxKernel.Global

/-- the residential-rent charge on the 10 % track (Ordinance s. 122 (a)), printed "מס על הכנסה מהשכרת דירת מגורים (10 %)"
(`MF`, the cheaper-track rent charge) -/
def RentTenPercentTrack : ChargeId := ⟨"IlGlobal.RentTenPercentTrack"⟩

end IlGlobal.ChargeIds
