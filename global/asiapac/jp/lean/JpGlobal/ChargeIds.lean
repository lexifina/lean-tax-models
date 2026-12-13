import TaxKernel.Global.Master

/-!
# JpGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace JpGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "市町村たばこ税" -/
def tax : ChargeId := ⟨"JpGlobal.tax"⟩

/-- the charge printed as "道府県たばこ税" -/
def tax2 : ChargeId := ⟨"JpGlobal.tax2"⟩

/-- L057 (reviewer D16 2026-12-12): the departure (exit) tax charge, printed "国外転出時課税 (所得税法 60条の2) (adult N)" with event
"departure <date>" (`CxxConcepts.exitCharges`, the one maker; the `Exit` record carries the id) -/
def DepartureTax : ChargeId := ⟨"JpGlobal.DepartureTax"⟩

/-- L057 (reviewer D17 2026-12-12): the employer pension charge of `Social.legacyFam0`, printed "厚生年金保険料 (employer, 9.15 %)"
(event "adult N"); `Social.fam0` replaces it by the R7 monthly charges when `R7Social.enabled` -/
def LegacyEmployerPension : ChargeId := ⟨"JpGlobal.LegacyEmployerPension"⟩

/-- L057 (reviewer D17 2026-12-12): the employer health charge of `Social.legacyFam0`, printed "健康保険料 (協会けんぽ Tokyo, employer …)"
(event "adult N"); `Social.fam0` replaces it by the R7 monthly charges when `R7Social.enabled` -/
def LegacyEmployerHealth : ChargeId := ⟨"JpGlobal.LegacyEmployerHealth"⟩

end JpGlobal.ChargeIds
