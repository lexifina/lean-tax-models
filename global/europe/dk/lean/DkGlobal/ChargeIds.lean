import TaxKernel.Global.Master

/-!
# DkGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace DkGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Energiafgift og CO2-afgift (blyfri benzin, 9,8 pct. bio)" -/
def EnergiafgiftOgCo2AfgiftBlyfriBenzin98Pct : ChargeId := ⟨"DkGlobal.EnergiafgiftOgCo2AfgiftBlyfriBenzin98Pct"⟩

/-- the charge printed as "Energiafgift og CO2-afgift (fyringsgasolie)" -/
def EnergiafgiftOgCo2AfgiftFyringsgasolie : ChargeId := ⟨"DkGlobal.EnergiafgiftOgCo2AfgiftFyringsgasolie"⟩

/-- the charge printed as "Energiafgift og CO2-afgift (svovlfri diesel, 6,8 pct. bio)" -/
def EnergiafgiftOgCo2AfgiftSvovlfriDiesel68P : ChargeId := ⟨"DkGlobal.EnergiafgiftOgCo2AfgiftSvovlfriDiesel68P"⟩

/-- the charge printed as "Excise duty on beer" -/
def ExciseDutyOnBeer : ChargeId := ⟨"DkGlobal.ExciseDutyOnBeer"⟩

/-- the charge printed as "Excise duty on cigarettes" -/
def ExciseDutyOnCigarettes : ChargeId := ⟨"DkGlobal.ExciseDutyOnCigarettes"⟩

/-- the charge printed as "Excise duty on ethyl alcohol" -/
def ExciseDutyOnEthylAlcohol : ChargeId := ⟨"DkGlobal.ExciseDutyOnEthylAlcohol"⟩

/-- the charge printed as "Excise duty on still wine" -/
def ExciseDutyOnStillWine : ChargeId := ⟨"DkGlobal.ExciseDutyOnStillWine"⟩

/-- the charge printed as "ATP-bidrag (arbejdsgiverandel)" (ATP-loven § 15, stk. 6) -/
def AtpBidragArbejdsgiverandel : ChargeId := ⟨"DkGlobal.AtpBidragArbejdsgiverandel"⟩

end DkGlobal.ChargeIds
