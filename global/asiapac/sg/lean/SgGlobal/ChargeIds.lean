import TaxKernel.Global.Master

/-!
# SgGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace SgGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Excise duty (automotive diesel)" -/
def ExciseDutyAutomotiveDiesel : ChargeId := ⟨"SgGlobal.ExciseDutyAutomotiveDiesel"⟩

/-- the charge printed as "Excise duty (beedies HS 24022010)" -/
def ExciseDutyBeediesHs24022010 : ChargeId := ⟨"SgGlobal.ExciseDutyBeediesHs24022010"⟩

/-- the charge printed as "Excise duty (beer)" -/
def ExciseDutyBeer : ChargeId := ⟨"SgGlobal.ExciseDutyBeer"⟩

/-- the charge printed as "Excise duty (cigarettes)" -/
def ExciseDutyCigarettes : ChargeId := ⟨"SgGlobal.ExciseDutyCigarettes"⟩

/-- the charge printed as "Excise duty (cigars and tobacco by weight)" -/
def ExciseDutyCigarsAndTobaccoByWeight : ChargeId := ⟨"SgGlobal.ExciseDutyCigarsAndTobaccoByWeight"⟩

/-- the charge printed as "Excise duty (motor spirit RON 90-97)" -/
def ExciseDutyMotorSpiritRon9097 : ChargeId := ⟨"SgGlobal.ExciseDutyMotorSpiritRon9097"⟩

/-- the charge printed as "Excise duty (motor spirit RON 97+)" -/
def ExciseDutyMotorSpiritRon97 : ChargeId := ⟨"SgGlobal.ExciseDutyMotorSpiritRon97"⟩

/-- the charge printed as "Excise duty (natural gas used as motor fuel)" -/
def ExciseDutyNaturalGasUsedAsMotorFuel : ChargeId := ⟨"SgGlobal.ExciseDutyNaturalGasUsedAsMotorFuel"⟩

/-- the charge printed as "Excise duty (spirits)" -/
def ExciseDutySpirits : ChargeId := ⟨"SgGlobal.ExciseDutySpirits"⟩

/-- the charge printed as "Excise duty (tobacco H.S. weight class)" -/
def ExciseDutyTobaccoHSWeightClass : ChargeId := ⟨"SgGlobal.ExciseDutyTobaccoHSWeightClass"⟩

/-- the charge printed as "Excise duty (unmanufactured tobacco HS 24011050)" -/
def ExciseDutyUnmanufacturedTobaccoHs2401105 : ChargeId := ⟨"SgGlobal.ExciseDutyUnmanufacturedTobaccoHs2401105"⟩

/-- the charge printed as "Excise duty (wine)" -/
def ExciseDutyWine : ChargeId := ⟨"SgGlobal.ExciseDutyWine"⟩

end SgGlobal.ChargeIds
