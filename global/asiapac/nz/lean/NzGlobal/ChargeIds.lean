import TaxKernel.Global.Master

/-!
# NzGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace NzGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Excise duty (alcohol)" -/
def ExciseDutyAlcohol : ChargeId := ⟨"NzGlobal.ExciseDutyAlcohol"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Excise duty (cigarettes)" (the `nzOther` record and `ExciseConcepts.tobaccoRule`) -/
def ExciseDutyCigarettes : ChargeId := ⟨"NzGlobal.ExciseDutyCigarettes"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Excise duty (smoking tobacco)" (the `nzOther` record and `ExciseConcepts.tobaccoRule`) -/
def ExciseDutySmokingTobacco : ChargeId := ⟨"NzGlobal.ExciseDutySmokingTobacco"⟩

/-- L057 (reviewer D18 2026-12-13): the charges printed as "Bright-line test: ..." (`Stack.brightLine`, read by the `Periods.gains` family selector) -/
def BrightLine : ChargeId := ⟨"NzGlobal.BrightLine"⟩

end NzGlobal.ChargeIds
