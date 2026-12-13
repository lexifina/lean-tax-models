import TaxKernel.Global.Master

/-!
# AuGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace AuGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Income tax on companies" -/
def IncomeTaxOnCompanies : ChargeId := ⟨"AuGlobal.IncomeTaxOnCompanies"⟩

/-- L057 (reviewer D16 2026-12-12): the CGT event I1 charge on ceasing to be resident, printed "CGT event I1 (ITAA 1997
s. 104-160) (adult N)" with event "departure <date>" (`CxxConcepts.exitCharges`, the one maker; the `Exit` record carries it) -/
def CgtEventI1 : ChargeId := ⟨"AuGlobal.CgtEventI1"⟩

/-- L057 (reviewer D18 2026-12-13): the charges printed as "Capital gains tax (net capital gain in assessable income)" (`Stack.cgt`, read by the `Periods.gains` family selector) -/
def CapitalGainsTax : ChargeId := ⟨"AuGlobal.CapitalGainsTax"⟩

end AuGlobal.ChargeIds
