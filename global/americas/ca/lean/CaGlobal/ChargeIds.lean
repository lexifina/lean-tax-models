import TaxKernel.Global.Master

/-!
# CaGlobal.ChargeIds (L057, reviewer D13 2026-12-12)

The typed identities of the charges a later rule of the model picks. The rule that makes the charge sets it (`charge … (chargeId := some <constant>)`); the picking rule tests `c.isId <constant>`, never the text of `c.tax`, which stays the printed label. Never printed.
-/

namespace CaGlobal.ChargeIds
open TaxKernel.Global

/-- the charge printed as "Federal corporate income tax" -/
def FederalCorporateIncomeTax : ChargeId := ⟨"CaGlobal.FederalCorporateIncomeTax"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Ontario corporate income tax" (`Corporate.ontario` regime, via K3;
`Y2026.Corporate.ontario26`) -/
def OntarioCorporateIncomeTax : ChargeId := ⟨"CaGlobal.OntarioCorporateIncomeTax"⟩

/-- L057 (reviewer D16 2026-12-12): the charge printed as "Part XIII tax" (every rule of `Corporate.wht`; `Cover.whtCharges`) -/
def PartXiii : ChargeId := ⟨"CaGlobal.PartXiii"⟩

/-- L057 (reviewer D16): a Part XIII charge: one of the ids above, or the kernel's no-rule placeholder (`noWhtRuleId`), which
in this model only `Corporate.wht` (its one `Wht`) makes; the `#guard`s in Main.lean check it on a probe -/
def isPartXiii (ch : Charge) : Bool := ch.isId PartXiii || ch.isId noWhtRuleId

/-- L057 (reviewer D16 2026-12-12): the Ontario Health Premium: the 1.x PIT's surtax line (kernel K10 `legacySurtaxId`, set
by `legacyCharges`) and every adjustment of it the model books under the same name (`HouseholdConcepts` (2), `Cover`,
`Y2026.Req84NsIndexation`, `Y2026.Req03QuebecAbatement`) -/
def ohp : ChargeId := legacySurtaxId "OntarioHealthPremium"

end CaGlobal.ChargeIds
