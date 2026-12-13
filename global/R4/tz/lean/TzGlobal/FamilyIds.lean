import TaxKernel.Global.Master

/-!
# TzGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace TzGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "statutory corrections (household heads)" -/
def statutoryCorrectionsHouseholdHeads : FamilyId := ⟨"TzGlobal.statutoryCorrectionsHouseholdHeads"⟩

/-- the family printed as "3000 Skills and Development Levy (3,5 % of gross monthly emoluments)" -/
def fam3000SkillsAndDevelopmentLevy35OfGross : FamilyId := ⟨"TzGlobal.fam3000SkillsAndDevelopmentLevy35OfGross"⟩

/-- the family printed as "4400 Stamp duty on conveyances on sale (immovable property)" -/
def fam4400StampDutyOnConveyancesOnSaleImmov : FamilyId := ⟨"TzGlobal.fam4400StampDutyOnConveyancesOnSaleImmov"⟩

/-- the family printed as "4400 Stamp duty on transfers of shares (unlisted)" -/
def fam4400StampDutyOnTransfersOfSharesUnlis : FamilyId := ⟨"TzGlobal.fam4400StampDutyOnTransfersOfSharesUnlis"⟩

/-- the family printed as "5111 Value Added Tax" -/
def fam5111ValueAddedTax : FamilyId := ⟨"TzGlobal.fam5111ValueAddedTax"⟩

/-- L057 (reviewer D16 2026-12-12): the 5121 excise family (2025 `Consumption.excise`, 2026 `Y2026.exciseFamilies26`) -/
def fam5121ExciseDuty : FamilyId := ⟨"TzGlobal.fam5121ExciseDuty"⟩

/-- L057 (reviewer D16 2026-12-12): the 1100 final withholding on residents' interest (`Capital.intWht`) -/
def fam1100FinalWhtInterestResidents : FamilyId := ⟨"TzGlobal.fam1100FinalWhtInterestResidents"⟩

end TzGlobal.FamilyIds
