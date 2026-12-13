import TaxKernel.Global.Master

/-!
# RwGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace RwGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Corporate income tax" -/
def fam1200CorporateIncomeTax : FamilyId := ⟨"RwGlobal.fam1200CorporateIncomeTax"⟩

/-- the family printed as "statutory corrections (household heads)" -/
def statutoryCorrectionsHouseholdHeads : FamilyId := ⟨"RwGlobal.statutoryCorrectionsHouseholdHeads"⟩

/-- the family printed as "5111 Value Added Tax" -/
def fam5111ValueAddedTax : FamilyId := ⟨"RwGlobal.fam5111ValueAddedTax"⟩

end RwGlobal.FamilyIds
