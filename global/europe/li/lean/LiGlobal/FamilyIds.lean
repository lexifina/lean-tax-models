import TaxKernel.Global.Master

/-!
# LiGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace LiGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Ertragssteuer" -/
def fam1200Ertragssteuer : FamilyId := ⟨"LiGlobal.fam1200Ertragssteuer"⟩

/-- the family printed as "1100 Grundstücksgewinnsteuer (reviewer F2)" -/
def fam1100GrundstucksgewinnsteuerAgentF2 : FamilyId := ⟨"LiGlobal.fam1100GrundstucksgewinnsteuerAgentF2"⟩

/-- the family printed as "5121 Verbrauchssteuern (Schweizer Recht, Zollvertrag) (reviewer F2)" -/
def fam5121VerbrauchssteuernSchweizerRechtZo : FamilyId := ⟨"LiGlobal.fam5121VerbrauchssteuernSchweizerRechtZo"⟩

/-- the family printed as "5200 Motorfahrzeugsteuer (reviewer X1)" -/
def fam5200MotorfahrzeugsteuerAgentX1 : FamilyId := ⟨"LiGlobal.fam5200MotorfahrzeugsteuerAgentX1"⟩

end LiGlobal.FamilyIds
