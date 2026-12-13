import TaxKernel.Global.Master

/-!
# RuGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace RuGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "2200 Страховые взносы (единый тариф)" -/
def fam2200 : FamilyId := ⟨"RuGlobal.fam2200"⟩

/-- the family printed as "5111 Налог на добавленную стоимость" -/
def fam5111 : FamilyId := ⟨"RuGlobal.fam5111"⟩

/-- the family printed as "5200 Транспортный налог (Москва)" -/
def fam5200 : FamilyId := ⟨"RuGlobal.fam5200"⟩

/-- the family printed as "1100 НДФЛ на доходы от продажи имущества и ценных бумаг (reviewer G3)" -/
def fam1100AgentG3 : FamilyId := ⟨"RuGlobal.fam1100AgentG3"⟩

/-- the family printed as "4400 Государственная пошлина за регистрацию перехода права собственности (reviewer F2)" -/
def fam4400AgentF2 : FamilyId := ⟨"RuGlobal.fam4400AgentF2"⟩

end RuGlobal.FamilyIds
