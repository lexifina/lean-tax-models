import TaxKernel.Global.Master

/-!
# BhGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace BhGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "5111 ضريبة القيمة المضافة, 5121 الضريبة الانتقائية" -/
def fam51115121 : FamilyId := ⟨"BhGlobal.fam51115121"⟩

end BhGlobal.FamilyIds
