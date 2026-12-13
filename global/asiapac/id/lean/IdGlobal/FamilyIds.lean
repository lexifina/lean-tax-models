import TaxKernel.Global.Master

/-!
# IdGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace IdGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1100 PPh final penjualan saham di bursa (0.1 %)" -/
def fam1100PphFinalPenjualanSahamDiBursa01 : FamilyId := ⟨"IdGlobal.fam1100PphFinalPenjualanSahamDiBursa01"⟩

/-- the family printed as "4100 PBB-P2 (Jakarta) (reviewer Y3)" -/
def fam4100PbbP2JakartaAgentY3 : FamilyId := ⟨"IdGlobal.fam4100PbbP2JakartaAgentY3"⟩

/-- the family printed as "5111 PPN; 5121 cukai MMEA and tobacco" -/
def fam5111Ppn5121CukaiMmeaAndTobacco : FamilyId := ⟨"IdGlobal.fam5111Ppn5121CukaiMmeaAndTobacco"⟩

end IdGlobal.FamilyIds
