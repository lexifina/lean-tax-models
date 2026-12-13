import TaxKernel.Global.Master

/-!
# NaGlobal.FamilyIds (L057, reviewer D13 2026-12-12)

The typed identities of the families a later rule of the model picks (a patch wrapper: "rewrite this family"). Each family's struct literal sets `id := some <constant>`; the rule tests `f.id == some <constant>`, never the text of `f.name`, which stays the printed label. Never printed.
-/

namespace NaGlobal.FamilyIds
open TaxKernel.Global

/-- the family printed as "1200 Normal tax on companies" -/
def fam1200NormalTaxOnCompanies : FamilyId := ⟨"NaGlobal.fam1200NormalTaxOnCompanies"⟩

/-- the family printed as "2200 Maternity Leave, Sick Leave and Death Benefit Fund, employer contribution (0,9 % up to N$11 000 a month)" -/
def fam2200MaternityLeaveSickLeaveAndDeathBe : FamilyId := ⟨"NaGlobal.fam2200MaternityLeaveSickLeaveAndDeathBe"⟩

/-- the family printed as "3000 VET levy (employer of household wages)" -/
def fam3000VetLevyEmployerOfHouseholdWages : FamilyId := ⟨"NaGlobal.fam3000VetLevyEmployerOfHouseholdWages"⟩

/-- the family printed as "3000 Vocational Education and Training levy (1 % of the annual payroll of employers with a payroll of N$1 000 000 or more)" -/
def fam3000VocationalEducationAndTrainingLev : FamilyId := ⟨"NaGlobal.fam3000VocationalEducationAndTrainingLev"⟩

/-- the family printed as "4400 Stamp duty on transfer deeds of immovable property purchased by natural persons (N$10 per N$1 000 above N$600 000)" -/
def fam4400StampDutyOnTransferDeedsOfImmovab : FamilyId := ⟨"NaGlobal.fam4400StampDutyOnTransferDeedsOfImmovab"⟩

/-- the family printed as "4400 Stamp duty on transfer deeds of immovable property purchased by persons other than natural persons (N$12 per N$1 000)" -/
def fam4400StampDutyOnTransferDeedsOfImmovab2 : FamilyId := ⟨"NaGlobal.fam4400StampDutyOnTransferDeedsOfImmovab2"⟩

/-- the family printed as "4400 Transfer duty on acquisitions by natural persons (marginal bands, nil to N$600 000)" -/
def fam4400TransferDutyOnAcquisitionsByNatur : FamilyId := ⟨"NaGlobal.fam4400TransferDutyOnAcquisitionsByNatur"⟩

/-- the family printed as "4400 Transfer duty on acquisitions by persons other than natural persons (12 %)" -/
def fam4400TransferDutyOnAcquisitionsByPerso : FamilyId := ⟨"NaGlobal.fam4400TransferDutyOnAcquisitionsByPerso"⟩

/-- the family printed as "5111 Value-Added Tax" -/
def fam5111ValueAddedTax : FamilyId := ⟨"NaGlobal.fam5111ValueAddedTax"⟩

/-- the family printed as "5121 Excise duties (SACU common excise tariff, Schedule 1 Part 2)" -/
def fam5121ExciseDutiesSacuCommonExciseTarif : FamilyId := ⟨"NaGlobal.fam5121ExciseDutiesSacuCommonExciseTarif"⟩

/-- L057 (reviewer D16 2026-12-12): "5200 annual motor vehicle licence fees" (`Vehicle25.family`; 2026: `Y2026.famA`, `famB` and
their dated family) -/
def fam5200VehicleLicenceFees : FamilyId := ⟨"NaGlobal.fam5200VehicleLicenceFees"⟩

end NaGlobal.FamilyIds
