import QaGlobal.ShareLossCarry
import QaGlobal.ForeignShareIncome
import QaGlobal.Model
import QaGlobal.Y2026.Model
import QaGlobal.CxeConcepts
import QaGlobal.Residence
import TaxKernel.Keys

open TaxKernel TaxKernel.Global

/-- Preserve the existing global profile location when routing a nested household
into PIT. An explicit global profile takes precedence over a household profile. -/
def QaGlobal.employeeProfileRoute (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let profile := (g.str? "qaSocialProfile").getD ""
  if g.entity != .household || profile == "" then c else
  let raw := c.raw.setObjVal! TaxKernel.K.«qaSocialProfile».name (.str profile)
  let raw := if profile == "protectedSalary" then
    raw.setObjVal! TaxKernel.K.«qaSocialProtectedMonthlySalary».name (g.raw.getObjValD TaxKernel.K.«qaSocialProtectedMonthlySalary».name)
    else raw
  { c with raw := raw }

def QaGlobal.withEmployeeProfileRoute (m : GlobalModel) : GlobalModel :=
  { m with route := fun g => QaGlobal.employeeProfileRoute g (m.route g) }

def QaGlobal.employeeProfileDated (d : DatedModel) : DatedModel :=
  { base := QaGlobal.withEmployeeProfileRoute d.base,
    years := d.years.map QaGlobal.withEmployeeProfileRoute }

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain QaGlobal.model args
-- residence (G-gfr2c-QA, 2026-11-30): QaGlobal.Residence.dated is the outermost layer (non-resident natural person: rent from property in Qatar, Income Tax Law 24/2018 arts. 2, 4 (12), 9)
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (QaGlobal.Residence.dated (QaGlobal.ShareLossCarry.dated (QaGlobal.ForeignShareIncome.dated (QaGlobal.employeeProfileDated (QaGlobal.CxeConcepts.wrapD QaGlobal.dated))))) args
