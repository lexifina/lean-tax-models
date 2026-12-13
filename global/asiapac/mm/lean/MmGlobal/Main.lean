import MmGlobal.Model
import MmGlobal.Y2026.Model
import MmGlobal.Qualified2026
import MmGlobal.CxeConcepts
import MmGlobal.FamilyIds

namespace MmGlobal
open TaxKernel TaxKernel.Global

/-- Surface the 1.x interest limitation on the global entity output as well. -/
def withInterestNotes (m : GlobalModel) : GlobalModel :=
  let unpriced := { m with families := m.families.filter (fun f => f.id != some MmGlobal.FamilyIds.fam2200EmployerSocialContributions) }
  { unpriced with unsupported := fun args g =>
    (m.unsupported args g).filter (fun s => !s.startsWith "2200 Myanmar social security:") ++
    (if (g.entity == .household && g.household.adults.any (fun a => a.wages > 0)) ||
        (g.entity == .company && (companyEmployer g).payroll > 0) then
      ["employer social security not computed: workplace and worker coverage, monthly wages, initial registration age, injury rate and the applicable annual law require assessment"] else []) ++
    (if g.entity == .household && !MmTax.nonresidentUncomputed g.household && (MmTax.mixedBusinessScope g.household || (MmTax.ordinaryBusinessScope g.household && g.household.adults.length > 1)) then
      ["business income: special regimes and further income relief not modelled; ordinary treatment assumed"] else []) ++
    (if g.entity == .household && MmTax.nonresidentUncomputed g.household then
      ["household income tax not computed: non-resident source, nationality, relief and treaty treatment require assessment"] else []) ++
    (if g.entity == .household && MmTax.twoAdultNonresidentSalary g.household then
      ["partial household income tax: non-resident salary not computed; other adults assumed resident unless stated"] else []) ++
    (if g.entity == .household && g.household.interest != 0 then
      [if MmTax.ordinaryBusinessScope g.household && !MmTax.nonresidentUncomputed g.household then
        "interest: special treatment, income expenses and foreign credits not modelled; ordinary treatment assumed"
       else "interest income not modelled for these facts"] else []) }

def withInterestNotes26 (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
    let hasCoveredHouseholdWage :=
      g.entity == .household && !MmTax.nonresidentUncomputed g.household &&
      (g.household.adults.zipIdx.any fun (a, i) => a.wages > 0 && !MmTax.adultNonresident g.household i)
    let hasUncoveredEmployerSsb :=
      (g.entity == .company && (companyEmployer g).payroll > 0) ||
      (g.entity == .household && g.household.adults.any (fun a => a.wages > 0) && !hasCoveredHouseholdWage)
    (m.unsupported args g).filter (fun s => !s.startsWith "2200 Myanmar social security:") ++
    (if hasUncoveredEmployerSsb then
      ["employer social security not computed: workplace and worker coverage, monthly wages, initial registration age, injury rate and the applicable annual law require assessment"] else []) ++
    (if hasCoveredHouseholdWage then
      ["2200 Myanmar social security: standard 3 % employer contribution (max MMK 9,000/month) modelled for establishments with >= 5 workers in covered townships, initial registration age <= 60, and standard 1 % employment injury rate"] else []) ++
    (if g.entity == .household && !MmTax.nonresidentUncomputed g.household && (MmTax.mixedBusinessScope g.household || (MmTax.ordinaryBusinessScope g.household && g.household.adults.length > 1)) then
      ["business income: special regimes and further income relief not modelled; ordinary treatment assumed"] else []) ++
    (if g.entity == .household && MmTax.nonresidentUncomputed g.household then
      ["household income tax not computed: non-resident source, nationality, relief and treaty treatment require assessment"] else []) ++
    (if g.entity == .household && MmTax.twoAdultNonresidentSalary g.household then
      ["partial household income tax: non-resident salary not computed; other adults assumed resident unless stated"] else []) ++
    (if g.entity == .household && g.household.interest != 0 then
      [if MmTax.ordinaryBusinessScope g.household && !MmTax.nonresidentUncomputed g.household then
        "interest: special treatment, income expenses and foreign credits not modelled; ordinary treatment assumed"
       else "interest income not modelled for these facts"] else []) }

def withInterestNotesD (d : DatedModel) : DatedModel :=
  { base := withInterestNotes d.base, years := d.years.map withInterestNotes26 }
end MmGlobal

-- Qualified commercial-tax handling uses the dated model.
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain MmGlobal.model args
def main (args : List String) : IO UInt32 :=
  TaxKernel.Global.datedMain legacyMain (MmGlobal.CxeConcepts.wrapD (MmGlobal.withInterestNotesD MmGlobal.Qualified2026.dated)) args
