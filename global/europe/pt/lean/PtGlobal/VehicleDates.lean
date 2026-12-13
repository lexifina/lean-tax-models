import PtGlobal.Y2026.Model
import TaxKernel.Global2.MultiYear
import PtGlobal.FamilyIds

/-!
# Portugal: category A/B first-registration boundary, 2025 and 2026

CIUC art. 2(1)(a),(b), wording Lei 119/2019 (effects 1 January 2020),
and Lei 22-A/2007 art. 14(2)(a): "A partir de 1 de Julho de 2007 ...
veículos da categoria B matriculados a partir dessa mesma data".
The relevant registration is in Portugal or an EU/EEA state. Existing registration
inputs represent that date; third-country registration chronology is not modelled.
Sources, versions and hashes: owners/PT/VEHICLE_DATE_REVIEW.md and
owners/PT/IUC_ADDITIONAL_DATE_REVIEW.md. CIUC art. 10(2), Lei 119/2019:
"posterior a 1 de janeiro de 2017". No additional component on that exact day.

Reuse the original rate tables. An undecided 2007 registration month does not
select a priced category. The existing electric exemption is date-independent
within its original year scope and is preserved.
-/
namespace PtGlobal.VehicleDates
open TaxKernel TaxKernel.Global

def categoryA : List VehicleTax := Other.catA25.map fun t =>
  if t.regTo == 2006 then { t with regTo := 2007, regToDate := some (TaxKernel.Global.CalDay.ymd 2007 6 30) } else t

/-- CIUC art. 10(2): "posterior a 1 de janeiro de 2017". The additional
component is zero through NEDC 180, so those cars need no registration day. -/
def categoryB : List VehicleTax := Other.p11ptVeh.flatMap fun t =>
  if t.regFrom == 2007 && !t.fuels.contains .electric then
    [{ t with regFromDate := some (TaxKernel.Global.CalDay.ymd 2007 7 1) }]
  else if t.regFrom == 2017 then
    let ordinary := { t with parts := t.parts.take 2 }
    [{ ordinary with regTo := 2017, «when» := t.when ++ [(.co2GKm, -1, 180)] },
     { ordinary with regTo := 2017, regFromDate := some (TaxKernel.Global.CalDay.ymd 2017 1 1), regToDate := some (TaxKernel.Global.CalDay.ymd 2017 1 1), «when» := t.when ++ [(.co2GKm, 180, VehicleTax.noBound)] },
     { t with regTo := 2017, regFromDate := some (TaxKernel.Global.CalDay.ymd 2017 1 2), «when» := t.when ++ [(.co2GKm, 180, VehicleTax.noBound)] },
     { t with regFrom := 2018 }]
  else [t]

/-- Preserve the existing dated family's evidence when changing date selection. -/
def citeYear (year : String) (name : String) (cs : List Charge) : List Charge :=
  if year == "2026" then
    match PtGlobal.Y2026.familyYear name with
    | .same evidence => cs.map (·.citeYear 2026 evidence)
    | _ => cs
  else cs

def wrapFamily (year : String) (f : Family) : Family :=
  if f.id == some PtGlobal.FamilyIds.fam5200ImpostoUnicoDeCirculacaoCategoria then
    { f with run := fun _ g _ => citeYear year f.name (vehicleTaxCharges categoryA g (firstOnly := true)) }
  else if f.id == some PtGlobal.FamilyIds.fam5200ImpostoUnicoDeCirculacaoCategoria2 then
    { f with run := fun _ g _ => citeYear year f.name (vehicleTaxCharges categoryB g (firstOnly := true)) }
  else f

def oldVehicleScope (s : String) : Bool :=
  s.startsWith "5200 Imposto único de circulação (categoria B): a vehicle lacks" ||
  s.startsWith "5200 Imposto único de circulação: a vehicle no rule reaches"

def notes (g : CanonGlobal) : List String :=
  vehicleTaxUnknown "Imposto único de circulação (categorias A/B)" (categoryA ++ categoryB) g ++
  vehicleTaxUnmatched "Imposto único de circulação (categorias A/B)" (categoryA ++ categoryB) g

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map (wrapFamily (toString m.year))
    unsupported := fun args g =>
      ((m.unsupported args g).filter fun s => !oldVehicleScope s).map
        (fun s => s.replace "a car of 2007 is taken as registered after 1 July 2007; "
          "the supplied Portugal/EU/EEA registration month decides the 1 July 2007 category boundary; ") ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end PtGlobal.VehicleDates
