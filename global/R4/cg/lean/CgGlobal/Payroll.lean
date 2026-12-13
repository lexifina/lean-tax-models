import CgGlobal.Y2026.Model
import TaxKernel.Global2

/-!
Republic of the Congo, national TUS, 2025 and 2026.
LFR2021 point24 Article6: "7,5% du salaire brut"; "2,5% ... sociétés pétrolières".
LF2022 point9 Article8: "Le reste sans changement"; LF2023–2026 amendments
retain Article6 and change proceeds; LF2024 Articles4/5 set scope/exemptions.
TUS Article3: gross salary including remuneration and benefits in kind.
Source URLs, versions, hashes and conditions: owners/CG/TUS_SOURCES.json,
TUS_READING.md. Ordinary rate has no payroll ceiling.
Exception classes below state legal employer facts, not a general confirmation.
-/
namespace CgGlobal.Payroll
open TaxKernel TaxKernel.Global

def title : String := "Taxe unique sur les salaires"
def exemptClasses : List String :=
  ["cgTusState", "cgTusLocalAuthority", "cgTusPublicNonAutonomous",
   "cgTusDiplomaticMission", "cgTusConsularMission", "cgTusCooperationTechnicalAssistance",
   "cgTusIndividualForfait", "cgTusAgriculturalCompany"]
def agricultural : List String := ["agriculture", "livestock", "fishFarming", "pisciculture"]
def unresolved : List String :=
  ["petroleum", "petroleumContractor", "cgTusInvestmentRegime", "cgTusAgreementRegime",
   "government", "publicAdministration"]

def rate (f : EmployerFacts) (flags : List String) (isCompany : Bool) : Option Int :=
  let sectors := f.sectors.getD []
  let classes := sectors ++ flags
  if classes.any exemptClasses.contains then some 0
  else if classes.contains "cgTusPetroleumCompany" then some 250
  else if classes.any unresolved.contains then none
  else if sectors.any agricultural.contains then
    if !sectors.all agricultural.contains then none
    else if isCompany then
      if flags.contains "cgTusIndividualActual" then some 750 else some 0
    else none
  else some 750

def statute (year : String) (bp : Int) : String :=
  if bp == 0 then "TUS Article5 (LF2024 Loi39-2023), retained2025/2026: stated exempt employer class"
  else "TUS Article3 and Article6 (LF2012 Loi36-2011; LF2021 Loi66-2020/LFR2021 Loi37-2021), " ++
    (if bp == 250 then "2,5% gross for stated petroleum-company class" else "7,5% gross, no ceiling") ++
    "; reviewed" ++ year ++ ": LF2022 point9 Art8 le reste sans changement; LF2023/24/25/26 Article8 proceeds amendments; owners/CG/TUS_SOURCES.json"

def companyFlags (g : CanonGlobal) : List String := g.company.flags

def lines (g : CanonGlobal) : List (EmployerFacts × Int × String × Bearer × List String) :=
  if g.entity == .company then
    if g.company.payroll > 0 then
      [(companyEmployer g, g.company.payroll, "payroll", .entity, companyFlags g)] else []
  else
    (g.household.adults.zipIdx.filter fun (a,_) => a.wages > 0).map fun (a,i) =>
      (employerOf g i, a.wages, s!"adult {i+1}", .employer, [])

def family (year : String) : Family :=
  { name := "3000 " ++ title, covers := [.payroll]
    run := fun _ g _ => (lines g).filterMap fun (f,w,event,bearer,flags) =>
      (rate f flags (g.entity == .company)).map fun bp =>
        charge .payroll title w id (fun x => divR .down (bp * pos x) BP)
          (event := event) (level := .central) (bearer := bearer) (statute := statute year bp) }

def diagnostics (g : CanonGlobal) : List String :=
  (lines g).filterMap fun (f,_,event,_,flags) =>
    match rate f flags (g.entity == .company) with
    | none => some ("TUS: " ++ event ++ ": stated petroleum, agreement, public or agricultural employer class needs legal-form or allocation facts and is unsupported; no charge for this levy")
    | some _ => if f.sectors.isNone && flags.isEmpty then
        some ("TUS: " ++ event ++ ": employer class absent; ordinary employer convention used; special agreement benefits not computed")
      else none

def oldNote (s : String) : Bool :=
  s.startsWith "Fonds national de construction 2 % and ACPE/FONEA 0,5 % (CLEISS 2023) stand for"

def wrap (m : GlobalModel) : GlobalModel :=
  if m.year != 2025 && m.year != 2026 then m else
  { m with
    families := m.families.map fun f => if f.isFamily CgGlobal.fncAcpe then family (toString m.year) else f
    unsupported := fun args g => (m.unsupported args g).filter (fun n => !oldNote n) ++ diagnostics g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end CgGlobal.Payroll
