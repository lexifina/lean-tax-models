import CoGlobal.Y2026.Social
import CoGlobal.EmployerPayroll
import TaxKernel.Keys
import CoGlobal.FamilyIds
import CoGlobal.ChargeIds

/-! # Initial employer risk assessment, supplied facts

Decreto1072/2015 art2.2.4.3.5, current official Colpensiones compilation read
26-Nov-2026; URL, version and SHA256 in owners/CO/SOURCES.json.
"CLASE DE RIESGO ... VALOR INICIAL": "I ... 0.522%", "II ... 1.044%",
"III ... 2.436%", "IV ... 4.350%", "V ... 6.960%".
"Toda empresa que ingrese por primera vez ... cotizará por el valor
correspondiente al valor inicial de la clase de riesgo que le corresponda".
The supplied initial-assessment class and final annual assessment base have the
same meaning as the existing 2025 Social profile. Later adjusted rates, wage
component determination and heterogeneous workforces are outside this profile.
The current article retains this table for both 2025 and 2026; no indexed value.
The original 2025 calculation and generated year modules are preserved.
Facts are read from company or household for registry routing, with legacy root
compatibility. A present scoped tuple takes precedence as a whole; incomplete
or invalid scoped tuples do not borrow root facts. Source/conditions unchanged;
see owners/CO/FIXES.md candidate11. Negative scoped bases do not qualify.
-/
namespace CoGlobal.EmployerRisk
open TaxKernel TaxKernel.Global AmerCommon CoGlobal Lean

/-- Supported registry records; a supplied scoped pair never borrows root facts. -/
def scope (g : CanonGlobal) : Json :=
  if g.entity == .company then g.raw.getObjValD TaxKernel.K.«company».name else g.household.raw

def absentOrZero (j : Json) (key : String) : Bool :=
  match (j.getObjVal? key).toOption with
  | none => true
  | some Json.null => true
  | some _ => (j.getObjValAs? Int key).toOption.getD 1 == 0

def scopedArl (g : CanonGlobal) : Bool :=
  !(absentOrZero (scope g) "coArlInitialRiskClass" &&
    absentOrZero (scope g) "coArlAnnualAssessmentBase")

def normalised (g : CanonGlobal) : CanonGlobal :=
  if !scopedArl g then g else
  let base := ((scope g).getObjValAs? Int "coArlAnnualAssessmentBase").toOption.getD (-1)
  let raw := (g.raw.setObjVal! TaxKernel.K.«coArlInitialRiskClass».name
    ((scope g).getObjValD TaxKernel.K.«coArlInitialRiskClass».name)).setObjVal! TaxKernel.K.«coArlAnnualAssessmentBase».name
      (if base < 0 then Json.null else toJson base)
  { g with raw }

def qualified (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    Social.declaredArl2025 { (normalised g) with year := 2025 }

def applies (g : CanonGlobal) : Bool := g.year == 2026 && qualified g

def riskFamily (f : Family) : Family :=
  { f with run := fun args g ts =>
      if g.year == 2025 && scopedArl g then f.run args (normalised g) ts else
      if applies g then
        let base := pos (((normalised g).raw.getObjValAs? Int "coArlAnnualAssessmentBase").toOption.getD 0)
        let other := if g.entity == .company then
          [charge .sscEmployer "Pension and health (employer)" (chargeId := some CoGlobal.ChargeIds.PensionAndHealthEmployer) g.company.payroll id
            (fun _ => payrollAmount
              (fun w => Y2026.Social.pensionEmp26 w + Y2026.Social.healthEmp26 w) g.company)
            (event := "payroll") (level := .social) (bearer := .entity)
            (statute := "Ley100 arts18,20,204; ET114-1; Decreto4982/2007 art1; current-year SMMLV")]
          else (f.run args g ts).filter fun c => !([CoGlobal.ChargeIds.ARLPremiumEmployerClassI, CoGlobal.ChargeIds.ARLInitialRiskClassAssessment].any c.isId)
        other ++ [charge .sscEmployer "ARL initial risk-class assessment" (chargeId := some CoGlobal.ChargeIds.ARLInitialRiskClassAssessment) base id
          (fun b => divR .down (Social.declaredArlRate (normalised g) * b) 100000)
          (event := if g.entity == .company then "company workforce" else "adult 1")
          (level := .social) (bearer := if g.entity == .company then .entity else .employer)
          (statute := "Decreto1072/2015 art2.2.4.3.5: supplied initial assessment class and final annual base, 2026")]
      else f.run args (normalised g) ts }

def family (f : Family) : Family :=
  let risk := riskFamily f
  { risk with run := fun args g ts => EmployerPayroll.adjustCompanyHealth g (risk.run args g ts) }

def wrap (m : GlobalModel) : GlobalModel :=
  let families := m.families.map fun f =>
    if (f.id == some CoGlobal.FamilyIds.fam2200EmployerPensionAndHealthContribut) then family f else f
  let unsupported := fun args g =>
    let old := m.unsupported args (normalised g)
    let riskNotes := if applies g then
        old.filter (fun s => !s.startsWith "ARL at risk class I") ++
          ["ARL: supplied initial-assessment class and final annual base; subsequent rate adjustments and heterogeneous workforces outside this profile."]
      else old ++ when (scopedArl g && !qualified g)
        "ARL scoped record does not establish a complete valid initial class/final nonnegative annual base for one household adult or a uniform company workforce; no legacy root facts are borrowed. Existing ordinary contribution profile retained."
    riskNotes ++ EmployerPayroll.companyHealthNotes g
  { m with families, unsupported }

end CoGlobal.EmployerRisk
