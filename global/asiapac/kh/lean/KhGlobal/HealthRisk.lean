import KhGlobal.SalaryScope
import TaxKernel.Keys
import TaxKernel.KeyRead
import KhGlobal.FamilyIds

/-! Ordinary Labour Law employer health and occupational-risk contributions,
2025/2026. Prakas449/2017 art4 and annex1, effective1January2018 (art11);
Social Security Law2019 art104 expressly continues existing branch instruments.
SD144/2021 arts4-5 and Prakas168/2022 art18 /274/2026 art14 retain the wage
floor/cap. Upper class means are compatible with those limits; lower classes
remain unresolved and produce an incomplete-contribution diagnostic.
Original Khmer rows, URLs, dates, hashes and conditions: owners/KH/HEALTH_RISK_LAW.md.
Pension, salary and other family output objects are retained. -/
namespace KhGlobal.HealthRisk
open TaxKernel TaxKernel.Global Lean

def riskLabel : String := "NSSF occupational risks (employer 0.8 %)"
def healthLabel : String := "NSSF health care (employer 2.6 %)"
def selected (c : Charge) : Bool := c.tax == riskLabel || c.tax == healthLabel

/-- Annex1: «៤០០.០០១–៤៥០.០០០ | ៤២៥.០០០» through
«១.១៥០.០០១–១.២០០.០០០ | ១.១៧៥.០០០», followed by
«១.២០០.០០១ ឡើង | ១.២០០.០០០». Means increase by50000.
Whole-KHR wages in each supplied month, or twelve equal months. -/
def monthlyBase (monthly : Int) : Except String Int := do
  if monthly == 0 then return 0
  if monthly < 0 then throw "negative monthly wage is outside the contribution contract"
  if monthly <= 400000 then
    throw "post-SD144 lower wage-class mapping at or below400000KHR is unresolved; contributions are incomplete"
  return if monthly > 1200000 then 1200000 else ((monthly - 1) / 50000) * 50000 + 25000

def annualBase (g : CanonGlobal) (i : Nat) : Except String Int := do
  let wage := (g.household.adults.getD i {}).wages
  if wage == 0 then return 0
  if g.household.year != 2025 && g.household.year != 2026 then throw "contribution year is not read"
  if wage < 0 then throw "negative annual wage is outside the contribution contract"
  let j := (TaxKernel.K.«adults».arr g.household.raw).toList.getD i Json.null
  let covered ← match j.getObjVal? TaxKernel.K.«nssfHealthRiskCovered».name with
    | .error _ => pure true
    | .ok .null => pure true
    | .ok (.bool b) => pure b
    | _ => throw "nssfHealthRiskCovered requires a boolean coverage fact"
  if !covered then throw "employment outside ordinary Labour Law health/risk coverage is not computed"
  match j.getObjVal? TaxKernel.K.«nssfHealthRiskMonthlyWages».name with
  | .error _ | .ok .null =>
    if wage % 12 != 0 then throw "fractional monthly wage or unequal months require a monthly wage schedule"
    return 12 * (← monthlyBase (wage / 12))
  | .ok (.arr months) =>
    if months.size != 12 then throw "monthly wage schedule must contain twelve months"
    let wages ← months.toList.mapM fun x =>
      match x.getInt? with
      | .ok w => pure w
      | .error _ => throw "monthly wages must be whole-KHR integers"
    if wages.any (fun w => w < 0) then throw "negative monthly wage is outside the contribution contract"
    if wages.foldl (· + ·) 0 != wage then throw "monthly wage sum must equal annual wages"
    let bases ← wages.zipIdx.mapM fun (w,k) => do
      if w == 0 then throw (s!"month {k + 1}: zero-wage month employment and contribution status are unresolved")
      match monthlyBase w with
      | .ok b => pure b
      | .error why => throw (s!"month {k + 1}: " ++ why)
    return bases.foldl (· + ·) 0
  | .ok _ => throw "monthly wage schedule must be an array"

def citation : String :=
  "Official MLVT Prakas449(10November2017) art4/annex1 and art5 monthly remittance, effective1January2018 art11: ordinary employer risk0.8% and health2.6% on published monthly class mean; Law on Social Security2019 art104 continues branch instruments and full employer health share; SD144/2021 arts4-5, Prakas168/2022 art18 and274/2026 art14. Both2025/2026 fixed compatible upper classes; twelve supplied monthly wages or equal monthly wages; lower classes and other coverage explicitly incomplete. Original quotations/URLs/hashes: owners/KH/HEALTH_RISK_LAW.md."

/-- Art4 «០,៨ ... ភាគរយ» risk and «២,៦ ... ភាគរយ» health.
Published means give exact whole-KHR monthly contributions at both rates. -/
def contributions (g : CanonGlobal) (label : String) (rate : Int) : List Charge :=
  g.household.adults.zipIdx.flatMap fun (a,i) =>
    match annualBase g i with
    | .error _ => []
    | .ok base => if base == 0 then [] else
      [charge .sscEmployer label a.wages (fun _ => base)
        (fun b => divR .down (rate * b) BP)
        (event := s!"adult {i + 1}") (level := .social) (bearer := .employer) (statute := citation)]

/-- Prakas449/2017 art4: «០,៨ ... ភាគរយ» employer occupational-risk rate (basis points). -/
def riskRateBp : Int := 80
/-- Prakas449/2017 art4: «២,៦ ... ភាគរយ» employer health-care rate (basis points). -/
def healthRateBp : Int := 260

def unsupported (g : CanonGlobal) : List String :=
  if g.entity == .company then [] else
  g.household.adults.zipIdx.flatMap fun (_,i) =>
    match annualBase g i with
    | .ok _ => []
    | .error why => [s!"NSSF health/risk (adult {i + 1}) not computed: " ++ why]

def wrapModel (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families.map fun f =>
      if f.id != some KhGlobal.FamilyIds.fam2200EmployerSocialContributions then f else
      { f with run := fun args g prior =>
          let old := f.run args g prior
          if g.entity == .company then old else
          contributions g riskLabel riskRateBp ++ contributions g healthLabel healthRateBp ++ old.filter (fun c => !selected c) },
    unsupported := fun args g => m.unsupported args g ++ unsupported g }

def wrap (d : DatedModel) : DatedModel :=
  { d with base := wrapModel d.base, years := d.years.map wrapModel }
end KhGlobal.HealthRisk
