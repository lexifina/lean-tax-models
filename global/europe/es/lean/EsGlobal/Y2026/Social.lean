import EsGlobal.Social
import EsGlobal.Y2026.Pit.Work
import TaxKernel.WellFormed

/-!
# ES 2026: employer social contributions (2200) (builder 2, y2026 S3)

Source: RESEARCH_ERRATA 2026-11-22 (reviewer C): Orden PJC/297/2026 (30.3.2026, BOE-A-2026-7296, applies from 1.1.2026):
tope máximo 5 101,20 €/month (2025: 4 909,50), i.e. 61 214 € a year (12 x, as the 2025 model); contingencias comunes
23,60 %, desempleo 5,50 %, FP 0,60 % unchanged; readFOGASA0.20%, solidarity0.96/1.04/1.22%, groups1-7floors; MEI 0,90 % of which 0,75 % empresa (2025: 0,67 %).
-/

namespace EsGlobal.Y2026.Social
open TaxKernel TaxKernel.Global EsGlobal.Social

def cap26 : Int := 61214
def c0_26 : Contribution := { c0 with ceiling := cap26 }

-- provenance: property (well-formedness of the parameter record)
theorem c0_26_valid : TaxKernel.Contribution.wf c0_26 = true := by decide
def c1_26 : Contribution := { c1 with ceiling := cap26 }

-- provenance: property (well-formedness of the parameter record)
theorem c1_26_valid : TaxKernel.Contribution.wf c1_26 = true := by decide
def c2_26 : Contribution := { c2 with ceiling := cap26 }

-- provenance: property (well-formedness of the parameter record)
theorem c2_26_valid : TaxKernel.Contribution.wf c2_26 = true := by decide
def c3_26 : Contribution := { c3 with sched := Schedule.flat 75, ceiling := cap26 }

-- provenance: property (well-formedness of the parameter record)
theorem c3_26_valid : TaxKernel.Contribution.wf c3_26 = true := by decide

def contribs26 : List (Contribution × Oecd × String) :=
  [(c0_26, .sscEmployer, "Orden PJC/297/2026: CC 23,60 % empresa; tope 5.101,20 €/mes"),
   (c1_26, .sscEmployer, "Orden PJC/297/2026: desempleo 5,50 % empresa"),
   (c2_26, .sscEmployer, "Orden PJC/297/2026: FP 0,60 % empresa"),
   (c3_26, .sscEmployer, "Orden PJC/297/2026: MEI 0,75 % empresa (0,90 % in all)")]

/-- Read PJC/297/2026 art3 monthlygroups1-7; annualcents for steady full-year employment. -/
def commonFloorCents26 (group : Nat) : Int :=
  if group == 1 then 2387160 else if group == 2 then 1979640
  else if group == 3 then 1722240 else if group >= 4 && group <= 7 then 1709280 else 0

def ordinaryEmployer2026 (g : CanonGlobal) (w n : Int) (ev : String) (payer : Bearer)
    (adultIndex : Option Nat := none) : List Charge :=
  let professionalMinimum := 1709280 -- PJC/297/2026 art. 2.2: «sin que pueda ser inferior a 1.424,40 euros, salvo disposición expresa en contrario», for twelve months.
  let floor := employerFloorCents g adultIndex commonFloorCents26 professionalMinimum
  let hourly := employerHourlyBases g adultIndex w (ESTax26.ssMinimumHourlyY ESTax26.yp2026)
  let ceiling := 6121440 * n
  let common := min ceiling (max (pos w * 100) (max (floor * n) (hourly.elim 0 (·.common))))
  let professional := min ceiling (max (pos w * 100) (max (if floor > 0 then professionalMinimum * n else 0) (hourly.elim 0 (·.professional))))
  let temporary := (g.raw.getObjValAs? Bool "esEmployerTemporaryStandard").toOption.getD false
  let band1 := pos (min (pos w * 100) (6733584 * n) - 6121440 * n)
  let band2 := pos (min (pos w * 100) (9182160 * n) - 6733584 * n)
  let band3 := pos (pos w * 100 - 9182160 * n)
  let mk := fun (name : String) (cents bp : Int) (st : String) => (name, bp * cents, st ++ employerHoursNote hourly)
  let office := officeEmployerEligible g w common professional 80 70 -- LGSS DA 61, cuadro II(a): «Personal en trabajos exclusivos de oficina. 0,80 0,70 1,50».
  let finalOffice := office && (g.raw.getObjValAs? Int "esEmployerOfficeAnnualBase").toOption == some w
  let cappedWorker := adultIndex.isSome && common == ceiling && professional == ceiling -- PJC/297/2026 arts. 2, 4, 16–17, 33: both bases at «5.101,20 euros mensuales» independently of group.
  let (ordinary, remainder) := ordinaryPortions (floor > 0 || hourly.isSome || finalOffice || cappedWorker) w ev payer [
   mk "Contingencias comunes (empresa)" common 2360 "PJC/297/2026 arts.1-4: employer23.60%, monthly group base",
   mk "Desempleo (empresa)" professional (if temporary then 670 else 550)
     "PJC/297/2026 art.33(2)(a): employer5.50%; declared ordinary fixed-term6.70%, excluding listed reduced-rate categories",
   mk "Formacion profesional (empresa)" professional 60 "PJC/297/2026 art.33(2)(c): employer0.60%",
   mk "MEI (empresa)" common 75 "PJC/297/2026 art.16: employer0.75% on common-contingency base",
   mk "FOGASA (empresa)" professional 20 "PJC/297/2026 art.33(2)(b): employer0.20%, ordinary General Regime"]
  ordinary ++
   [flatCharge .sscEmployer "Cotizacion adicional de solidaridad (empresa)"
     (divR .down (remainder + 96 * band1 + 104 * band2 + 122 * band3) 1000000) -- PJC/297/2026 art. 17.1: do not discard a fractional solidarity contribution on the annual total.
     (event := ev) (level := .social) (bearer := payer)
     (statute := "PJC/297/2026 art.17(1): employer0.96/1.04/1.22% above monthly5101.20/5611.32/7651.80; annual steady earnings")] ++
  officeEmployerCharges office w professional (if finalOffice then remainder else 0) ev 80 70
    "PJC/297/2026 art. 4(b); LGSS DA 61, cuadro II(a), 2.3.ª y 3: IT 0,80 %, IMS 0,70 %"

def householdCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.household.adults.zipIdx.filter (fun (a, _) => 0 < a.wages)).flatMap fun (a, i) =>
    ordinaryEmployer2026 g a.wages 1 s!"adult {i + 1}" .employer (some i)

def companyCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  let n : Int := max 1 (g.company.employees : Int)
  ordinaryEmployer2026 g g.company.payroll n "payroll" .entity

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "2200/3000 employer contributions", covers := [.sscEmployer],
     run := fun args g prev => householdCharges26 g ++ companyCharges26 g }]

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard c3_26.amount 30000 == 225
#guard c3.amount 30000 == 201
#guard c0_26.amount 70000 == 14446
#guard c0.amount 70000 == 13903
#guard c0_26.amount 30000 == c0.amount 30000

end EsGlobal.Y2026.Social
