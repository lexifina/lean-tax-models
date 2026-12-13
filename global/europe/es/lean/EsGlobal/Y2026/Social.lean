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

-- B5 statute tests: begin (euros, ticks = rate bp x earnings; expected values by arithmetic from the anchored ceiling (Anchors.lean) and the quoted rates; not the model's output)
-- provenance: statute (Orden PJC/297/2026 (BOE-A-2026-7296, from 1.1.2026): tope máximo de la base de cotización 5.101,20 euros/mes, 12 x = 61.214 euros a year; empresa contingencias comunes 23,60 %, via anchor anchor_EsGlobal_Y2026_Social_cap26): earnings 61213 / 61214 / 61215 / 122428
#guard EsGlobal.Y2026.Social.c0_26.ticks 61213 == 144462680
#guard EsGlobal.Y2026.Social.c0_26.ticks 61214 == 144465040
#guard EsGlobal.Y2026.Social.c0_26.ticks 61215 == 144465040
#guard EsGlobal.Y2026.Social.c0_26.ticks 122428 == 144465040
-- provenance: statute (Orden PJC/297/2026 (BOE-A-2026-7296, from 1.1.2026): tope máximo de la base de cotización 5.101,20 euros/mes, 12 x = 61.214 euros a year; empresa desempleo 5,50 %, via anchor anchor_EsGlobal_Y2026_Social_cap26): earnings 61213 / 61214 / 61215 / 122428
#guard EsGlobal.Y2026.Social.c1_26.ticks 61213 == 33667150
#guard EsGlobal.Y2026.Social.c1_26.ticks 61214 == 33667700
#guard EsGlobal.Y2026.Social.c1_26.ticks 61215 == 33667700
#guard EsGlobal.Y2026.Social.c1_26.ticks 122428 == 33667700
-- provenance: statute (Orden PJC/297/2026 (BOE-A-2026-7296, from 1.1.2026): tope máximo de la base de cotización 5.101,20 euros/mes, 12 x = 61.214 euros a year; empresa formación profesional 0,60 %, via anchor anchor_EsGlobal_Y2026_Social_cap26): earnings 61213 / 61214 / 61215 / 122428
#guard EsGlobal.Y2026.Social.c2_26.ticks 61213 == 3672780
#guard EsGlobal.Y2026.Social.c2_26.ticks 61214 == 3672840
#guard EsGlobal.Y2026.Social.c2_26.ticks 61215 == 3672840
#guard EsGlobal.Y2026.Social.c2_26.ticks 122428 == 3672840
-- provenance: statute (Orden PJC/297/2026 (BOE-A-2026-7296, from 1.1.2026): tope máximo de la base de cotización 5.101,20 euros/mes, 12 x = 61.214 euros a year; empresa MEI 0,75 %, via anchor anchor_EsGlobal_Y2026_Social_cap26): earnings 61213 / 61214 / 61215 / 122428
#guard EsGlobal.Y2026.Social.c3_26.ticks 61213 == 4590975
#guard EsGlobal.Y2026.Social.c3_26.ticks 61214 == 4591050
#guard EsGlobal.Y2026.Social.c3_26.ticks 61215 == 4591050
#guard EsGlobal.Y2026.Social.c3_26.ticks 122428 == 4591050
-- B5 statute tests: end

-- B7 statute tests: begin (euros, 2026; expected values by arithmetic from the anchored minimum bases (EsGlobal/Anchors.lean) and the quoted rates; not the model's output)
section B7Floor
private def b7g (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
private def b7line (w group : Nat) : TaxKernel.Global.CanonGlobal :=
  b7g s!"\{\"id\":\"e\",\"year\":2026,\"household\":\{\"adults\":[\{\"age\":40,\"wages\":{w},\"esFullYearFullTime\":true,\"contributionGroup\":{group}}]}}"
/- Orden PJC/297/2026 art. 3: bases mínimas a month, group 1 1.989,30 (x 12 = 23.871,60 euros), groups 4-7 1.424,40
   (x 12 = 17.092,80); art. 4 / LGSS: the employer's contingencias comunes 23,60 % of the common base.
   A full-year full-time worker of group 1 paid 10.000: base 23.871,60, 23,60 % = 5.633,70 -> 5.634 euros;
   group 4 paid 10.000: 17.092,80 x 23,60 % = 4.033,90 -> 4.034; group 1 paid 30.000 (above the floor): 7.080.
   The five ordinary employer items of the group-1 worker (CC 23,60 % and MEI 0,75 % on 23.871,60; desempleo 5,50 %, FP
   0,60 %, FOGASA 0,20 % on the professional minimum 17.092,80): 5.633,70 + 179,04 + 940,10 + 102,56 + 34,19 = 6.889,59,
   to the euro 6.890. -/
-- provenance: statute (Orden PJC/297/2026 arts. 2.2, 3, 4, 16, 33, via anchor anchor_EsGlobal_Y2026_Social_commonFloorCents26)
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (b7line 10000 1) 10000 1 "adult 1" .employer (some 0)).map (·.due)).head? == some 5634
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (b7line 10000 4) 10000 1 "adult 1" .employer (some 0)).map (·.due)).head? == some 4034
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (b7line 30000 1) 30000 1 "adult 1" .employer (some 0)).map (·.due)).head? == some 7080
#guard (((EsGlobal.Y2026.Social.ordinaryEmployer2026 (b7line 10000 1) 10000 1 "adult 1" .employer (some 0)).map (·.due)).take 5).foldl (· + ·) 0 == 6890
end B7Floor
-- B7 statute tests: end

-- O2B probe pins: begin (euros; expected values worked out by hand from Orden PJC/297/2026, law/pjc297_2026_boe_20261211.txt)
section O2BPins
private def o2bg (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- A payroll of 100.000.000.000 € for 1.000.000 employees (n), no floor flags, so each item is rate × base / 10^6
rounded down. Ceiling art. 6 «5.101,20 euros mensuales» × 12 × n = 6.121.440 × 10^6 cents. Items: CC 23,60 % -> 2360 ×
6.121.440 = 14.446.598.400 €; desempleo 5,50 % -> 3.366.792.000; FP 0,60 % -> 367.286.400; MEI 0,75 % -> 459.108.000;
FOGASA art. 33.2 b) «el 0,20 por ciento» -> 122.428.800. Solidarity art. 17.1: «0,96 por ciento a cargo de la empresa»
on 5.101,21-5.611,32, «1,04» on 5.611,33-7.651,80, «1,22» above 7.651,80 (monthly; × 12 × n): 96 × 612.144 + 104 ×
2.448.576 + 122 × (10^7 − 9.182.160 = 817.840) = 58.765.824 + 254.651.904 + 99.776.480 = 413.194.208 €.
With the flag esEmployerTemporaryStandard (art. 33.2 a) «6,70 por ciento será a cargo del empresario»): 670 × 6.121.440
= 4.101.364.800 €. -/
-- provenance: statute (Orden PJC/297/2026 arts. 4, 6, 16, 17.1, 33.2)
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2bg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]}}") 100000000000 1000000 "payroll" .entity).map (·.due)) == [14446598400, 3366792000, 367286400, 459108000, 122428800, 413194208]
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2bg "{\"id\":\"e\",\"year\":2026,\"esEmployerTemporaryStandard\":true,\"household\":{\"adults\":[{\"age\":40}]}}") 100000000000 1000000 "payroll" .entity).map (·.due)).take 2 == [14446598400, 4101364800]
/- Full-year full-time, group 4 (art. 3 «1.424,40»), payroll 1.000.000 € for 10^6 employees: both bases = 12 × 1.424,40
× n = 1.709.280 × 10^6 cents (art. 2.2 professional minimum «1.424,40 euros»). Annual rounding with a 0,5 € carry,
exact multiples: CC 2360 × 1.709.280 = 4.033.900.800 €; desempleo 550 × = 940.104.000; FP 60 × = 102.556.800; MEI 75 ×
= 128.196.000; FOGASA 20 × = 34.185.600; solidarity 0. -/
-- provenance: statute (Orden PJC/297/2026 arts. 2.2, 3, 4, 16, 33.2)
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2bg "{\"id\":\"e\",\"year\":2026,\"esFullYearFullTime\":true,\"esContributionGroup\":4,\"household\":{\"adults\":[{\"age\":40}]}}") 1000000 1000000 "payroll" .entity).map (·.due)) == [4033900800, 940104000, 102556800, 128196000, 34185600, 0]
end O2BPins
-- O2B probe pins: end

-- O2C probe pins: begin (euros, 2026; expected values worked out by hand from Orden PJC/297/2026, law/pjc297_2026_boe_20261211.txt, and LGSS DA 61 cuadro II(a); not the model's output)
section O2CPins
private def o2cg (s : String) : TaxKernel.Global.CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match TaxKernel.Global.parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
/- Payroll for one employee (n = 1), no floor flags (bases = pay, no annual carry, each item rate x base / 10^6 rounded
down). Rates: CC «23,60», desempleo «5,50», FP «0,60», MEI 0,75, FOGASA art. 33.2 b) «el 0,20 por ciento».
(a) 37.413 € (below the art. 6 ceiling 61.214,40): CC 2360 x 3.741.300 = 8.829.468.000 -> 8.829; desempleo 550 x ->
2.057.715.000 -> 2.057; FP 60 x -> 224.478.000 -> 224; MEI 75 x -> 280.597.500 -> 280; FOGASA 20 x -> 74.826.000 -> 74;
solidarity 0.
(b) 63.457 € (art. 17.1 first band, monthly 5.101,21-5.611,32 = annual 61.214,40-67.335,84): bases capped at 6.121.440
cents: 14.446, 3.366, 367, 459, 122; solidarity «0,96» x (6.345.700 - 6.121.440 = 224.260) = 21.528.960 -> 21.
(c) 78.913 € (second band up to 91.821,60): first band 96 x 612.144 = 58.765.824, second «1,04» x (7.891.300 -
6.733.584 = 1.157.716) = 120.402.464; total 179.168.288 -> 179. -/
-- provenance: statute (Orden PJC/297/2026 arts. 4, 6, 16, 17.1, 33.2)
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]}}") 37413 1 "payroll" .entity).map (·.due)) == [8829, 2057, 224, 280, 74, 0]
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]}}") 63457 1 "payroll" .entity).map (·.due)) == [14446, 3366, 367, 459, 122, 21]
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40}]}}") 78913 1 "payroll" .entity).map (·.due)) == [14446, 3366, 367, 459, 122, 179]
/- Office worker, LGSS DA 61 cuadro II(a) «Personal en trabajos exclusivos de oficina. 0,80 0,70 1,50» (IT 0,80 % + IMS
0,70 % of the professional base).
(d) Declared final annual base = pay 37.413 €, no floor: annual rounding with a 0,5 € carry: CC 500.000 + 8.829.468.000
-> 8.829 (carry 968.000); desempleo 968.000 + 2.057.715.000 -> 2.058 (683.000); FP 683.000 + 224.478.000 -> 225
(161.000); MEI 161.000 + 280.597.500 -> 280 (758.500); FOGASA 758.500 + 74.826.000 -> 75 (584.500); solidarity 0;
accidents 584.500 + 150 x 3.741.300 = 561.779.500 -> 561.
(e) Monthly profile, group 4, full year full time, pay 30.120 € (2.510 € a month; 2.510 x 0,80 % = 20,08 and x 0,70 % =
17,57, whole cents): bases 3.012.000 cents (above the art. 3 group-4 minimum 1.709.280); carry 500.000: CC 7.108.820.000
-> 7.108 (820.000); desempleo 1.657.420.000 -> 1.657 (420.000); FP 181.140.000 -> 181 (140.000); MEI 226.040.000 -> 226
(40.000); FOGASA 60.280.000 -> 60; solidarity 0; accidents 150 x 3.012.000 = 451.800.000 -> 451. -/
-- provenance: statute (Orden PJC/297/2026 arts. 4(b), 16, 33.2; LGSS DA 61 cuadro II(a))
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"esEmployerMonthlyOfficeOrdinary\":true,\"esEmployerOfficeExclusive\":true,\"esEmployerOfficeOnlyAtPremises\":true,\"esEmployerOfficeNoActivityRisk\":true,\"esEmployerOfficeAnnualBase\":37413,\"household\":{\"adults\":[{\"age\":40,\"wages\":37413}]}}") 37413 1 "adult 1" .employer (some 0)).map (·.due)) == [8829, 2058, 225, 280, 75, 0, 561]
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"esEmployerMonthlyOfficeOrdinary\":true,\"esEmployerOfficeExclusive\":true,\"esEmployerOfficeOnlyAtPremises\":true,\"esEmployerOfficeNoActivityRisk\":true,\"esEmployerFinalMonthlyCashBase\":true,\"esEmployerSingleFullCalendarEmployment\":true,\"esFullYearFullTime\":true,\"esEmployerOfficeTariffConfirmed\":true,\"esContributionGroup\":4,\"household\":{\"adults\":[{\"age\":40,\"wages\":30120}]}}") 30120 1 "adult 1" .employer (some 0)).map (·.due)) == [7108, 1657, 181, 226, 60, 0, 451]
/- Part-time hourly floors, PJC/297/2026 art. 39 (law/pjc297_2026_boe_20261211.txt line 728: «las bases mínimas por horas
aplicables a los contratos de trabajo a tiempo parcial»): group 1 «11,98», groups 4-11 «8,58» euros/hour (the lowest is
also used when the group is not given); hours a week annualised over 52 weeks (model's annual profile).
(f) Adult 40, wages 5.000 €, 20 h a week, group 1: common floor 11,98 x 20 x 52 = 12.459,20 €, professional floor 8,58 x
20 x 52 = 8.923,20 €. Annual rounding, 0,5 € opening carry: CC 2.940.371.200 + 500.000 -> 2.940 (871.200); desempleo
550 x 892.320 = 490.776.000 + 871.200 -> 491 (647.200); FP 53.539.200 + 647.200 -> 54 (186.400); MEI 75 x 1.245.920 =
93.444.000 + 186.400 -> 93 (630.400); FOGASA 17.846.400 + 630.400 -> 18 (476.800); solidarity 0.
(g) Same at 20,5 h, no group: both floors 8,58 x 20,5 x 52 = 9.146,28 €: CC 2.158.522.080 + 500.000 -> 2.159 (22.080);
desempleo 503.045.400 + 22.080 -> 503 (67.480); FP 54.877.680 + 67.480 -> 54 (945.160); MEI 68.597.100 + 945.160 -> 69
(542.260); FOGASA 18.292.560 + 542.260 -> 18 (834.820); solidarity 0.
(h) Model scope (property): the hourly profile needs age 18-64 and fewer than 40 h a week; at age 18 it applies
(as (f)); at age 65 or at 40 h the bases are the pay itself (5.000 €, no carry): 1.180, 275, 30, 37, 10, 0. -/
-- provenance: statute (Orden PJC/297/2026 arts. 4, 16, 33.2, 39.1)
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"wages\":5000,\"hoursPerWeek\":20,\"contributionGroup\":1}]}}") 5000 1 "adult 1" .employer (some 0)).map (·.due)) == [2940, 491, 54, 93, 18, 0]
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"wages\":5000,\"hoursPerWeek\":20.5}]}}") 5000 1 "adult 1" .employer (some 0)).map (·.due)) == [2159, 503, 54, 69, 18, 0]
-- provenance: property (model scope of the hourly profile: ages 18-64, under 40 h a week)
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":18,\"wages\":5000,\"hoursPerWeek\":20,\"contributionGroup\":1}]}}") 5000 1 "adult 1" .employer (some 0)).map (·.due)) == [2940, 491, 54, 93, 18, 0]
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":65,\"wages\":5000,\"hoursPerWeek\":20,\"contributionGroup\":1}]}}") 5000 1 "adult 1" .employer (some 0)).map (·.due)) == [1180, 275, 30, 37, 10, 0]
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"wages\":5000,\"hoursPerWeek\":40,\"contributionGroup\":1}]}}") 5000 1 "adult 1" .employer (some 0)).map (·.due)) == [1180, 275, 30, 37, 10, 0]
/- (i) Office monthly profile, group 4, pay 30.000 € (2.500 € a month): bases 3.000.000 cents; carry 500.000 throughout:
7.080, 1.650, 180, 225, 60, solidarity 0; accidents (0,80 + 0,70) % x 30.000 = 450 exactly (150 x 3.000.000 = 450 x 10^6).
(j) Model scope (property): the office line needs ages 18-64: at 18 the line is there, at 65 there is no accident line. -/
-- provenance: statute (Orden PJC/297/2026 arts. 4(b), 16, 33.2; LGSS DA 61 cuadro II(a))
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"esEmployerMonthlyOfficeOrdinary\":true,\"esEmployerOfficeExclusive\":true,\"esEmployerOfficeOnlyAtPremises\":true,\"esEmployerOfficeNoActivityRisk\":true,\"esEmployerFinalMonthlyCashBase\":true,\"esEmployerSingleFullCalendarEmployment\":true,\"esFullYearFullTime\":true,\"esEmployerOfficeTariffConfirmed\":true,\"esContributionGroup\":4,\"household\":{\"adults\":[{\"age\":40,\"wages\":30000}]}}") 30000 1 "adult 1" .employer (some 0)).map (·.due)) == [7080, 1650, 180, 225, 60, 0, 450]
-- provenance: property (model scope of the office line: ages 18-64)
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"esEmployerMonthlyOfficeOrdinary\":true,\"esEmployerOfficeExclusive\":true,\"esEmployerOfficeOnlyAtPremises\":true,\"esEmployerOfficeNoActivityRisk\":true,\"esEmployerFinalMonthlyCashBase\":true,\"esEmployerSingleFullCalendarEmployment\":true,\"esFullYearFullTime\":true,\"esEmployerOfficeTariffConfirmed\":true,\"esContributionGroup\":4,\"household\":{\"adults\":[{\"age\":18,\"wages\":30000}]}}") 30000 1 "adult 1" .employer (some 0)).map (·.due)).length == 7
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"esEmployerMonthlyOfficeOrdinary\":true,\"esEmployerOfficeExclusive\":true,\"esEmployerOfficeOnlyAtPremises\":true,\"esEmployerOfficeNoActivityRisk\":true,\"esEmployerFinalMonthlyCashBase\":true,\"esEmployerSingleFullCalendarEmployment\":true,\"esFullYearFullTime\":true,\"esEmployerOfficeTariffConfirmed\":true,\"esContributionGroup\":4,\"household\":{\"adults\":[{\"age\":65,\"wages\":30000}]}}") 30000 1 "adult 1" .employer (some 0)).map (·.due)).length == 6
/- (k) Annual carry kept modulo 10^6 (ordinaryPortions: each item takes whole euros of carry + rate x base, the
fraction below 1 € is carried; PJC/297/2026 art. 17.1 annual total). Adult 40, wages 3.000 €, 10,88 h a week, group 1:
common floor 11,98 x 10,88 x 52 = 6.777,8048 -> 677.780 cents; professional 8,58 x 10,88 x 52 = 4.854,2208 -> 485.422.
CC 2360 x 677.780 = 1.599.560.800 + 500.000 = 1.600.060.800 -> 1.600 (60.800); desempleo 550 x 485.422 = 266.982.100
+ 60.800 = 267.042.900 -> 267 (42.900); FP 29.125.320 + 42.900 = 29.168.220 -> 29 (168.220); MEI 75 x 677.780 =
50.833.500 + 168.220 = 51.001.720 -> 51 (1.720); FOGASA 9.708.440 + 1.720 = 9.710.160 -> 9 (710.160); solidarity 0.
(The opening carry 500.000 is not pinned by a +1 test: all rates are multiples of 5, so carry + rate x base never ends
in 999.999 and a +1 change is output-equivalent.) -/
-- provenance: statute (Orden PJC/297/2026 arts. 4, 16, 17.1, 33.2, 39.1)
#guard ((EsGlobal.Y2026.Social.ordinaryEmployer2026 (o2cg "{\"id\":\"e\",\"year\":2026,\"household\":{\"adults\":[{\"age\":40,\"wages\":3000,\"hoursPerWeek\":10.88,\"contributionGroup\":1}]}}") 3000 1 "adult 1" .employer (some 0)).map (·.due)) == [1600, 267, 29, 51, 9, 0]
end O2CPins
-- O2C probe pins: end
