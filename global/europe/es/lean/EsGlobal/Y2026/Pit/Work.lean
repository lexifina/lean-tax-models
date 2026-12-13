import EsGlobal.Y2026.Pit.Params
import ESTax.Work

-- Copied from the vendored 1.x `ESTax/Work.lean` by y2026/tools/pit_copy.py (namespace ESTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Employee social contributions (Orden PJC/178/2025) and rendimientos del trabajo (LIRPF arts. 17-20)
-/

namespace ESTax26
open TaxKernel

/-! ## Seguridad Social, employee share -/

/-- The yearly Orders set “bases mínimas por horas aplicables a los contratos de trabajo a tiempo parcial”; Art. 39.2
of Orden PJC/178/2025 says “La base mínima mensual de cotización será el resultado de multiplicar el número de horas
realmente trabajadas por la base mínima horaria”. The ordinary model maps annual wage to regular weekly hours only
where hours are absent; that adapter assumption is min(40, max(1, round(40 × wage / annual SMI, 2))). The 40-hour
ceiling quotes ET art. 34.1: “La duración máxima de la jornada ordinaria de trabajo será de cuarenta horas semanales
de trabajo efectivo de promedio en cómputo anual.” The 52-week annualisation is a model assumption; the Order itself
sets monthly bases. -/
def ssEstimatedHoursWeeklyY (yp : YP) (w : Int) : Int :=
  if w <= 0 || yp.annualSmi <= 0 then 0
  else min 4000 (max 100 (divR .halfUp (4000 * w) yp.annualSmi))

/-- The group-specific rate is used when supplied; without a group, use the lowest listed rate (groups 4–11 in the
2022–2026 tables) and expose the unrepresented group as grade C. -/
def ssMinimumHourlyY (yp : YP) (group : Option Nat) : Int :=
  match group with
  | some g => if 1 <= g && g <= 11 then (yp.ssMinimumHourlyByGroup[g - 1]?).getD (yp.ssMinimumHourlyByGroup.getLastD 0)
    else yp.ssMinimumHourlyByGroup.getLastD 0
  | none => yp.ssMinimumHourlyByGroup.getLastD 0

/-- Monthly full-time minimum base for the group (Orden art. 3: “Bases mínimas – Euros/mes”). -/
def ssMinimumMonthlyY (yp : YP) (group : Option Nat) : Int :=
  match group with
  | some g => if 1 <= g && g <= 11 then (yp.ssMinimumMonthlyByGroup[g - 1]?).getD (yp.ssMinimumMonthlyByGroup.getLastD 0)
    else yp.ssMinimumMonthlyByGroup.getLastD 0
  | none => yp.ssMinimumMonthlyByGroup.getLastD 0

/-- Hourly minimums apply to a part-time schedule (`hoursPerWeek` in hundredths of an hour), capped at the annualised
full-time monthly minimum base (12 × Orden art. 3 “Bases mínimas – Euros/mes”; Orden PCM/244/2022 art. 3 & 36,
PCM/74/2023 art. 3 & 37, PJC/51/2024 art. 3 & 37, PJC/178/2025 art. 3 & 39, PJC/297/2026 art. 3 & 39). -/
def ssHourlyMinimumBaseY (yp : YP) (w : Int) (hoursPerWeek : Option Int) (group : Option Nat) : Int :=
  let hours := hoursPerWeek.getD (ssEstimatedHoursWeeklyY yp w)
  if hours <= 0 || 4000 <= hours then 0
  else min (12 * ssMinimumMonthlyY yp group) (divR .halfUp (ssMinimumHourlyY yp group * 52 * hours) 100)

def ssBaseProfileY (yp : YP) (w : Int) (hoursPerWeek : Option Int) (group : Option Nat)
    (fullYearFullTime : Bool := false) : Int :=
  let floor := if fullYearFullTime && yp.year == 2026 && w > 0 then
    12 * ssMinimumMonthlyY yp none -- PJC/297/2026 arts. 2.2, 3: ordinary professional minimum «1.424,40 euros», also a lower bound if the group is unknown.
    else ssHourlyMinimumBaseY yp w hoursPerWeek group
  min yp.baseMaxima (max (pos w) floor)

def ssBaseY (yp : YP) (w : Int) : Int := ssBaseProfileY yp w none none

def professionalBase (yp : YP) (w common : Int) (hours : Option Int) (group : Option Nat) (fullTime : Bool) : Int :=
  if fullTime || group.isNone then common else ssBaseProfileY yp w hours none -- PCM/244 art. 35.3, PCM/74 and PJC/51 art. 36.3, PJC/178 and PJC/297 art. 38.3: «por cada hora trabajada», not the common-contingency group rate.

/-- Each employee contribution, rounded to the cent separately: contingencias comunes, desempleo, formación
profesional, MEI. -/
def ssOrdinaryPartsY (yp : YP) (w : Int) (hoursPerWeek : Option Int) (group : Option Nat)
    (fullYearFullTime : Bool := false) : ESTax.EmployeeOrdinaryParts :=
  let base := ssBaseProfileY yp w hoursPerWeek group fullYearFullTime
  let common := if fullYearFullTime && w > 0 && yp.year == 2026 then max base (12 * ssMinimumMonthlyY yp group) else base -- PJC/297/2026 arts. 3, 4, 16, 33: common contingencies and MEI use the group-specific common base.
  let professional := professionalBase yp w base hoursPerWeek group fullYearFullTime
  { commonContingencies := bpOf ssCC common, unemployment := bpOf ssDesempleo professional,
    vocationalTraining := bpOf ssFP professional, mei := bpOf yp.ssMEI common } -- PJC/297/2026 art. 16: «sobre la base de cotización por contingencias comunes».

def ssOrdinaryProfileY (yp : YP) (w : Int) (hoursPerWeek : Option Int) (group : Option Nat)
    (fullYearFullTime : Bool := false) : Int :=
  (ssOrdinaryPartsY yp w hoursPerWeek group fullYearFullTime).total

def ssOrdinaryY (yp : YP) (w : Int) : Int := ssOrdinaryProfileY yp w none none

/-- Cotización adicional de solidaridad (LGSS art. 19 bis; Orden art. 17), worker share, on pay above the base
máxima. -/
def ssSolidaridad (w : Int) : Int :=
  bpOf solR1 (overlap 0 w baseMaxima solT1) + bpOf solR2 (overlap 0 w solT1 solT2) + bpOf solR3 (above 0 w solT2)

-- Y2026 (builder 2)
/-- Orden PJC/297/2026 art. 17 (2026), worker share: 0,19 % from the tope (5 101,20) to 5 611,32 (10 % above), 0,21 % to
7 651,80 (50 % above), 0,24 % beyond (2025: 0,15 / 0,17 / 0,19 on the 2025 bands). Annual bands. -/
def ssSolidaridad26 (w : Int) : Int :=
  bpOf 19 (overlap 0 w (12 * 510120) (12 * 561132)) + bpOf 21 (overlap 0 w (12 * 561132) (12 * 765180)) + bpOf 24 (above 0 w (12 * 765180))

/-- The cotización de solidaridad exists from 2025 only (its bands are the 2025 ones). -/
def ssSolidaridadY (yp : YP) (w : Int) : Int :=
  -- Y2026 (builder 2)
  if yp.year = 2026 then ssSolidaridad26 w else
  if yp.solidaridad then ssSolidaridad w else 0

def ssEmployeeProfileY (yp : YP) (w : Int) (hoursPerWeek : Option Int) (group : Option Nat)
    (fullYearFullTime : Bool := false) : Int :=
  ssOrdinaryProfileY yp w hoursPerWeek group fullYearFullTime + ssSolidaridadY yp w

def ssEmployeeY (yp : YP) (w : Int) : Int := ssEmployeeProfileY yp w none none

/-- Employer contributions used for the art. 81 bis.2 limit (lower bound: no AT/EP, no FOGASA). -/
def ssEmployerLBProfileY (yp : YP) (w : Int) (hoursPerWeek : Option Int) (group : Option Nat)
    (fullYearFullTime : Bool := false) : Int :=
  let base := ssBaseProfileY yp w hoursPerWeek group fullYearFullTime
  let professional := professionalBase yp w base hoursPerWeek group fullYearFullTime
  let professionalRate := 550 + 60 -- Ordinary indefinite contract: «5,50 por ciento ... a cargo del empresario», formación «0,60 por ciento» (annual collection orders; arts. 33 in 2025/26).
  tc ((yp.ssEmployer - professionalRate) * base + professionalRate * professional)

def ssEmployerLBY (yp : YP) (w : Int) : Int := ssEmployerLBProfileY yp w none none

/-- The 2025 public functions remain the fixed-key wrappers over `yp2025`. -/
def ssBase (w : Int) : Int := ssBaseY yp2025 w
def ssOrdinary (w : Int) : Int := ssOrdinaryY yp2025 w
def ssEmployee (w : Int) : Int := ssEmployeeY yp2025 w
def ssEmployerLB (w : Int) : Int := ssEmployerLBY yp2025 w

/-! ## Rendimiento neto del trabajo -/

/-- LIRPF art. 19.2 f), last paragraph: the 2.000 € "tendrán como límite el rendimiento íntegro del trabajo una vez
minorado por el resto de gastos deducibles". -/
def otrosGastosApplied (rit ss : Int) : Int := min otrosGastos (pos (rit - ss))

/-- LIRPF art. 20 (RDL 4/2024): the reducción by rendimiento neto `rnt` (art. 19.2 a)-e) only: "el rendimiento neto
del trabajo será el resultante de minorar el rendimiento íntegro en los gastos previstos en las letras a), b), c), d) y
e)") and the taxpayer's other income `otras` ("rentas, excluidas las exentas, distintas de las del trabajo").
Before the "saldo no podrá ser negativo" cap. -/
def red20 (rnt otras : Int) : Int :=
  if r20Limite ≤ rnt then 0
  else if r20Otras < otras then 0
  else if rnt ≤ r20T1 then r20Max
  else if rnt ≤ r20T2 then r20Max - mulDiv (rnt - r20T1) r20K1 100
  else pos (r20Mid - mulDiv (rnt - r20T2) r20K2 100)

/-- The same reducción before rounding, in hundredths of a cent (exact: 1,75 and 1,14 have two decimals). -/
def red20Exact (rnt otras : Int) : Int :=
  if r20Limite ≤ rnt then 0
  else if r20Otras < otras then 0
  else if rnt ≤ r20T1 then 100 * r20Max
  else if rnt ≤ r20T2 then 100 * r20Max - (rnt - r20T1) * r20K1
  else 100 * r20Mid - (rnt - r20T2) * r20K2

/-- LIRPF disp. adicional 61.ª (Ley 5/2025): the amount before its cuota limit, by the rendimientos íntegros del
trabajo from an employment relationship `w` and the other income `otras`. -/
def smiAmount (w otras : Int) : Int :=
  if smiLimite ≤ w then 0
  else if r20Otras < otras then 0
  else if w ≤ smiT1 then smiMax
  else pos (smiMax - mulDiv (w - smiT1) 2 10)


/-! ## The same, for any ejercicio (`YP`, round 5). The 2025 public functions above are these at `yp2025`. -/

def red20Y (yp : YP) (rnt otras : Int) : Int :=
  if yp.r20Limite ≤ rnt then 0
  else if r20Otras < otras then 0
  else if rnt ≤ yp.r20T1 then yp.r20Max
  else if rnt ≤ yp.r20T2 then yp.r20Max - mulDiv (rnt - yp.r20T1) yp.r20K1 100
  else pos (yp.r20Mid - mulDiv (rnt - yp.r20T2) yp.r20K2 100)

-- Y2026 (owner ES; LIRPF DA 61.ª, as amended for 2026)
/-- LIRPF disposición adicional 61.ª as amended by Real Decreto-ley 5/2026, art. 28 (BOE-A-2026-3810; in force from
1 January 2026; official text https://www.boe.es/buscar/act.php?id=BOE-A-2026-3810; held `europe/es/law/rdl5_2026_boe_20261126.html`, BOE page version 2026-09-30, SHA-256 1f9ab61c5d0e4618a8188197feb2ec096d05be637b634d33cd12c7b458106209):
"Con efectos desde 1 de enero de 2026"; qualifying gross work income comes from "la prestación efectiva de servicios correspondientes a una relación laboral o estatutaria" and must be "inferiores a 20.048,45 euros anuales"; other non-exempt income must not be "superiores a 6.500 euros"; full deduction where qualifying income is "iguales o inferiores a 17.094 euros anuales: 590,89 euros anuales"; above that, "590,89 euros menos el resultado de multiplicar por 0,2 la diferencia"; the deduction is capped by "El importe de la deducción no podrá exceder de la parte de la suma de las cuotas íntegras estatal y autonómica que proporcionalmente corresponda a los rendimientos netos del trabajo"; then "se restará de la cuota líquida total ... una vez practicada la deducción prevista en el artículo 80". Money is in cents. -/
def smiAmount2026 (w otras : Int) : Int :=
  if 2004845 ≤ w then 0
  else if eur 6500 < otras then 0
  else if w ≤ eur 17094 then 59089
  else pos (59089 - mulDiv (w - eur 17094) 2 10)

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard smiAmount2026 (eur 17094) (eur 6500) == 59089
#guard smiAmount2026 (eur 17095) (eur 6500) == 59069
#guard smiAmount2026 (eur 20047) (eur 6500) == 29
#guard smiAmount2026 (eur 17094) (eur 6501) == 0
#guard smiAmount2026 (eur 20048 + 45) (eur 6500) == 0

def smiAmountY (yp : YP) (w otras : Int) : Int :=
  if yp.da61_2026 then smiAmount2026 w otras
  else if yp.da61 then smiAmount w otras else 0

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard smiAmountY yp2026 (eur 17094) (eur 6500) == 59089

theorem ssEmployeeY_2025 (w : Int) : ssEmployeeY yp2025 w = ssEmployee w := rfl
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)
theorem ssEmployerLBY_2025 (w : Int) : ssEmployerLBY yp2025 w = ssEmployerLB w := rfl
theorem red20Y_2025 (rnt otras : Int) : red20Y yp2025 rnt otras = red20 rnt otras := rfl


end ESTax26

-- B5 statute tests: begin (cents, 2026; expected values by arithmetic from the anchored rates (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (Orden PJC/297/2026 (from 1.1.2026): worker shares contingencias comunes 4,70 %, desempleo 1,55 %, formación profesional 0,10 % (via anchor anchor_ESTax26_ssFP), MEI 0,15 % (via anchor anchor_ESTax26_yp2026_ssMEI), each rounded to the cent; base máxima 5.101,20 euros/month = 61.214,40 a year): annual pay 30.000 / 100.000 euros, no hours or group given
#guard (ESTax26.ssOrdinaryPartsY ESTax26.yp2026 3000000 none none).commonContingencies == 141000
#guard (ESTax26.ssOrdinaryPartsY ESTax26.yp2026 3000000 none none).unemployment == 46500
#guard (ESTax26.ssOrdinaryPartsY ESTax26.yp2026 3000000 none none).vocationalTraining == 3000
#guard (ESTax26.ssOrdinaryPartsY ESTax26.yp2026 3000000 none none).mei == 4500
#guard (ESTax26.ssOrdinaryPartsY ESTax26.yp2026 10000000 none none).commonContingencies == 287708
#guard (ESTax26.ssOrdinaryPartsY ESTax26.yp2026 10000000 none none).unemployment == 94882
#guard (ESTax26.ssOrdinaryPartsY ESTax26.yp2026 10000000 none none).vocationalTraining == 6121
#guard (ESTax26.ssOrdinaryPartsY ESTax26.yp2026 10000000 none none).mei == 9182
-- provenance: statute (LGSS art. 19 bis and Orden PJC/297/2026: cotización adicional de solidaridad, worker share 0,19 % / 0,21 % / 0,24 % of pay above the base máxima (5.101,20 euros/month) up to 110 %, 110-150 % and above 150 % of it, via anchor anchor_ESTax26_ssSolidaridad26): 2026, pay 61.214,40 / 67.335,84 / 91.821,60 / 101.821,60 euros
#guard ESTax26.ssSolidaridadY ESTax26.yp2026 6121440 == 0
#guard ESTax26.ssSolidaridadY ESTax26.yp2026 6733584 == 1163
#guard ESTax26.ssSolidaridadY ESTax26.yp2026 9182160 == 6305
#guard ESTax26.ssSolidaridadY ESTax26.yp2026 10182160 == 8705
-- B5 statute tests: end

-- B8 statute tests: begin
/- B8 (wrong-number detection): Orden PJC/297/2026 (law/boe_pjc297_2026.a6.txt) art. 3 "Bases mínimas – Euros/mes":
group 1 1.989,30; 2 1.649,70; 3 1.435,20; 4-11 1.424,40 (8-11 printed as 47,48 a day = 1.424,40 for 30 days); art. 39.1
"bases mínimas por horas": 11,98; 9,94; 8,65; 8,58 (groups 4-11). A part-time worker on 20 hours a week (2000
hundredths), the model's 52 weeks: group 1 11,98 x 52 x 20 = 12.459,20 a year; group 4 8,58 x 52 x 20 = 8.923,20; both
below 12 x the monthly minimum. -/
-- provenance: statute (Orden PJC/297/2026 arts. 3, 39.1, law/boe_pjc297_2026.a6.txt)
#guard (List.range 11).map (fun i => ESTax26.ssMinimumMonthlyY ESTax26.yp2026 (some (i + 1))) == [198930, 164970, 143520, 142440, 142440, 142440, 142440, 142440, 142440, 142440, 142440]
#guard (List.range 11).map (fun i => ESTax26.ssMinimumHourlyY ESTax26.yp2026 (some (i + 1))) == [1198, 994, 865, 858, 858, 858, 858, 858, 858, 858, 858]
#guard ESTax26.ssHourlyMinimumBaseY ESTax26.yp2026 0 (some 2000) (some 1) == 1245920 && ESTax26.ssHourlyMinimumBaseY ESTax26.yp2026 0 (some 2000) (some 4) == 892320
-- B8 statute tests: end

-- O2 probe pins: begin (exact values worked out by hand from the law; money in cents, halfUp rounding)
-- provenance: statute (Orden PJC/297/2026 art. 17.1, law/boe_pjc297_2026.a6.txt: worker «0,19», «0,21», «0,24» por ciento; bands 5.101,20 / 5.611,32 / 7.651,80 €/month ×12). 6.200.125-6.121.440=78.685 ×0,19 % = 149,5 -> 150
#guard ESTax26.ssSolidaridad26 6200125 == 150
-- provenance: statute (same; (6.733.584-6.121.440)×0,19 % = 1.163,07 + (7.000.013-6.733.584)×0,21 % = 559,50 -> 1.723)
#guard ESTax26.ssSolidaridad26 7000013 == 1723
-- provenance: statute (same; 1.163,07 + (9.182.160-6.733.584)×0,21 %=5.142,01 + (9.300.287-9.182.160)×0,24 %=283,50 -> 6.589)
#guard ESTax26.ssSolidaridad26 9300287 == 6589
-- provenance: statute (Orden PJC/178/2025 art. 17, law/boe_pjc178_2025.html: «0,15», «0,17», «0,19» por ciento; bands 4.909,50 / 5.400,45 / 7.364,25 €/month ×12)
#guard ESTax26.ssSolidaridad 6000400 == 164
#guard ESTax26.ssSolidaridad 6800246 == 1428
#guard ESTax26.ssSolidaridad 9300287 == 5770
-- provenance: statute (LIRPF art. 20, law/lirpf_boe_20261211.txt: 7.302 € to 14.852 €; minus 1,75 × excess to 17.673,52; 2.364,34 minus 1,14 × excess); hundredths of a cent
#guard ESTax26.red20Exact 1000000 0 == 73020000
#guard ESTax26.red20Exact 1500000 0 == 70430000
#guard ESTax26.red20Exact 1800000 0 == 19921528
-- O2 probe pins: end

-- O2B probe pins: begin (cents; expected values worked out by hand from the quoted texts, not the model's output)
/- Orden PJC/297/2026 (law/pjc297_2026_boe_20261211.txt, sha256 88d1d9edde6dff15…): art. 4 «el 23,60 por ciento será a
cargo de la empresa»; art. 33.2 a) «el 5,50 por ciento será a cargo de la empresa», c) «el 0,60 por ciento será a cargo
de la empresa»; art. 16 MEI «el 0,75 por ciento será a cargo del empleador». Employer lower bound, part-time worker,
20 h/week (2000 hundredths), group 1 for the common base, pay 5.000 €:
common base = hourly group 1: 11,98 × 52 × 20 = 12.459,20 € (below 12 × 1.989,30); professional base (group not
used, art. 38.3 «por cada hora trabajada»): 8,58 × 52 × 20 = 8.923,20 €.
(23,60 + 0,75) % × 1.245.920 + (5,50 + 0,60) % × 892.320 = 2435 × 1.245.920 + 610 × 892.320 = 3.033.815.200 + 544.315.200
= 3.578.130.400 bp·cents -> 357.813,04 -> 357.813 cents. Full-time pay 34.567,89 € (no floor, below the 61.214,40
ceiling): 30,45 % × 3.456.789 = 1.052.592,25 -> 1.052.592. -/
-- provenance: statute (Orden PJC/297/2026 arts. 4, 16, 33.2, 39.1; law/pjc297_2026_boe_20261211.txt)
#guard ESTax26.ssEmployerLBProfileY ESTax26.yp2026 500000 (some 2000) (some 1) == 357813
#guard ESTax26.ssEmployerLBY ESTax26.yp2026 3456789 == 1052592
/- RD 126/2026 art. 3: «sin que en ningún caso pueda considerarse una cuantía anual inferior a 17 094 euros»; ET art.
34.1 «cuarenta horas semanales». The model's stated hours adapter (docstring above): min(40, max(1, 40 × pay / SMI)),
hundredths of an hour. Pay 8.547 € = half the SMI -> 4000 × 854.700 / 1.709.400 = 2000 (20 h); pay 10 € -> 2,34 ->
floor 100 (1 h); pay 34.567,89 € -> 80,9 -> capped 4000. -/
-- provenance: statute (RD 126/2026 art. 3; ET art. 34.1; the 40 × pay / SMI mapping is the model's documented adapter rule)
#guard ESTax26.ssEstimatedHoursWeeklyY ESTax26.yp2026 854700 == 2000
#guard ESTax26.ssEstimatedHoursWeeklyY ESTax26.yp2026 1000 == 100
#guard ESTax26.ssEstimatedHoursWeeklyY ESTax26.yp2026 3456789 == 4000
/- Orden PJC/297/2026 arts. 3 and 39.1: hourly base capped at 12 × the monthly group minimum. 39,99 h/week group 1:
11,98 × 52 × 39,99 = 24.912,17 € > 12 × 1.989,30 = 23.871,60 € -> 2.387.160; at 40 h the hourly rule is off (0).
Full-year full-time worker paid 5.000 €, group unknown: art. 2.2 «sin que pueda ser inferior a 1.424,40 euros»
-> 12 × 1.424,40 = 17.092,80 € = 1.709.280. Pay 70.000,13 € -> base máxima 12 × 5.101,20 = 61.214,40 € = 6.121.440. -/
-- provenance: statute (Orden PJC/297/2026 arts. 2.2, 3, 6, 39.1)
#guard ESTax26.ssHourlyMinimumBaseY ESTax26.yp2026 0 (some 3999) (some 1) == 2387160
#guard ESTax26.ssHourlyMinimumBaseY ESTax26.yp2026 0 (some 4000) (some 1) == 0
#guard ESTax26.ssBaseProfileY ESTax26.yp2026 500000 none none true == 1709280
#guard ESTax26.ssBaseY ESTax26.yp2026 7000013 == 6121440
/- LIRPF DA 61.ª (RDL 5/2026 art. 28): «590,89 euros menos el resultado de multiplicar por 0,2 la diferencia» above
17.094 €. Pay 19.000,37 €: 0,2 × (1.900.037 − 1.709.400) = 38.127,4 -> 38.127; 59.089 − 38.127 = 20.962 cents. -/
-- provenance: statute (LIRPF DA 61.ª as amended by RDL 5/2026 art. 28, law/rdl5_2026_boe_20261126.html)
#guard ESTax26.smiAmount2026 1900037 0 == 20962
#guard ESTax26.smiAmount2026 1000000 650001 == 0
-- O2B probe pins: end
/- O2C pin (SMI in the hours adapter): RD 126/2026 art. 3 «sin que en ningún caso pueda considerarse una cuantía anual
inferior a 17 094 euros». Pay 4.715,81 €: 4000 × 471.581 / 1.709.400 = 1.103,5006 -> half up 1.104 hundredths of an hour
(with 17.095 € it would be 1.103,44 -> 1.103). -/
-- provenance: statute (RD 126/2026 art. 3; model adapter min(40, max(1, 40 × pay / SMI)))
#guard ESTax26.ssEstimatedHoursWeeklyY ESTax26.yp2026 471581 == 1104
