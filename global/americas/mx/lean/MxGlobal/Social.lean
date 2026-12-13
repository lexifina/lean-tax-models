import MxGlobal.Place
import MxGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Mexico 2025: employer IMSS quotas (2200); retiro, cesantía y vejez and INFONAVIT listed as non-tax

Source: Ley del Seguro Social (Cámara de Diputados PDF, an archived copy 2025-06; `mx/law/LSS.pdf`), with the 2025 UMA of
the 1.x model (`MxTax.umaDaily` = 113.14 pesos, INEGI DOF 10-01-2025). Grade A.
* **art. 106 fr. I** "una cuota diaria patronal equivalente al trece punto nueve por ciento" of one daily UMA per insured,
  raised by **transitorio décimo noveno** "sesenta y cinco centésimas de punto porcentual" each 1 July 1998-2007: 20.40 %;
  **fr. II** employer "seis por ciento" on the SBC above three UMA, reduced "cuarenta y nueve centésimas de punto
  porcentual" a year 1998-2007: 1.10 %.
* **art. 107 fr. I**: prestaciones en dinero, the employer pays "el setenta por ciento" of 1 %: 0.70 %.
* **art. 25**: gastos médicos de pensionados, "al patrón pagar el uno punto cero cinco por ciento".
* **art. 147**: invalidez y vida, "los patrones ... el uno punto setenta y cinco por ciento".
* **arts. 211, 212**: guarderías y prestaciones sociales "uno por ciento", paid "íntegramente" by the employer.
* **art. 73**: riesgos de trabajo, first registration "Clase I 0.54355" (prima media; later years by the employer's own
  claims experience: flagged).
* **arts. 28-29**: daily SBC capped at 25 UMA; annual wages spread evenly over 365 days.
  INEGI releases 10/24 (9 January 2024) and 1/25 (9 January 2025): 108.57 pesos through
  31 January 2025, 113.14 from 1 February. Apply the cap and three-UMA threshold separately in each period.
* The OECD books retiro, cesantía en edad avanzada y vejez (art. 168: AFORE individual accounts) and the 5 % INFONAVIT
  contribution as non-tax compulsory payments: not charged (as in the 1.x model's `Imss.oecdSsc`).

**P7 triage pass (2026-11-21): 3000 Impuesto sobre Nóminas (Ciudad de México).** Código Fiscal de la Ciudad de México
(lexifina/mexico-mexico-city-law `codigo/2009/codigo-fiscal`, consolidation to G.O. 19-12-2025, file commit e3f10cd189eb):
* **art. 156**: "Se encuentran obligadas al pago del Impuesto sobre Nóminas, las personas físicas y morales que, en la
  Ciudad de México, realicen erogaciones en dinero o en especie por concepto de remuneración al trabajo personal
  subordinado" (I sueldos y salarios ... V gratificaciones y aguinaldos ...).
* **art. 158** (reformado, G.O. 27 de diciembre de 2024): "se determinará, aplicando la tasa del 4% sobre el monto total de
  las erogaciones realizadas por concepto de remuneraciones al trabajo personal subordinado". The article was not changed
  by the reform of G.O. 19-12-2025, so 4 % applies to all of 2025 (3 % until 2024).
* **art. 157**: exclusions (SAR, INFONAVIT and IMSS contributions, pensions, profit sharing, workers with a disability,
  household workers ...): the canon's wages carry none of them except household workers (not an input).
Households: the adult's employer is taken as located in the Ciudad de México (the model's reference location) and bears
4 % of the wage; companies: 4 % of the payroll in CDMX, assumed when company.region is unstated. OECD heading 3000 (Guide §47; OECD MX table: "Payroll tax").
-/

namespace MxGlobal.Social
open TaxKernel TaxKernel.Global AmerCommon MxGlobal

/-- 2025 UMA, centavos a day (1.x model). -/
def uma : Int := MxTax.umaDaily

/-- January 2025 UMA, centavos a day (INEGI release 10/24). -/
def umaJan : Int := 10857

/-- LSS art. 107 I: employer 70 % of the 1 % cash-benefit quota, per 10,000,000. -/
def rateDinero : Int := 70000
/-- LSS art. 25: employer 1.05 % for pensioners' benefits in kind, per 10,000,000. -/
def ratePensionados : Int := 105000
/-- LSS art. 147: employer 1.75 % for invalidez y vida, per 10,000,000. -/
def rateInvalidez : Int := 175000
/-- LSS art. 211: guarderías 1 %, per 10,000,000. -/
def rateGuarderias : Int := 100000
/-- LSS art. 73: prima media of risk classes I to V (0.54355 ... 7.58875 %), per 10,000,000. -/
def riskClassRates : List Int := [54355, 113065, 259840, 465325, 758875]
/-- Employer rates on the SBC, per 10,000,000: dinero 0.70, pensionados 1.05, invalidez 1.75, guarderías 1.00,
riesgos de trabajo class I 0.54355 (%). -/
def rateSbc : Int := rateDinero + ratePensionados + rateInvalidez + rateGuarderias + riskClassRates.headD 54355

def employerImssDaily (pay dailyDivisor rate januaryUma laterUma : Int) : Int :=
  let period (days umaDaily : Int) : Int :=
    let base := min pay (25 * umaDaily * dailyDivisor)
    let excess := pos (base - 3 * umaDaily * dailyDivisor)
    days * (2040000 * umaDaily * dailyDivisor + 110000 * excess + rate * base)
  divR .down (period 31 januaryUma + period 334 laterUma) (dailyDivisor * 1000000000)

/-- Employer IMSS in pesos for uniform daily wages over 2025. The January and February-December
caps and excess thresholds apply to their own daily bases (LSS arts.28,29,106; INEGI1/25).
Integer arithmetic retains fractions until the existing final whole-peso downward rounding. -/
def employerImssRate (w rate : Int) : Int :=
  if w ≤ 0 then 0 else employerImssDaily (w * 100) 365 rate umaJan uma

/-- Employer quotas with the class I first-registration reference rate. -/
def employerImss (w : Int) : Int := employerImssRate w rateSbc

/-- LSS arts.72/73, official Camara de Diputados held consolidation:
https://www.diputados.gob.mx/LeyesBiblio/pdf/LSS.pdf
mxInitialRiskClass1-5 explicitly declares the statutory first-registration or
activity-change assessment, not a subsequent experience-rated contribution.
Absent facts retain the existing classI reference assumption. -/
def initialRiskRate (g : CanonGlobal) : Int :=
  if g.year != 2025 && g.year != 2026 then 54355 else
  match (g.raw.getObjValAs? Nat "mxInitialRiskClass").toOption.getD 0 with
  | 2 => riskClassRates.getD 1 54355
  | 3 => riskClassRates.getD 2 54355
  | 4 => riskClassRates.getD 3 54355
  | 5 => riskClassRates.getD 4 54355
  | _ => riskClassRates.headD 54355

def employerImssFor (g : CanonGlobal) (w : Int) : Int :=
  employerImssRate w (rateSbc - 54355 + initialRiskRate g)

/-- `mxImssMonthlyFullYearCdmx` declares ordinary, continuous insurance at one CDMX employer
with fixed monthly cash pay and no pension or assimilated remuneration. LSS art. 29(II):
«se dividirá la remuneración correspondiente entre siete, quince o treinta respectivamente».
LSS art. 28: «como límite inferior el salario mínimo general del área geográfica respectiva».
The CONASAMI general daily minimum for CDMX is MXN 278.80 from 1 January 2025 and 315.04
from 1 January 2026. Declare any already integrated uniform in-kind addition in annual pesos
using `mxImssEquitySbcPesos` (arts. 27 and 30). Only employer quotas are computed here. -/
def declaredMonthlyImssCdmx (year : Int) (adult : Lean.Json) : Bool :=
  (year == 2025 || year == 2026) && TaxKernel.K.«mxImssMonthlyFullYearCdmx».bool adult &&
    TaxKernel.K.«pension».int adult == 0 && !TaxKernel.K.«mxAsimilado».bool adult

def householdEmployerImss (g : CanonGlobal) (ordinary : Int → Int)
    (dailyMinimum januaryUma laterUma : Int) (statute : String) : List Charge :=
  let rawAdults := TaxKernel.K.«adults».arr g.household.raw
  g.household.adults.zipIdx.filterMap fun (adult, idx) =>
    let raw := (rawAdults[idx]?).getD Lean.Json.null
    let declared := declaredMonthlyImssCdmx g.year raw
    let equity := if declared then pos (TaxKernel.K.«mxImssEquitySbcPesos».int raw) else 0
    -- 2 Dec 2026: LSS art. 12 fr. I insures those who work under LFT arts. 20-21
    -- (subordinated work); pay asimilado a salarios (LISR art. 94 fr. II-VI) is not such work: no cuotas patronales.
    if (adult.wages ≤ 0 && equity == 0) || TaxKernel.K.«mxAsimilado».bool raw then none else
    let rate := rateSbc - 54355 + initialRiskRate g
    let (base, due) :=
      if declared then
        let dailyDivisor := 360 * 365
        let dailyPay := pos adult.wages * 100 * 365 + equity * 100 * 360
        let dailyBase := max (dailyMinimum * dailyDivisor) dailyPay
        (divR .down (dailyBase * 365) (dailyDivisor * 100),
         employerImssDaily dailyBase dailyDivisor rate januaryUma laterUma)
      else
        -- LSS art. 28: «como límite inferior el salario mínimo general del área geográfica respectiva»
        -- (CONASAMI general daily minimum: MXN 278.80 for 2025, MXN 315.04 for 2026).
        let dailyBaseOrd := max (dailyMinimum * 365) (pos adult.wages * 100)
        if dailyBaseOrd == pos adult.wages * 100 then
          (adult.wages, ordinary adult.wages)
        else
          (divR .down dailyBaseOrd 100,
           employerImssDaily dailyBaseOrd 365 rate januaryUma laterUma)
    some (charge .sscEmployer "IMSS cuotas patronales" base id (fun _ => due)
      (event := s!"adult {idx + 1}") (level := .social) (bearer := .employer)
      (statute := statute ++ (if declared then "; LSS arts. 27–30: declared monthly CDMX employment"
        else "; LSS art. 28: salario mínimo general como límite inferior")))

/-- LSS arts. 28, 29(III), 37 and 106(I)–(II), transitory XIX: «Por cada asegurado se pagará
mensualmente una cuota diaria patronal». For one ordinarily insured worker in Ciudad de México,
the company may declare actual chargeable days (including any owed through the notice of baja)
in `mxImssCoverage.{januaryDays,februaryDecemberDays}` and the uniform, already integrated
`dailySbcCentavos`. The CDMX general minima are «Zona del Salario Mínimo General» MXN 278.80
from 1 January 2025 and MXN 315.04 from 1 January 2026 (CONASAMI tables). A higher applicable
occupational minimum and correct wage integration must already be reflected in the declared SBC. -/
def companyImssOnInsuredDays (g : CanonGlobal) (dailyMinimum januaryUma laterUma : Int) : Option Int := do
  if g.entity != .company || MxGlobal.MxPlace.ofText g.company.region != MxGlobal.MxPlace.cdmx || g.company.employees != 1 then none else
  let company ← (g.raw.getObjVal? TaxKernel.K.«company».name).toOption
  let coverage ← (company.getObjVal? TaxKernel.K.«mxImssCoverage».name).toOption
  let januaryDays ← (coverage.getObjValAs? Int "januaryDays").toOption
  let laterDays ← (coverage.getObjValAs? Int "februaryDecemberDays").toOption
  let dailySbc ← (coverage.getObjValAs? Int "dailySbcCentavos").toOption
  let days := januaryDays + laterDays
  if januaryDays < 0 || januaryDays > 31 || laterDays < 0 || laterDays > 334 || days ≤ 0 ||
      dailySbc < dailyMinimum || g.company.payroll < divR .down (days * dailyMinimum) 100 then none else
  let rate := rateSbc - 54355 + initialRiskRate g
  let period (coveredDays umaDaily : Int) : Int :=
    let base := min dailySbc (25 * umaDaily)
    coveredDays * (2040000 * umaDaily + 110000 * pos (base - 3 * umaDaily) + rate * base)
  some (divR .down (period januaryDays januaryUma + period laterDays laterUma) 1000000000)

def hasCompanyImssCoverage (g : CanonGlobal) : Bool :=
  g.entity == .company && ((g.raw.getObjValD TaxKernel.K.«company».name).getObjVal? TaxKernel.K.«mxImssCoverage».name).isOk

def companyImssCoverageNotes (g : CanonGlobal) (amount : Option Int) : List String :=
  when (hasCompanyImssCoverage g && amount.isNone)
    "IMSS mxImssCoverage outside scope or invalid: annual estimate retained. Requires one CDMX employee, valid insured days and uniform integrated daily SBC at or above the applicable minimum."

def sscF : Family :=
  { name := "2200 IMSS employer quotas", covers := [.sscEmployer],
    run := fun _ g _ =>
      if g.entity == .company then
        let actual := companyImssOnInsuredDays g 27880 umaJan uma
        [charge .sscEmployer "IMSS cuotas patronales" g.company.payroll id
          (fun _ => actual.getD (payrollAmount (employerImssFor g) g.company))
          (event := "payroll") (level := .social) (bearer := .entity)
          (statute := "LSS arts. 25, 73, 106 (transitorio 19o), 107, 147, 211" ++
            (if actual.isSome then "; arts. 28, 29, 37: declared days subject to employer quotas" else ""))]
      else
        householdEmployerImss g (employerImssFor g) 27880 umaJan uma
          "LSS arts. 25, 73, 106 (transitorio 19o: 20.40 % of UMA + 1.10 % above 3 UMA), 107, 147, 211" }

/-- Código Fiscal CDMX art. 158 (G.O. 27-12-2024): "la tasa del 4% sobre el monto total de las erogaciones". -/
def isn : PayrollTax := { name := "Impuesto sobre Nóminas (Ciudad de México)", rateBp := 400 }

/-- Código Fiscal CDMX art. 156, SCJN consolidations from 01-01-2025 and 09-10-2026:
"las personas físicas y morales que, en la Ciudad de México, realicen erogaciones".
The existing company.region states the single local-tax jurisdiction. A stated
different place cannot receive the CDMX tariff. See owners/MX/PAYROLL_LAW_READ.md. -/
def isnOutside (g : CanonGlobal) : Bool :=
  g.entity == .company && MxGlobal.MxPlace.ofText g.company.region != MxGlobal.MxPlace.unstated && MxGlobal.MxPlace.ofText g.company.region != MxGlobal.MxPlace.cdmx

/-- Código Fiscal CDMX arts. 156–158 (SCJN 01-01-2025 and 09-10-2026):
`adults[].mxCdmxTaxableEquityOutlay` is the employer's actual taxable in-kind
expenditure in pesos for subordinated work in CDMX, net of art. 157 exclusions
and not already included in wages. The federal option spread does not establish
that expenditure. Only this payroll family uses the adjusted wages. -/
def isnAdultPayroll (c : HouseholdLine) : List Adult :=
  let rawAdults := TaxKernel.K.«adults».arr c.raw
  c.adults.zipIdx.map fun (adult, idx) =>
    let raw := (rawAdults[idx]?).getD Lean.Json.null
    let outlay := max 0 (TaxKernel.K.«mxCdmxTaxableEquityOutlay».int raw)
    -- 2 Dec 2026: Código Fiscal CDMX art. 156 taxes "remuneración al trabajo personal
    -- subordinado"; pay asimilado a salarios (`mxAsimilado`) is not subordinated work: outside the payroll tax.
    if TaxKernel.K.«mxAsimilado».bool raw then { adult with wages := 0 } else
    { adult with wages := max 0 adult.wages + outlay }

def isnF : Family :=
  let f := payrollFamily "3000 Impuesto sobre Nóminas (Ciudad de México)" isn
    "Código Fiscal de la Ciudad de México arts. 156, 158 (G.O. 27-12-2024): 4 % of the remuneration for subordinated work" (level := .state)
  { f with run := fun a g p =>
    if isnOutside g then []
    else if g.entity == .company then f.run a g p
    else f.run a { g with household := { g.household with adults := isnAdultPayroll g.household } } p }

def isnScopeNotes (g : CanonGlobal) : List String :=
  if g.entity != .company || g.company.payroll ≤ 0 then [] else
  if isnOutside g then
    ["ISN (CDMX), company region " ++ g.company.region ++ ": no CDMX charge (Código Fiscal art. 156); other states' payroll taxes not modelled"]
  else
    ["ISN (CDMX): " ++ (if MxGlobal.MxPlace.ofText g.company.region == MxGlobal.MxPlace.unstated then "company payroll assumed located in CDMX because company.region is unstated; " else "company.region CDMX interpreted as payroll jurisdiction; ") ++
      "multiple work locations and art. 157 exclusions not inputs; payroll treated as taxable remuneration"]

def families : List Family := [sscF, isnF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let actual := companyImssOnInsuredDays g 27880 umaJan uma
  when (g.household.adults.any (·.wages > 0) || g.entity == .company)
    ("IMSS employer quotas: mxInitialRiskClass1-5 declares first registration or activity change (LSS72/73); otherwise classI reference0.54355%. Subsequent experience assessment remains uncomputed; " ++
      (if actual.isSome then "declared insured days and integrated daily SBC" else "uniform daily wage over365days;31days atUMA108.57 and334days atUMA113.14 with daily caps and thresholds") ++
      "; employer payment of the worker's quota at the minimum wage (art. 36) not added; retiro, cesantía y vejez (art. 168) and INFONAVIT 5 % are non-tax compulsory payments (OECD): not charged")
  ++ companyImssCoverageNotes g actual
  ++ when (g.household.adults.any (·.wages > 0)) "ISN (Código Fiscal CDMX art. 158, 4 %): the adult's employer taken as located in the Ciudad de México; art. 157 exclusions not inputs"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard uma == 11314
-- 120,000 pesos crosses three January UMA but remains below three February UMA.
#guard employerImss 120000 == 14448
-- 2,000,000 pesos: daily SBC capped at25UMA in both periods.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard employerImss 2000000 == 70245
#guard employerImss 0 == 0
#guard isn.amount 120000 == 4800
#guard isn.amount 0 == 0

end MxGlobal.Social

-- B8 statute tests: begin
/- B8 (wrong-number detection): LSS art. 73 (law/lss-art073_gl_20260116.txt: "Prima media En por cientos Clase I 0.54355
Clase II 1.13065 Clase III 2.59840 Clase IV 4.65325 Clase V 7.58875"), the initial risk premium of a company in its
first year in a class, 2026 (per 100,000): classes 1-5 and the class I default. -/
-- provenance: statute (LSS art. 73, law/lss-art073_gl_20260116.txt)
#guard [1, 2, 3, 4, 5, 0].map (fun (k : Nat) => MxGlobal.Social.initialRiskRate { id := "c", year := 2026, entity := .company, household := { id := "c" }, raw := Lean.Json.mkObj [("mxInitialRiskClass", Lean.toJson k)] }) == [54355, 113065, 259840, 465325, 758875, 54355]
-- B8 statute tests: end
