import KzGlobal.Y2026.SinglePayment
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Kazakhstan 2026: OSMS employer health contribution for simplified-regime micro and small businesses
(OSMS Law art. 27(1), (1-1), (2-1), (2-2), (3); Tax Code 2025 art. 820(2), art. 821, art. 822(1))

## Official Primary Sources (tax year 2026, in force 1 January 2026)
* **Law of the Republic of Kazakhstan of 16 November 2015 No. 405-V "On Compulsory Social Health Insurance" (OSMS Law)**,
  as amended effective 1 January 2026 by Law No. 206-VIII of 14 July 2025 and Law No. 215-VIII of 18 July 2025:
  - Russian official text: `https://adilet.zan.kz/rus/docs/Z1500000405`, held copy
    `global/owners/KZ/law/OSMS_Z1500000405_ADILET_20260101.html.gz`
    (version date 2026-01-01; decompressed SHA-256
    `f30cd70c95114c05bc7784a4fe5a268e49c4b6abef2a72655d68be488821dbe5`).
  - Kazakh official text: `https://adilet.zan.kz/kaz/docs/Z1500000405`
    (version date 2026-01-01; SHA-256
    `1d5a68e4ea4c0e8503af14c49f914c1b0ce3acbe09ad07b959e1889ea9e49139`).
* **Law of the Republic of Kazakhstan of 18 July 2025 No. 215-VIII ZRK** ("On Amendments and Additions to Certain
  Legislative Acts of the Republic of Kazakhstan on Taxation Issues", effective 1 January 2026 per art. 2),
  art. 1 item 23 subpara. 3) amending art. 27 of OSMS Law No. 405-V:
  - Russian official text: `https://adilet.zan.kz/rus/docs/Z2500000215`
    (SHA-256 `e5dc5c32e20e87acd886fd6baf8ac18b23edea79c052be6d6cf059c4b3b9f372`).
  - Kazakh official text: `https://adilet.zan.kz/kaz/docs/Z2500000215`
    (SHA-256 `fa65929a2dcba49681cab8aa90daabe21deeb08a602e335ca1ceeab0ac86936c`).
* **Tax Code of the Republic of Kazakhstan of 18 July 2025 No. 214-VIII** (in force 1 January 2026):
  - Russian official text: `https://adilet.zan.kz/rus/docs/K2500000214`, held copy
    `global/y2026/workB/fetch/kz/tc2025.html.txt`
    (SHA-256 `7a85ba7bf16d47cc5c27d44cb4e6644671e3c0bcea3a2ecb8a9a6b3d0474a117`).
* **Law of the Republic of Kazakhstan of 8 December 2025 No. 239-VIII "On the Republican Budget for 2026-2028"**, art. 7:
  - Russian official text: `https://adilet.zan.kz/rus/docs/Z2500000239`, held copy
    `global/y2026/workB/fetch/kz/budget2026.html.txt`
    (SHA-256 `b908348730d8dbab186b6b93197038ce9bb0664a4b012ef1b9399d7f5805e6bd`):
    `"минимальный размер заработной платы – 85 000 тенге"` (2026 MZP = 85,000 KZT).

## Statutory Provisions (tax year 2026)
* **OSMS Law art. 27(1)**:
  - RU: `"с 1 января 2022 года – 3 процентов от объекта исчисления отчислений."`
  - KZ: `"2022 жылғы 1 қаңтардан бастап – аударымдарды есептеу объектісінің 3 пайызы мөлшерінде белгіленеді."`
* **OSMS Law art. 27(1-1)** (employer OSMS share within the single payment):
  - RU: `"Для плательщиков единого платежа размер отчислений от ставки единого платежа, установленной пунктом 1 статьи 822 Налогового кодекса Республики Казахстан, составляет с: ... 1 января 2026 года – 12,1 процента;"`
  - KZ: `"2026 жылғы 1 қаңтардан бастап – 12,1 пайызды;"`
  - Combined with Tax Code art. 822(1) (`"с 1 января 2026 года – 24,8 процента"`), the employer OSMS share is
    12.1 % of the 24.8 % single payment (effectively 3.0008 % of eligible employee income).
* **OSMS Law art. 27(2-1)** (amended by Law 215-VIII art. 1(23)(3), effective 1 January 2026):
  - RU: `"2-1. Объектом исчисления отчислений являются расходы работодателя, являющегося субъектом микропредпринимательства и малого предпринимательства, применяющим специальные налоговые режимы, указанные в пункте 2 статьи 820 Налогового кодекса Республики Казахстан, выплачиваемые в виде дохода работнику, предусмотренного статьей 426 Налогового кодекса Республики Казахстан."`
  - KZ: `"2-1. Қазақстан Республикасы Салық кодексінің 802-бабының 2-тармағында көрсетілген, арнаулы салық режимдерін қолданатын, микрокәсіпкерлік және шағын кәсіпкерлік субъектісі болып табылатын, жұмыс берушінің жұмыскерге Қазақстан Республикасы Салық кодексінің 426-бабында көзделген кіріс түрінде төлейтін шығыстары аударымдарды есептеу объектісі болып табылады."`
  - **Cross-reference discrepancy between official texts**: the Kazakh text of Law 215-VIII art. 1(23)(3) cites
    Tax Code art. 802(2) (excess profit tax loss carryforward for subsoil-use contracts, which specifies no special
    tax regimes) instead of Tax Code art. 820(2) (special tax regimes of chapters 78 and 79). All other OSMS Law
    provisions amended by the same act (arts. 14(1), 14(2)(2-1), 28(5-1), 29) cite art. 820 in both languages.
* **OSMS Law art. 27(2-2)** (2026 monthly per-employee ceiling):
  - RU: `"Ежемесячный доход, принимаемый для исчисления отчислений, должен исчисляться по сумме всех видов начисленных доходов работника и не должен превышать 40-кратный минимальный размер заработной платы, установленный на соответствующий финансовый год законом о республиканском бюджете."`
  - 2026 ceiling: `40 * 85,000 = 3,400,000 KZT/month` (`40,800,000 KZT/year` over 12 months).
* **OSMS Law art. 27(3)** (employer exemptions):
  - Exempt for employees in art. 26(1)(1, 5, 7, 11, 12, 13) (children; persons on maternity/childcare leave to
    age 3; pension recipients and WWII veterans; mothers with Altyn/Kumis Alqa, Mother-Heroine or Maternal Glory
    I-II; persons with disabilities; full-time students), military personnel (except reservists called for combat
    training), special state organ staff, law enforcement staff, and civil protection staff.
* **Tax Code 2025 art. 820(2)**:
  - Special tax regimes referenced: Chapter 78 (simplified declaration, `"упрощенная декларация"`, arts. 722-727)
    and Chapter 79 (peasant/farm households, `"крестьянских или фермерских хозяйств"`, arts. 728-733).
  - Tax Code art. 821 excludes non-resident employee income from the single-payment object (`"за исключением доходов работников-нерезидентов"`).

## Condition Matrix
1. Tax year 2026 in force (1 Jan 2026; MZP = 85,000 KZT) — **modelled** (wired only in `Y2026.Model`).
2. Employer is a micro or small business (`микропредпринимательства и малого предпринимательства`, art. 27(2-1)) —
   **input flag** (`kzBusinessSize` / `businessSize`: `"micro"` or `"small"` qualify; `"medium"` and `"large"` are
   excluded from art. 27(2-1)).
3. Employer applies a special tax regime in TC art. 820(2) (Ch. 78 simplified declaration or Ch. 79 peasant/farm) —
   **input flag** (`osmsSimplified`, `kzOsmsSimplified`, or `kzTaxRegime` / `taxRegime`).
4. Authentic-text cross-reference reading (Russian art. 820(2) vs literal Kazakh art. 802(2)) —
   **input flag** (`strictCitation` / `kzKazakhTextReading`, default `false` = substantive art. 820(2)).
5. Employee income under TC art. 426 (`company.payroll` or per-employee `osmsEmployees`) — **modelled**.
6. Monthly per-employee cap of 40 MZP (3,400,000 KZT/month, art. 27(2-2)) — **modelled** when employee count or
   per-employee array is provided; noted in `unsupported` when aggregate payroll exceeds 40,800,000 KZT with
   `employees == 0`.
7. Employer exemptions under art. 27(3) (pensioners, students, disabled, maternity leave, military, etc.) —
   **input flag** (`exemptEmployees` or per-employee `exempt` / `exemptReason`).
8. Single-payment employer OSMS share (12.1 % of 24.8 %, art. 27(1-1)) vs standalone 3 % (art. 27(1)) —
   **input flag** (`osmsPaymentMode` / `paymentMode`: `"standard"` default, or `"singlePaymentShare"`).
9. Non-resident employee exclusion from single payment (TC art. 821) — **input flag** (`nonResident` per employee in
   `singlePaymentShare` mode).
10. Non-duplication with `SinglePayment.family` and `Social.fam26` — **modelled** (silent when either already
    charges OSMS on the same company payroll).
11. Art. 29(4) non-taxable income exclusions (compensation payments, etc.) — **not modelled** (input payroll is
    assumed to represent art. 426 / art. 29 taxable employee income).

## Inputs (all optional; read under `company` when `entity == company`, with top-level fallback)
Family is completely silent when none of the trigger keys are present.
* Trigger keys (any one activates the family):
  - `osmsSimplified` (Bool or Object holding nested options below)
  - `kzOsmsSimplified` (Bool)
  - `kzTaxRegime` / `taxRegime` (String: `"simplified"`, `"simplifiedDeclaration"`, `"ch78"`, `"chapter78"`,
    `"peasantFarm"`, `"ch79"`, `"chapter79"`, `"snr"`; non-qualifying values also handled when `osmsSimplified` is set)
  - `osmsEmployees` (Array of `{annualIncome | monthlyIncome | wages, months, exempt, exemptReason, nonResident}`)
* Option keys (inside `osmsSimplified` object, `company`, or top-level JSON):
  - `kzBusinessSize` / `businessSize` (String, default `"small"`: `"micro"`, `"small"`, `"medium"`, `"large"`)
  - `osmsPaymentMode` / `paymentMode` (String, default `"standard"`: `"standard"` = 3 %, `"singlePaymentShare"` = 12.1 % of 24.8 %)
  - `strictCitation` / `kzKazakhTextReading` (Bool, default `false`: `true` applies literal Kazakh art. 802(2) reading -> 0 KZT)
  - `employees` / `osmsEmployeesCount` (Nat, fallback to `company.employees`)
  - `exemptEmployees` / `osmsExemptEmployees` (Nat, default `0`)
  - `months` / `osmsMonths` (Nat, default `12`, clamped to `1..12`)
  - `osmsPayroll` (Int, fallback to `company.payroll`)
-/

namespace KzGlobal.Y2026.Req60Osms820
open TaxKernel TaxKernel.Global

/-- Budget Law 2026-2028 (No. 239-VIII) art. 7: minimum monthly wage (MZP) = 85,000 KZT. -/
def mzp26 : Int := 85000

/-- OSMS Law art. 27(2-2): monthly per-employee cap = 40 * MZP = 3,400,000 KZT/month. -/
def monthlyCap26 : Int := 40 * mzp26

/-- Annual per-employee cap for 12 months = 40,800,000 KZT. -/
def annualCap26 : Int := 12 * monthlyCap26

/-- OSMS Law art. 27(1): standard employer contribution rate = 3 % (300 bp). -/
def standardRateBp : Int := 300

/-- Tax Code 2025 art. 822(1): 2026 single-payment rate = 24.8 % (248 / 1000). -/
def singlePayRatePermille : Int := 248

/-- OSMS Law art. 27(1-1): 2026 employer OSMS share of single-payment rate = 12.1 % (121 / 1000). -/
def singlePayOsmsSharePermille : Int := 121

def cj (g : CanonGlobal) : Lean.Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Lean.Json.mkObj []

def scopeJson (g : CanonGlobal) : Lean.Json :=
  if g.entity == .company then cj g else g.raw

def has (j : Lean.Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok _ => true
  | .error _ => false

def nestedObj? (j : Lean.Json) (k : String) : Option Lean.Json :=
  match j.getObjVal? k with
  | .ok v =>
    match v with
    | .obj _ => some v
    | _ => none
  | .error _ => none

/-- Returns the `osmsSimplified` nested object if provided either in `scopeJson` or top-level `g.raw`. -/
def cfgObj (g : CanonGlobal) : Lean.Json :=
  match nestedObj? (scopeJson g) "osmsSimplified" with
  | some o => o
  | none =>
    match nestedObj? g.raw "osmsSimplified" with
    | some o => o
    | none => Lean.Json.mkObj []

/-- Look up a key across cfgObj -> scopeJson -> g.raw. -/
def getVal? (g : CanonGlobal) (keys : List String) : Option Lean.Json :=
  let srcs := [cfgObj g, scopeJson g, g.raw]
  let rec goSrc : List Lean.Json → Option Lean.Json
    | [] => none
    | s :: ss =>
      let rec goKey : List String → Option Lean.Json
        | [] => goSrc ss
        | k :: ks =>
          match s.getObjVal? k with
          | .ok v => some v
          | .error _ => goKey ks
      goKey keys
  goSrc srcs

def getBoolOpt (g : CanonGlobal) (keys : List String) (d : Bool := false) : Bool :=
  match getVal? g keys with
  | some (.bool b) => b
  | _ => d

def getStrOpt (g : CanonGlobal) (keys : List String) (d : String := "") : String :=
  match getVal? g keys with
  | some (.str s) => s
  | _ => d

def getIntOpt (g : CanonGlobal) (keys : List String) (d : Int := 0) : Int :=
  match getVal? g keys with
  | some j =>
    match j.getInt? with
    | .ok n => n
    | .error _ =>
      match j.getNum? with
      | .ok n =>
        if n.exponent == 0 then n.mantissa else d
      | .error _ => d
  | none => d

def getNatOpt (g : CanonGlobal) (keys : List String) (d : Nat := 0) : Nat :=
  let v := getIntOpt g keys (Int.ofNat d)
  if v < 0 then 0 else v.toNat

/-- Special tax regime classification under Tax Code 2025 art. 820(2). -/
inductive TaxRegime where
  | ch78Simplified   -- Chapter 78 (arts. 722-727): simplified declaration
  | ch79PeasantFarm  -- Chapter 79 (arts. 728-733): peasant / farm households
  | nonQualifying    -- general regime, ch. 77 self-employed, or other non-art.-820(2) regime
  deriving BEq, DecidableEq, Repr

/-- Enterprise size under OSMS Law art. 27(2-1) ("микропредпринимательства и малого предпринимательства"). -/
inductive BusinessSize where
  | micro
  | small
  | medium
  | large
  | unknown
  deriving BEq, DecidableEq, Repr

/-- Employer OSMS calculation mode under OSMS Law art. 27(1) vs art. 27(1-1). -/
inductive PaymentMode where
  | standard            -- art. 27(1): 3 % of capped eligible payroll
  | singlePaymentShare  -- art. 27(1-1) & TC art. 822(1): 12.1 % of the 24.8 % single payment
  deriving BEq, DecidableEq, Repr

/-- Per-employee record when `osmsEmployees` array is supplied. -/
structure EmpRecord where
  annualIncome : Int
  months       : Nat := 12
  exempt       : Bool := false
  exemptReason : String := ""
  nonResident  : Bool := false
  deriving Repr

/-- Parsed input state for the simplified-regime OSMS employer contribution. -/
structure OsmsSpec where
  regime          : TaxRegime
  regimeRaw       : String
  size            : BusinessSize
  sizeRaw         : String
  mode            : PaymentMode
  strictCitation  : Bool
  payroll         : Int
  employees       : Nat
  exemptEmployees : Nat
  months          : Nat
  empList         : List EmpRecord
  deriving Repr

def parseRegime (s : String) : TaxRegime :=
  match s.toLower with
  | "" | "simplified" | "simplifieddeclaration" | "ch78" | "chapter78" | "snr" | "snr78" | "упрощенка" => .ch78Simplified
  | "peasantfarm" | "peasant" | "farm" | "ch79" | "chapter79" | "kfh" | "кфх" => .ch79PeasantFarm
  | _ => .nonQualifying

def isQualifyingRegimeStr (s : String) : Bool :=
  match s.toLower with
  | "simplified" | "simplifieddeclaration" | "ch78" | "chapter78" | "snr" | "snr78" | "упрощенка"
  | "peasantfarm" | "peasant" | "farm" | "ch79" | "chapter79" | "kfh" | "кфх" => true
  | _ => false

def parseBusinessSize (s : String) : BusinessSize :=
  match s.toLower with
  | "micro" | "микро" => .micro
  | "" | "small" | "малый" | "малое" => .small
  | "medium" | "средний" | "среднее" => .medium
  | "large" | "крупный" | "крупное" => .large
  | _ => .unknown

def parsePaymentMode (s : String) : PaymentMode :=
  match s.toLower with
  | "singlepaymentshare" | "singlepayment" | "ep" | "single" => .singlePaymentShare
  | _ => .standard

/-- Recognized art. 27(3) employer exemption reasons (cross-referencing art. 26(1)(1,5,7,11,12,13)). -/
def isExemptReason (r : String) : Bool :=
  match r.toLower with
  | "child" | "maternityleave" | "childcareleave" | "pensioner" | "pensionrecipient"
  | "wwiiveteran" | "multichildmother" | "altynalqa" | "kumisalqa" | "disabled" | "disability"
  | "fulltimestudent" | "student" | "military" | "specialstate" | "lawenforcement" | "civilprotection" => true
  | _ => false

def parseEmpRecord (j : Lean.Json) : EmpRecord :=
  let monthsRaw :=
    match j.getObjVal? TaxKernel.K.«months».name with
    | .ok m =>
      match m.getInt? with
      | .ok n => if n <= 0 then 1 else if n > 12 then 12 else n.toNat
      | .error _ => 12
    | .error _ => 12
  let annual :=
    match j.getObjVal? TaxKernel.K.«annualIncome».name with
    | .ok v => (v.getInt?.toOption).getD 0
    | .error _ =>
      match j.getObjVal? TaxKernel.K.«wages».name with
      | .ok v => (v.getInt?.toOption).getD 0
      | .error _ =>
        match j.getObjVal? TaxKernel.K.«monthlyIncome».name with
        | .ok v => Int.ofNat monthsRaw * (v.getInt?.toOption).getD 0
        | .error _ => 0
  let reason := TaxKernel.K.«exemptReason».str j ""
  let exFlag := TaxKernel.K.«exempt».bool j false || isExemptReason reason
  let nonRes := TaxKernel.K.«nonResident».bool j false
  { annualIncome := pos annual, months := monthsRaw, exempt := exFlag,
    exemptReason := reason, nonResident := nonRes }

def parseEmpList (g : CanonGlobal) : List EmpRecord :=
  match getVal? g ["osmsEmployees"] with
  | some (.arr arr) => arr.toList.map parseEmpRecord
  | _ => []

/-- True iff the input explicitly invokes the simplified-regime OSMS rule. -/
def triggered (g : CanonGlobal) : Bool :=
  let flagBool :=
    match getVal? g ["osmsSimplified"] with
    | some (.bool true) => true
    | some (.obj _) => true
    | _ => false
  let altBool := getBoolOpt g ["kzOsmsSimplified"] false
  let flagInList := g.company.flags.contains "osmsSimplified" || g.company.flags.contains "kzOsmsSimplified"
  let regimeStr := getStrOpt g ["kzTaxRegime", "taxRegime"] ""
  let hasRegime := isQualifyingRegimeStr regimeStr
  let hasEmps :=
    match getVal? g ["osmsEmployees"] with
    | some (.arr arr) => !arr.isEmpty
    | _ => false
  flagBool || altBool || flagInList || hasRegime || hasEmps

/-- True when another 2026 family already computes OSMS employer contributions on this payroll. -/
def alreadyCoveredByOtherFamily (g : CanonGlobal) : Bool :=
  SinglePayment.on g ||
    (g.entity == .company && (KzGlobal.Social.fullYearCompanyMonthlyWage? g).isSome)

def parseSpec (g : CanonGlobal) : OsmsSpec :=
  let regimeRaw := getStrOpt g ["kzTaxRegime", "taxRegime"] "simplified"
  let sizeRaw := getStrOpt g ["kzBusinessSize", "businessSize"] "small"
  let modeRaw := getStrOpt g ["osmsPaymentMode", "paymentMode"] "standard"
  let strict := getBoolOpt g ["strictCitation", "kzKazakhTextReading"] false ||
                g.company.flags.contains "strictCitation" ||
                g.company.flags.contains "kzKazakhTextReading"
  let empList := parseEmpList g
  let empCountFromJson := getNatOpt g ["osmsEmployeesCount", "employees"] 0
  let employees := if empCountFromJson > 0 then empCountFromJson else g.company.employees
  let exemptEmp := getNatOpt g ["osmsExemptEmployees", "exemptEmployees"] 0
  let monthsRaw := getNatOpt g ["osmsMonths", "months"] 12
  let months := if monthsRaw == 0 then 12 else min monthsRaw 12
  let payrollJson := getIntOpt g ["osmsPayroll", "payroll"] 0
  let payroll :=
    if g.entity == .company && g.company.payroll > 0 then g.company.payroll
    else if payrollJson > 0 then payrollJson
    else 0
  { regime := parseRegime regimeRaw,
    regimeRaw := regimeRaw,
    size := parseBusinessSize sizeRaw,
    sizeRaw := sizeRaw,
    mode := parsePaymentMode modeRaw,
    strictCitation := strict,
    payroll := pos payroll,
    employees := employees,
    exemptEmployees := exemptEmp,
    months := months,
    empList := empList }

/-- Gross eligible payroll (before 40-MZP cap) and capped taxable base under OSMS Law art. 27(2-1), (2-2), (3). -/
def computeBase (spec : OsmsSpec) : Int × Int × Bool :=
  -- returns (grossIncome, cappedBase, capUnverifiedWarning)
  if !spec.empList.isEmpty then
    let gross := spec.empList.foldl (fun acc e => acc + pos e.annualIncome) 0
    let capped := spec.empList.foldl (fun acc e =>
      let excludedNonRes := spec.mode == .singlePaymentShare && e.nonResident
      if e.exempt || excludedNonRes then acc
      else acc + min (pos e.annualIncome) (Int.ofNat e.months * monthlyCap26)) 0
    (gross, capped, false)
  else
    let gross := pos spec.payroll
    if spec.employees > 0 then
      let nonExempt := spec.employees - min spec.exemptEmployees spec.employees
      if nonExempt == 0 then
        (gross, 0, false)
      else
        let eligibleGross :=
          if spec.exemptEmployees == 0 then gross
          else (gross * Int.ofNat nonExempt) / Int.ofNat spec.employees
        let capTotal := Int.ofNat nonExempt * Int.ofNat spec.months * monthlyCap26
        (gross, min eligibleGross capTotal, false)
    else
      let singleCap := Int.ofNat spec.months * monthlyCap26
      (gross, gross, gross > singleCap)

/-- Compute OSMS employer contribution due (KZT) from capped eligible base and payment mode. -/
def computeDueFromBase (mode : PaymentMode) (base : Int) : Int :=
  let b := pos base
  match mode with
  | .standard => divR .down (standardRateBp * b) BP
  | .singlePaymentShare =>
    let spTotal := divR .halfUp (singlePayRatePermille * b) 1000
    divR .halfUp (singlePayOsmsSharePermille * spTotal) 1000

def regimeEligible (r : TaxRegime) : Bool :=
  r == .ch78Simplified || r == .ch79PeasantFarm

def sizeEligible (s : BusinessSize) : Bool :=
  s == .micro || s == .small

def evalSpec (spec : OsmsSpec) : Int × Int × Int × Bool :=
  -- returns (gross, base, due, capUnverified)
  let (gross, rawBase, capWarn) := computeBase spec
  if !regimeEligible spec.regime || !sizeEligible spec.size then
    (gross, 0, 0, false)
  else if spec.strictCitation then
    -- Literal Kazakh text of Law 215-VIII art. 1(23)(3) cites TC art. 802(2) (excess profit tax loss carryforward),
    -- which defines no special tax regimes -> art. 27(2-1) object is empty (0 KZT).
    (gross, 0, 0, false)
  else
    (gross, rawBase, computeDueFromBase spec.mode rawBase, capWarn)

def osmsCharges (g : CanonGlobal) : List Charge :=
  if !triggered g || alreadyCoveredByOtherFamily g then []
  else
    let spec := parseSpec g
    let (gross, base, _, _) := evalSpec spec
    if gross <= 0 then []
    else
      let ev := if g.entity == .company then "company payroll" else "employer payroll"
      if !regimeEligible spec.regime || !sizeEligible spec.size then
        []
      else if spec.strictCitation then
        [flatCharge .sscEmployer
          "ОСМС отчисления работодателей СНР (ст. 27 п. 2-1, буквальное чтение каз. текста ст. 802 п. 2)"
          0 (event := ev) (level := .social) (bearer := .employer)
          (statute := "Закон об ОСМС ст. 27 п. 2-1 в ред. Закона № 215-VIII от 18.07.2025 ст. 1 п. 23 подп. 3) (каз. текст: ст. 802 п. 2 НК РК 2025 — перенос убытков по налогу на сверхприбыль, СНР не указаны)")
          (base := 0)]
      else
        match spec.mode with
        | .standard =>
          [charge .sscEmployer
            "ОСМС отчисления работодателей СНР (3 %, ст. 27 п. 1, п. 2-1)"
            gross (fun _ => base) (fun b => computeDueFromBase .standard b)
            (event := ev) (level := .social) (bearer := .employer)
            (statute := "Закон об ОСМС (№ 405-V) ст. 27 п. 1 (3 %), п. 2-1 (СНР по НК РК ст. 820 п. 2, рус. текст), п. 2-2 (потолок 40 МЗП = 3 400 000 тг/мес), п. 3; Закон № 215-VIII ст. 1 п. 23 подп. 3); Закон о респ. бюджете № 239-VIII ст. 7 (МЗП 85 000 тг)")]
        | .singlePaymentShare =>
          [charge .sscEmployer
            "ОСМС отчисления работодателей в составе единого платежа (12,1 % от 24,8 %, ст. 27 п. 1-1, п. 2-1)"
            gross (fun _ => base) (fun b => computeDueFromBase .singlePaymentShare b)
            (event := ev) (level := .social) (bearer := .employer)
            (statute := "Закон об ОСМС (№ 405-V) ст. 27 п. 1-1 (12,1 % с 01.01.2026), п. 2-1 (НК РК ст. 820 п. 2), п. 2-2 (40 МЗП/мес); НК РК 2025 ст. 820 п. 2, ст. 821, ст. 822 п. 1 (24,8 % с 01.01.2026)")]

def family : Family :=
  { name := "2200 ОСМС отчисления работодателей СНР (ст. 27 п. 2-1 / НК ст. 820 п. 2, 2026)",
    covers := [],
    run := fun _ g _ => osmsCharges g }

def unsupported (g : CanonGlobal) : List String :=
  if !triggered g then []
  else if SinglePayment.on g then
    ["2200 ОСМС СНР (ст. 27 п. 2-1): omitted because kzSinglePayment is active and SinglePayment already charges the combined 92.7 % social-payment share including OSMS (no double counting)"]
  else if g.entity == .company && (KzGlobal.Social.fullYearCompanyMonthlyWage? g).isSome then
    ["2200 ОСМС СНР (ст. 27 п. 2-1): omitted because Social.fam26 already charges 3 % employer OSMS on this company profile (no double counting)"]
  else
    let spec := parseSpec g
    let (gross, _, _, capWarn) := evalSpec spec
    let sizeNote :=
      if !sizeEligible spec.size then
        [s!"2200 ОСМС СНР (ст. 27 п. 2-1): not applied for businessSize={spec.sizeRaw}; art. 27(2-1) applies only to micro and small businesses (микропредпринимательства и малого предпринимательства)"]
      else []
    let regimeNote :=
      if !regimeEligible spec.regime then
        [s!"2200 ОСМС СНР (ст. 27 п. 2-1): not applied for taxRegime={spec.regimeRaw}; Tax Code art. 820(2) covers Chapter 78 (simplified declaration) and Chapter 79 (peasant/farm) special tax regimes"]
      else []
    let citationNote :=
      if regimeEligible spec.regime && sizeEligible spec.size && gross > 0 then
        if spec.strictCitation then
          ["2200 ОСМС СНР (ст. 27 п. 2-1): strictCitation=true applied; Kazakh official text of Law 215-VIII art. 1(23)(3) cites Tax Code art. 802(2) (excess profit tax loss carryforward) instead of art. 820(2), leaving no special tax regime specified (0 KZT)"]
        else
          ["2200 ОСМС СНР (ст. 27 п. 2-1): applied under Russian official text (Tax Code art. 820(2), chapters 78-79 special tax regimes); Kazakh text of Law 215-VIII art. 1(23)(3) transposes the article digits to art. 802(2)"]
      else []
    let capNote :=
      if capWarn then
        ["2200 ОСМС СНР (ст. 27 п. 2-2): payroll exceeds single-employee 40-MZP annual ceiling (40,800,000 KZT) with employees=0; per-employee cap requires employees count or osmsEmployees array"]
      else []
    sizeNote ++ regimeNote ++ citationNote ++ capNote

/-! ## Hand-checked statute guards (tax year 2026, MZP = 85,000 KZT) -/

private def mkTestCo (payroll : Int) (employees : Nat := 0) (extraCo : List (String × Lean.Json) := []) : CanonGlobal :=
  let coObj := Lean.Json.mkObj ([("payroll", Lean.Json.num payroll), ("employees", Lean.Json.num employees)] ++ extraCo)
  { id := "KZ_osms820_test", year := 2026, entity := .company,
    household := { id := "KZ_osms820_test", year := 2026 },
    company := { payroll := payroll, employees := employees },
    raw := Lean.Json.mkObj [("company", coObj)] }

-- 1. Bare example without trigger keys: completely silent (zero impact on existing rows)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTestCo 36000000 10) []).isEmpty
#guard (unsupported (mkTestCo 36000000 10)).isEmpty

-- 2. 10-employee simplified-regime SME, payroll 36,000,000 KZT -> 3 % = 1,080,000 KZT (~$2,077/yr)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTestCo 36000000 10 [("osmsSimplified", Lean.Json.bool true)]) []).map (·.due) == [1080000]
-- Also works with employees = 0 when payroll <= 40,800,000 KZT (cap cannot bind)
#guard (family.run [] (mkTestCo 36000000 0 [("osmsSimplified", Lean.Json.bool true)]) []).map (·.due) == [1080000]
-- Also triggered by kzTaxRegime = "simplified" or "ch79"
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTestCo 36000000 10 [("kzTaxRegime", Lean.Json.str "simplified")]) []).map (·.due) == [1080000]
#guard (family.run [] (mkTestCo 36000000 10 [("kzTaxRegime", Lean.Json.str "ch79")]) []).map (·.due) == [1080000]

-- 3. Literal Kazakh text reading (strictCitation=true -> art. 802(2) EPT loss carryforward -> 0 KZT)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTestCo 36000000 10 [("osmsSimplified", Lean.Json.bool true), ("strictCitation", Lean.Json.bool true)]) []).map (·.due) == [0]

-- 4. Single-payment employer OSMS share (art. 27(1-1)): 12.1 % of 24.8 % of 36,000,000 = 12.1 % of 8,928,000 = 1,080,288 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTestCo 36000000 10 [("osmsSimplified", Lean.Json.bool true), ("osmsPaymentMode", Lean.Json.str "singlePaymentShare")]) []).map (·.due) == [1080288]

-- 5. 40-MZP monthly ceiling (art. 27(2-2)): 40 * 85,000 = 3,400,000/mo = 40,800,000/yr -> 3 % = 1,224,000 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard monthlyCap26 == 3400000
#guard annualCap26 == 40800000
#guard (family.run [] (mkTestCo 50000000 1 [("osmsSimplified", Lean.Json.bool true)]) []).map (·.due) == [1224000]

-- 6. Business size restriction (art. 27(2-1)): micro/small qualify; medium/large do not
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTestCo 36000000 10 [("osmsSimplified", Lean.Json.bool true), ("kzBusinessSize", Lean.Json.str "micro")]) []).map (·.due) == [1080000]
#guard (family.run [] (mkTestCo 36000000 10 [("osmsSimplified", Lean.Json.bool true), ("kzBusinessSize", Lean.Json.str "medium")]) []).isEmpty
#guard (family.run [] (mkTestCo 36000000 10 [("osmsSimplified", Lean.Json.bool true), ("kzBusinessSize", Lean.Json.str "large")]) []).isEmpty

-- 7. Art. 27(3) employer exemptions: 2 exempt out of 10 employees -> 8/10 of 36M = 28,800,000 -> 3 % = 864,000 KZT
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTestCo 36000000 10 [("osmsSimplified", Lean.Json.bool true), ("exemptEmployees", Lean.Json.num 2)]) []).map (·.due) == [864000]

-- 8. Per-employee array with cap, pensioner exemption, and non-resident in singlePaymentShare mode
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let emps := Lean.Json.arr #[
    Lean.Json.mkObj [("annualIncome", Lean.Json.num 50000000)],
    Lean.Json.mkObj [("annualIncome", Lean.Json.num 3600000), ("exemptReason", Lean.Json.str "pensioner")],
    Lean.Json.mkObj [("annualIncome", Lean.Json.num 3600000), ("nonResident", Lean.Json.bool true)]
  ]
  (family.run [] (mkTestCo 0 0 [("osmsEmployees", emps)]) []).map (·.due) == [1332000] &&
  (family.run [] (mkTestCo 0 0 [("osmsEmployees", emps), ("osmsPaymentMode", Lean.Json.str "singlePaymentShare")]) []).map (·.due) == [1224326]

-- 9. Non-duplication when kzSinglePayment is active
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (family.run [] (mkTestCo 36000000 10 [("osmsSimplified", Lean.Json.bool true), ("kzSinglePayment", Lean.Json.bool true)]) []).isEmpty

end KzGlobal.Y2026.Req60Osms820
