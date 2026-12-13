import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Uruguay 2025 (and 2026 1.x dispatch): IRPF (Título 7, T.O. 2023), BPS montepío, FONASA, FRL

Dual income tax: labour income on the progressive art. 48 A scale in BPC (T.O. 2023 Título 7; former T.O. 1996 art. 37 A),
mandatory annual bonus / vacation pay at the proportional upper-bracket rate (arts. 47-48), capital income at proportional
rates (art. 37; former art. 26). Official sources (held in `americas/uy/law/`):
* IMPO / DGI T.O. 2023 Título 7 (`todgi_t7_2024.html`, SHA-256 `cbeed04fc25e990b8c067b312a6d0b5b27c384c4ab84806b7409f27d08030df6`),
  arts. 37, 45, 46, 47, 48, 49, 50; Decreto 148/007 art. 57 (`impo_dec148-007_art57.html`, SHA-256 `9bdbef58297857697cef15f376159da7be4bb825f2f6b8b662520ac1ad09f71f`).
* BPC 2025 = $ 6.576 (`Decreto Nº 05/025 de 10.01.025`, vigencia `01.01.025`) and BPC 2026 = $ 6.864 (`Decreto Nº 11/026 de
  20.01.026`, vigencia `01.01.026`): DGI official BPC table (`dgi_bpc.html`, SHA-256 `823da4b416877417d9a21914865288917f304a36ad39be93a14d60ec6e08bf28`)
  and BPS Valores Históricos (`bps_valores_hist_id20_bpc.html`, SHA-256 `6500adea879454b83a4a1fd0cabaa881264d012dc8fe250fd054a79b563e5411`).
* Personal jubilatorio (montepío) 15 %: Ley 16.713 arts. 7 B-C, 181 (`impo_ley16713.html`, SHA-256 `df086c23f7a76bf013ba57ad4415a7042363851a55d267e4b81fcf256e901689`)
  and Ley 20.130 art. 22 (`impo_ley20130_art22.html`, SHA-256 `c12ee4bd06e91ab7f14bad1dc6e6a2f2937e6fcdbee85d0fbcdacfcd023b51db`),
  capped at the BPS monthly ceiling (`bps_valores_hist_id12_tope_c.html`, SHA-256 `de0e2caf51c7a0b1047cdee7a5ac34482e93e426b953c496f9eaa9f2cd38a6d0`;
  `bps_valores_hist_id36_nivel_b.html`, SHA-256 `ae6c9346ab725291e4c3c76d1a5f14b1dccb0d17cae988050cb593d10ee734d7`):
  Febrero/2025 = $ 272.564/month ($ 3.270.768/year); Febrero/2026 = $ 288.836/month ($ 3.466.032/year).
* FONASA personal rates: Ley 18.211 art. 61 (`impo_ley18211_art61.html`, SHA-256 `d3004839e5266eec1b21305ef246c962047f3bcebe39dc3a33d4260d3e553122`)
  3 % / 4,5 % / 6 %, plus 2 % dependent-spouse surcharge under Ley 18.211 art. 66 (`impo_ley18211_art66.html`,
  SHA-256 `3587a78719803177d870ec5d413827dbf01a4686d11282670ae65b271e28beaa`), Decreto 2/008 art. 20
  (`impo_dec2-008_art20.html`, SHA-256 `22693004b320c48fdd545d34d58d32437e26ebdbf30c8cd19e6680ad070822a6`) and
  Decreto 318/010 arts. 1, 8, 9 (`impo_dec318-010.html`, SHA-256 `b93a7221fa2296fc021f8e777e20c94b0b4f89c8e9a71206fbf232b4e28e93f3`).
* FRL 0,10 %: Ley 19.689 art. 17 (`law/d9/impo_ley19689_art17.html`), deductible under T.O. 2023 Título 7 art. 49 B.
* Decreto 148/007 art. 60 (redacción Decreto 199/011): monthly withholding increment (`impo_dec148-007_art60.html`,
  SHA-256 `<unset>`): when monthly wage > 10 BPC, the wage subject to social contributions is increased by 6 % for
  the IRPF scale ("la parte gravada por aportes personales a la Seguridad Social deberá incrementarse en un 6 %";
  "no se considerarán los topes de cotización"). Excludes mandatory bonus (literal B art. 47).
-/

namespace UyTax
open TaxKernel Lean

/-- Decreto 05/025 (DGI BPC table): BPC from 01.01.2025 = $ 6.576. -/
def bpc : Int := 6576
/-- Decreto 11/026 (DGI BPC table): BPC from 01.01.2026 = $ 6.864. -/
def bpc26 : Int := 6864

/-- Ley 16.713 arts. 7 C and 181; Ley 20.130 art. 22. Official BPS Valores Históricos,
https://www.bps.gub.uy/5470/valores-historicos.html, held bps_valores_hist_id12_tope_c.html,
SHA-256 de0e2caf51c7a0b1047cdee7a5ac34482e93e426b953c496f9eaa9f2cd38a6d0:
"Febrero/2024 $ 256.821,00", "Febrero/2025 $ 272.564,00", "Febrero/2026 $ 288.836,00".
The preceding February amount applies to January before each annual February adjustment. -/
def montepioMonthlyCap24 : Int := 256821
def montepioMonthlyCap : Int := 272564
def montepioAnnualCap : Int := montepioMonthlyCap24 + 11 * montepioMonthlyCap
def montepioMonthlyCap26 : Int := 288836
def montepioAnnualCap26 : Int := montepioMonthlyCap + 11 * montepioMonthlyCap26

/-- Annual regular wage is allocated equally over twelve months; cap January and February-December separately. -/
def regularJubBase (annualWage januaryCap febCap : Int) : Int :=
  let w := pos annualWage
  divR .down (min w (12 * januaryCap) + 11 * min w (12 * febCap)) 12

/-- T.O. 2023 Título 7 art. 48 A (former T.O. 1996 art. 37 A, Ley 19.438 art. 168):
"Hasta el MNIG de 84 BPC Exento; Más del MNIG y hasta 120 BPC 10%; Más de 120 BPC y hasta 180 BPC 15%;
180-360 24%; 360-600 25%; 600-900 27%; 900-1.380 31%; Más de 1.380 BPC 36%". -/
def art37AUnits : List (Int × Int) :=
  [(0, 0), (84, 1000), (120, 1500), (180, 2400), (360, 2500), (600, 2700), (900, 3100), (1380, 3600)]
def scaleA : Schedule := Schedule.ofUnits art37AUnits .halfUp 1 bpc

-- provenance: property (well-formedness of the parameter record)
theorem scaleA_valid : TaxKernel.Schedule.wf scaleA = true := by decide
def scaleA26 : Schedule := Schedule.ofUnits art37AUnits .halfUp 1 bpc26

-- provenance: property (well-formedness of the parameter record)
theorem scaleA26_valid : TaxKernel.Schedule.wf scaleA26 = true := by decide

/-- T.O. 2023 Título 7 art. 48 inc. final: proportional rate for mandatory annual bonus / vacation pay = upper bracket
reached by regular computable labour income without those items. -/
def marginalRateFor (yrBpc : Int) (regularLabour : Int) : Int :=
  ((art37AUnits.filter fun (u, _) => regularLabour > u * yrBpc).getLast?.map (·.2)).getD 0

/-- T.O. 2023 Título 7 art. 49 D: "20 BPC (veinte Bases de Prestaciones y Contribuciones) anuales por hijo". -/
def childDeductionBPC : Int := 20
/-- T.O. 2023 Título 7 art. 49 penúltimo inciso (Ley 20.124 art. 1): "la tasa del 14% ... si sus ingresos nominales
anuales son iguales o inferiores a 180 BPC ... y la tasa de 8% (ocho por ciento) para los restantes casos". -/
def deductionRateLow : Int := 1400
def deductionRateHigh : Int := 800
def deductionRateLimitBPC : Int := 180
/-- T.O. 2023 Título 7 art. 45 (former art. 34): "30% (treinta por ciento) en concepto de gastos". -/
def selfEmployedExpenseRate : Int := 3000
/-- Ley 16.713 art. 181: "la tasa de aportación personal jubilatoria (montepío) ... será del 15% (quince por ciento)". -/
def montepioRate : Int := 1500
/-- DGI, Base ficta de contribución, Enero/2025 "$ 1.744,40" and Enero/2026 "$ 1.847,96".
2025 https://www.gub.uy/direccion-general-impositiva/comunicacion/publicaciones/base-ficta-contribucion-bfc-2025
SHA-256 30801b4a68a38c5c8e03b18da13a5af2c122c29a688f2b145aa729c2807f7891;
2026 https://www.gub.uy/direccion-general-impositiva/comunicacion/publicaciones/base-ficta-contribucion-bfc-2026
SHA-256 0ec955cba968393774b859dce6135a3c5367ff145c2aa253a64302012dde2908. Amounts in cents. -/
def bfcCents (year : Nat) : Int :=
  if year == 2025 then 174440 else if year == 2026 then 184796 else 0
/-- Ley 18.211 art. 61: 6 % above 2,5 BPC/month with minor children, 4,5 % above without, 3 % at or below;
Ley 18.211 art. 66 & Decreto 318/010 arts. 1, 8, 9: +2 % when spouse/concubine has no own SNIS coverage. -/
def fonasaChildren : Int := 600
def fonasaNoChildren : Int := 450
def fonasaLow : Int := 300
def fonasaSpouse : Int := 200
/-- 2,5 BPC a month, in tenths of a BPC. -/
def fonasaLimitTenthsBPC : Int := 25
/-- Ley 19.689 art. 17: FRL 0,10 % of the wage (workers share), from 1 January 2019. -/
def frlRate : Int := 10
/-- T.O. 2023 Título 7 art. 37 B: dividends of IRAE taxpayers 7 %; "Restantes Rentas 12%". -/
def dividendRate : Int := 700
def otherCapitalRate : Int := 1200

def fonasaRateFor (yrBpc : Int) (monthlyWage : Int) (children : Bool) (depSpouse : Bool := false) : Int :=
  (if monthlyWage * 10 ≤ fonasaLimitTenthsBPC * yrBpc then fonasaLow
   else if children then fonasaChildren else fonasaNoChildren) +
  (if depSpouse then fonasaSpouse else 0)

def fonasaRate (monthlyWage : Int) (children : Bool) (depSpouse : Bool := false) : Int :=
  fonasaRateFor bpc monthlyWage children depSpouse

structure Person where
  labour : Int
  taxBefore : Int
  montepio : Int
  fonasa : Int
  frl : Int
  childDed : Int
  deductions : Int
  deductionRate : Int
  credit : Int
  irpf : Int
  deriving Repr

/-- Categoría II for one person for a given year BPC, scale and BPS jubilatorio cap. -/
def personFor (yrBpc yrJanuaryCap yrMonthlyCap : Int) (sc : Schedule) (wage se : Int) (nKids : Nat) (childShareTenths : Int)
    (useFrl : Bool := true) (depSpouse : Bool := false) (mandatoryBonus : Int := 0)
    (independentPension : Int := 0) (independentFonasa : Int := 0)
    (monthlyAdvance : Bool := true) (healthChildrenEligible : Bool := true) : Person :=
  let regWage := pos wage
  let bonus := pos mandatoryBonus
  let totWage := regWage + bonus
  let regularLabour := regWage + (pos se - divR .down (pos se * selfEmployedExpenseRate) BP)
  let labour := regularLabour + bonus
  -- Decreto 148/007 art. 60 (redacción Decreto 199/011): when monthly wage > 10 BPC (annual > 120 BPC),
  -- the amount subject to social contributions is increased by 6% for the IRPF progressive scale.
  -- "la parte gravada por aportes personales a la Seguridad Social deberá incrementarse en un 6%"
  -- "no se considerarán los topes de cotización" → full regWage (no contribution cap) as the base.
  -- mandatoryBonus excluded: "excluidos los correspondientes al literal B) del artículo 47".
  -- T.O. 2023 Título 7 arts. 45-46 (2025 and 2026): "se deducirá ... un 30% ... en concepto
  -- de gastos" for independent personal services, then "se sumarán las rentas computables"
  -- in the taxable base. The wage increment never replaces that independent income.
  -- T.O. 2023 Titulo 7 arts. 46-48, in force 2025/2026: "se sumarán las rentas
  -- computables"; art. 48: "RENTA ANUAL COMPUTABLE". The annual assessment uses
  -- actual regular income. Decreto 148/007 art. 60: "anticipos mensuales ... a
  -- cuenta de la liquidación anual"; its "6% (seis por ciento)" applies only
  -- to the monthly advance. The legacy endpoint retains that advance basis.
  -- https://www.impo.com.uy/bases/todgi-2023/7-2024 (T.O. 2023 held consolidation),
  -- SHA256 cbeed04fc25e990b8c067b312a6d0b5b27c384c4ab84806b7409f27d08030df6;
  -- https://www.impo.com.uy/bases/decretos/148-2007/60 (wording Decreto 199/011),
  -- SHA256 148d3b1bdd2a370d8acefa5565bc510997f7d30438fb0a7bc0d2b321d5690895.
  let scaleTaxBase := regularLabour +
    (if monthlyAdvance && regWage > 120 * yrBpc then divR .halfUp (regWage * 6) 100 else 0)
  let regularTax := sc.tax { mode := .halfUp, step := 1 } scaleTaxBase
  let bonusTax := if bonus > 0 then divR .halfUp (bonus * marginalRateFor yrBpc regularLabour) BP else 0
  let taxBefore := regularTax + bonusTax
  let jubBase := regularJubBase regWage yrJanuaryCap yrMonthlyCap + min bonus yrMonthlyCap
  let montepio := divR .halfUp (jubBase * montepioRate) BP
  let fonasa :=
    if totWage > 0 then divR .halfUp (totWage * fonasaRateFor yrBpc (regWage / 12) (nKids > 0 && healthChildrenEligible) depSpouse) BP else 0
  let frl := if useFrl then divR .halfUp (totWage * frlRate) BP else 0
  let childDed := divR .down (childDeductionBPC * yrBpc * (nKids : Int) * childShareTenths) 10
  -- T.O. 2023 Título 7 art. 49 A: "Los aportes jubilatorios al Banco de Previsión Social (BPS)".
  let deductions := montepio + fonasa + frl + childDed + independentPension + independentFonasa
  let rate := if regularLabour ≤ deductionRateLimitBPC * yrBpc then deductionRateLow else deductionRateHigh
  let credit := divR .halfUp (deductions * rate) BP
  { labour, taxBefore, montepio, fonasa, frl, childDed, deductions, deductionRate := rate, credit,
    irpf := pos (taxBefore - credit) }

/-- Categoría II for one person (2025 parameters); `childShareTenths` = share of art. 49 D deduction (10 = whole). -/
def person (wage se : Int) (nKids : Nat) (childShareTenths : Int) (useFrl : Bool := true)
    (depSpouse : Bool := false) (mandatoryBonus : Int := 0) : Person :=
  personFor bpc montepioMonthlyCap24 montepioMonthlyCap scaleA wage se nKids childShareTenths useFrl depSpouse mandatoryBonus

def adultBonus (raw : Json) (i : Nat) : Int :=
  match raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr as) =>
    match as[i]? with
    | some aj =>
      match aj.getObjVal? TaxKernel.K.«mandatoryBonus».name with
      | .ok (.num m) => pos m.toFloat.toUInt64.toNat
      | _ => 0
    | none => 0
  | _ => 0

-- Decreto 2/008 art. 13, original 08.01.2008, applicable in 2025 and 2026:
-- "necesariamente a cargo de sus padres biológicos o adoptivos"; both parents
-- contribute independently. The existing input states whether this adult is a parent.
-- Silent inputs retain the household's default parent relationship.
-- https://www.impo.com.uy/bases/decretos/2-2008/13, fetched 28.11.2026,
-- SHA256 49d4c13792e1b4d55fd59277535dea51efe3b1c03f812b498314e6d4137bf967.
def adultParentOfChildren (raw : Json) (i : Nat) : Bool :=
  match raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr adults) =>
    match adults[i]? with
    | some adult =>
      match adult.getObjVal? TaxKernel.K.«uyParentOfChildren».name with
      | .ok (.bool value) => value
      | _ => true
    | none => true
  | _ => true

def hasOwnSnis (a : Adult) (bonus : Int) : Bool :=
  a.wages > 0 || bonus > 0 || a.selfEmployment > 0 || a.pension > 0

-- Ley 16.713 art. 173: "(Trabajadores no dependientes que no ocupan personal)"
-- and "1ª) Once veces la Base Ficta de Contribución". Official held text
-- https://www.impo.com.uy/bases/leyes/16713-1995, SHA-256
-- df086c23f7a76bf013ba57ad4415a7042363851a55d267e4b81fcf256e901689.
-- By default an adult with positive selfEmployment and no wages or pension is modelled
-- as a full-year BPS first-category nondependent worker without staff (11 BFC/month).
-- An explicit boolean adults[i].uyBpsFirstCategoryFullYear overrides this default
-- (false for non-BPS/Caja Profesional regimes; true to opt in when also earning wages).
def adultBpsFirstCategoryFullYear (raw : Json) (a : Adult) (i : Nat) : Bool :=
  match raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr as) =>
    match as[i]? with
    | some aj =>
      match aj.getObjVal? TaxKernel.K.«uyBpsFirstCategoryFullYear».name with
      | .ok (.bool b) => b
      | _ => a.selfEmployment > 0 && a.wages == 0 && a.pension == 0
    | none => false
  | _ => a.selfEmployment > 0 && a.wages == 0 && a.pension == 0

-- Ley 16.713 arts. 155, 173 and 181: first category = 11 BFC/month;
-- "la tasa de aportación personal jubilatoria ... será del 15%" (2025 and 2026).
def independentPensionFor (year : Nat) (raw : Json) (a : Adult) (i : Nat) : Int :=
  let cents := bfcCents year
  if cents > 0 && adultBpsFirstCategoryFullYear raw a i then
    divR .halfUp (11 * 12 * cents * montepioRate) (100 * BP)
  else 0

-- Ley 18.211 art. 62, in force in 2025 and 2026: "Los trabajadores dependientes y no
-- dependientes incorporados al Seguro Nacional de Salud que se acojan al beneficio de la
-- jubilación, continuarán amparados por el mismo y realizando los aportes sobre el total
-- de haberes jubilatorios por los cuales se jubila, determinados en los artículos 61 y 66
-- de la presente ley, según corresponda a la estructura de su núcleo familiar."
-- Official https://www.impo.com.uy/bases/leyes/18211-2007/62,
-- SHA-256 e2904925f86fc0c7771ea2ae3d143db34857d44949e024fbd1116e7e50f1a304.
-- Ley 18.731 art. 1 literal E and art. 2 (in force 2025 and 2026; since 1 July 2016):
-- "A partir del 1° de julio de 2016, se incorporarán los jubilados y pensionistas que no
-- hayan quedado comprendidos en los literales anteriores" and "Los cónyuges o concubinos a
-- cargo de los jubilados y pensionistas amparados por el Seguro Nacional de Salud a que
-- refiere el artículo 1° de la presente ley, se incorporarán a dicho seguro a partir del
-- 1° de julio de 2016", excepting Ley 18.211 art. 63, Ley 16.713 art. 187, Armed Forces and
-- Police regimes. Official https://www.impo.com.uy/bases/leyes/18731-2011/1
-- (SHA-256 eaa382f847a7a409f8ba1220f3f9dcab4d4a4e109ee9d8fbe2d1851976e548e0) and /2
-- (SHA-256 f6957fa458abb96ddb1cf1acb0e6a0ebe92b5325753073f12bc3fa7cda0f8453).
-- Default is true when pension > 0; explicit adults[i].uyRetireeContinuedSnis = false
-- marks an excluded pension regime.
def adultRetireeContinuedSnis (raw : Json) (a : Adult) (i : Nat) : Bool :=
  let explicit : Option Bool :=
    match raw.getObjVal? TaxKernel.K.«adults».name with
    | .ok (.arr as) =>
      match as[i]? with
      | some aj =>
        match aj.getObjVal? TaxKernel.K.«uyRetireeContinuedSnis».name with
        | .ok (.bool b) => some b
        | _ => none
      | none => none
    | _ => none
  explicit.getD (a.pension > 0)

-- Ley 18.211 arts. 61 (A 6%, B 4,5%, C 3% around 2,5 BPC/month = 30 BPC/year), 62 and 66
-- (+2% for dependent spouse/partner), in force 2025 and 2026.
def retireeFonasaRateFor (yrBpc annualPension : Int) (hasMinorChildren depSpouse : Bool) : Int :=
  (if annualPension ≤ 30 * yrBpc then fonasaLow
   else if hasMinorChildren then fonasaChildren else fonasaNoChildren) +
  (if depSpouse then fonasaSpouse else 0)

def retireeFonasaFor (yrBpc annualPension : Int) (hasMinorChildren depSpouse : Bool) : Int :=
  let pension := pos annualPension
  if pension > 0 then
    divR .halfUp (pension * retireeFonasaRateFor yrBpc pension hasMinorChildren depSpouse) BP
  else 0

-- Ley 18.211 art. 70: "aplicando la tasa que corresponda al 70% (setenta por ciento)
-- de los ingresos mensuales gravados"; Decreto 221/011 art. 22(a) repeats the 70%
-- IRPF personal-service advance base. Art. 70 also limits the final annual payment
-- by the CPE plus 25% comparison. Official IMPO texts, fetched 2026-11-27:
-- https://www.impo.com.uy/bases/leyes/18211-2007/70,
-- SHA-256 c5bc68f3084a182c39bdc37fed7dc9489d7d30dd5a24663ab8dd1b3e413ebc3a;
-- https://www.impo.com.uy/bases/decretos/221-2011/22,
-- SHA-256 8a9bbe553cb4bd5a5829b682cfaade7fb0a7c377141fe44d5fc3926dd2243c38.
-- The flag records IRPF personal services, twelve equal monthly receipts, and no
-- art. 70 annual refund after the CPE comparison. Ley 18.211 art. 61 supplies the
-- 3%/4.5% single, childless rate at the 2.5 BPC monthly boundary (2025 and 2026).
def adultIrpfServicesNoFonasaRefund (raw : Json) (i : Nat) : Bool :=
  match raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr as) =>
    match as[i]? with
    | some aj =>
      match aj.getObjVal? TaxKernel.K.«uyIrpfPersonalServicesNoFonasaRefund».name with
      | .ok (.bool true) => true
      | _ => false
    | none => false
  | _ => false

def adultCapitalLabourUnipersonal (raw : Json) (i : Nat) : Bool :=
  match raw.getObjVal? TaxKernel.K.«adults».name with
  | .ok (.arr as) =>
    match as[i]? with
    | some aj => match aj.getObjVal? TaxKernel.K.«uyCapitalLabourUnipersonal».name with | .ok (.bool true) => true | _ => false
    | none => false
  | _ => false

def independentFonasaFor (yrBpc : Int) (receipts : Int) : Int :=
  let baseHundredths := pos receipts * 70
  let rate := if baseHundredths ≤ 30 * yrBpc * 100 then fonasaLow else fonasaNoChildren
  divR .halfUp (baseHundredths * rate) (100 * BP)

-- Ley 18.211 art. 70 and Decreto 221/011 arts. 24, 25, 41: the annual personal
-- ceiling is the beneficiary CPE "incrementados en un 25%". A percentage payment
-- at least the full CPE each month needs no minimum supplement (including the
-- "75% (setenta y cinco por ciento)" minimum in art. 24, Decreto 25/026 art. 1).
-- BPS Valores Historicos, Costo Promedio Equivalente, read 2026-11-28:
-- https://www.bps.gub.uy/bps/valoreshistoricos.jsp?idVariable=19&contentid=5479
-- "Enero/2025 $ 4.737,00", "Julio/2025 $ 4.828,00", SHA-256
-- 50e2a33eee7bfa7cbe72740158da6a4f867dbe541718b6e73fd484dc172e2c69;
-- "Enero/2026 $ 6.693,00", "Julio/2026 $ 6.858,00", SHA-256
-- 03f3ab95b5716949f16ce02f638e4db22b9b96fac1c560fa9e6360b961313cf1.
-- January-June and July-December CPE, respectively.
def serviceHealthMonthlyCpe (year : Nat) : Int × Int :=
  if year == 2025 then (4737, 4828)
  else if year == 2026 then (6693, 6858)
  else (0, 0)

-- The first component is the twelve-month total, the second the largest monthly CPE.
def serviceHealthCpe (year : Nat) : Int × Int :=
  let (firstCpe, secondCpe) := serviceHealthMonthlyCpe year
  (6 * firstCpe + 6 * secondCpe, max firstCpe secondCpe)

-- A sufficient condition for the ordinary childless service percentage payment
-- to require neither a minimum supplement nor an annual refund. Compare exact
-- fractions before peso rounding; receipts are spread equally over twelve months.
def serviceHealthNeedsNoAdjustment (year : Nat) (yrBpc receipts : Int) : Bool :=
  let (annualCpe, largestCpe) := serviceHealthCpe year
  let baseHundredths := pos receipts * 70
  let rate := if baseHundredths ≤ 30 * yrBpc * 100 then fonasaLow else fonasaNoChildren
  let numerator := baseHundredths * rate
  let denominator := 100 * BP
  annualCpe > 0 && numerator ≥ 12 * largestCpe * denominator &&
    4 * numerator ≤ 5 * annualCpe * denominator

-- Ley 18.211 art. 70, 2025/2026: annual refund ceiling is CPE plus 25%;
-- at or below 30 BPC, prior-year eligibility and coverage commencement need separate facts.
-- Here full-year ordinary activity with receipts above "30 BPC" is supported.
def serviceHealthWithinAnnualCeiling (year : Nat) (yrBpc receipts : Int) : Bool :=
  let (annualCpe, _) := serviceHealthCpe year
  let baseHundredths := pos receipts * 70
  let rate := if baseHundredths ≤ 30 * yrBpc * 100 then fonasaLow else fonasaNoChildren
  annualCpe > 0 && receipts > 30 * yrBpc &&
    4 * baseHundredths * rate ≤ 5 * annualCpe * 100 * BP

-- Ley 18.211 art. 70 (2025): "un complemento, hasta la concurrencia con el costo
-- promedio equivalente"; held impo_ley18211_art70.html, SHA-256
-- c5bc68f3084a182c39bdc37fed7dc9489d7d30dd5a24663ab8dd1b3e413ebc3a.
-- Decreto 221/011 art. 24, wording Decreto 25/026 art. 1 of 27.01.2026:
-- "75% (setenta y cinco por ciento) del Costo Promedio Equivalente";
-- "Los montos efectivamente pagados ... se imputarán a la cancelación del aporte anual".
-- https://www.impo.com.uy/bases/decretos/221-2011/24, SHA-256
-- 39a5acf92597cdf4bb5a709e179cd90142d7e1efc83ecb990c25852127e1a658.
-- BPS Tributación y recaudación 2026, p.42 footnote 6:
-- "Este valor debe considerarse a partir de enero de 2026".
-- https://www.bps.gub.uy/bps/file/24270/1/tributacion-y-recaudacion-de-contribuciones-especiales-de-seguridad-social.pdf
-- SHA-256 62701d10732d147a9fb76263edb0829fa95678760702bb0ad2fb79fd9e852dc4.
-- Sum monthly percentage/minimum payments once; the caller excludes refunds.
-- Twelve equal monthly receipts and full-year SNS coverage are assumed.
def serviceHealthWithMinimumFor (year : Nat) (yrBpc receipts : Int) : Int :=
  let (firstCpe, secondCpe) := serviceHealthMonthlyCpe year
  let minimumPercent : Int := if year == 2026 then 75 else 100
  let baseHundredths := pos receipts * 70
  let rate := if baseHundredths ≤ 30 * yrBpc * 100 then fonasaLow else fonasaNoChildren
  let annualNumerator := baseHundredths * rate
  let firstNumerator := max annualNumerator (12 * firstCpe * minimumPercent * BP)
  let secondNumerator := max annualNumerator (12 * secondCpe * minimumPercent * BP)
  divR .halfUp (6 * firstNumerator + 6 * secondNumerator) (12 * 100 * BP)

-- Ley 18.211 arts. 61, 66 and 70 (in force 2025 and 2026):
-- art. 61: "3%" (<= 2.5 BPC/mo), "4,5%" (> 2.5 BPC/mo without minor children),
-- "6%" (> 2.5 BPC/mo with minor children), held impo_ley18211_art61.html, SHA-256
-- d3004839e5266eec1b21305ef246c962047f3bcebe39dc3a33d4260d3e553122.
-- art. 66: "que tengan cónyuge o concubino a cargo, aportarán un 2% (dos por ciento) adicional",
-- held impo_ley18211_art66.html, SHA-256
-- 3587a78719803177d870ec5d413827dbf01a4686d11282670ae65b271e28beaa.
-- art. 70: 70 % of monthly receipts; "Las alícuotas referidas precedentemente se aplicarán
-- de acuerdo con lo establecido en los artículos 61 y 66"; receipts <= 30 BPC lose SNIS
-- benefits "a partir del ejercicio fiscal siguiente" (current-year full-year providers remain
-- covered and pay the monthly CPE minimum: 100 % in 2025; 75 % in 2026 under Decreto 221/011
-- art. 24, wording Decreto 25/026 art. 1). Annual refund ceiling is 125 % of annual CPE
-- times covered beneficiaries (self + dependent spouse + minor children).
def serviceHealthRate (yrBpc receipts : Int) (hasMinorChildren depSpouse : Bool) : Int :=
  let baseHundredths := pos receipts * 70
  let baseRate :=
    if baseHundredths ≤ 30 * yrBpc * 100 then fonasaLow
    else if hasMinorChildren then fonasaChildren
    else fonasaNoChildren
  baseRate + (if depSpouse then fonasaSpouse else 0)

def serviceHealthWithinAnnualCeilingForFamily (year : Nat) (yrBpc receipts : Int)
    (minorChildren : Nat) (hasMinorChildren depSpouse : Bool) : Bool :=
  let (annualCpe, _) := serviceHealthCpe year
  let baseHundredths := pos receipts * 70
  let rate := serviceHealthRate yrBpc receipts hasMinorChildren depSpouse
  let beneficiaries : Int :=
    1 + (if depSpouse then 1 else 0) + (if hasMinorChildren then (minorChildren : Int) else 0)
  annualCpe > 0 && receipts > 0 &&
    4 * baseHundredths * rate ≤ 5 * annualCpe * beneficiaries * 100 * BP

def serviceHealthWithMinimumForFamily (year : Nat) (yrBpc receipts : Int)
    (hasMinorChildren depSpouse : Bool) : Int :=
  let (firstCpe, secondCpe) := serviceHealthMonthlyCpe year
  let minimumPercent : Int := if year == 2026 then 75 else 100
  let baseHundredths := pos receipts * 70
  let rate := serviceHealthRate yrBpc receipts hasMinorChildren depSpouse
  let annualNumerator := baseHundredths * rate
  let firstNumerator := max annualNumerator (12 * firstCpe * minimumPercent * BP)
  let secondNumerator := max annualNumerator (12 * secondCpe * minimumPercent * BP)
  divR .halfUp (6 * firstNumerator + 6 * secondNumerator) (12 * 100 * BP)

-- 2 Dec 2026: Ley 18.211 art. 70 (impo.com.uy, read 2 Dec 2026): «se deberá comparar la suma del costo promedio
-- equivalente ... correspondiente al beneficiario de dicho seguro, sus hijos y su cónyuge o concubino a quienes
-- atribuya el mismo amparo, incrementada en un 25% (veinticinco por ciento), con los anticipos realizados en el
-- ejercicio. En caso que la suma de los anticipos sea superior, el excedente será devuelto a los contribuyentes».
-- Above the ceiling the year's contribution is therefore the ceiling itself, not nil.
def serviceHealthAnnualForFamily (year : Nat) (yrBpc receipts : Int)
    (minorChildren : Nat) (hasMinorChildren depSpouse : Bool) : Int :=
  let paid := serviceHealthWithMinimumForFamily year yrBpc receipts hasMinorChildren depSpouse
  if serviceHealthWithinAnnualCeilingForFamily year yrBpc receipts minorChildren hasMinorChildren depSpouse then paid else
  let (annualCpe, _) := serviceHealthCpe year
  let beneficiaries : Int :=
    1 + (if depSpouse then 1 else 0) + (if hasMinorChildren then (minorChildren : Int) else 0)
  if annualCpe ≤ 0 || receipts ≤ 0 then 0 else min paid (divR .halfUp (5 * annualCpe * beneficiaries) 4)

-- Decreto 221/011 art. 41 (27.06.2011), in force for 2025 and 2026:
-- "las sumas mensuales del costo promedio equivalente ... incrementados en un 25%";
-- "aportes personales ... en su caracter de trabajador dependiente";
-- "De surgir un excedente a favor del beneficiario, el mismo sera devuelto".
-- https://www.impo.com.uy/bases/decretos/221-2011/41, held official copy read
-- 2026-11-28, SHA-256 beba08e8492caf62add9c77424e9c98879ad9883d27b25bffbfbb84b83196ad1.
-- The year-specific BPS CPE values, original quotations, URL and hashes are above.
-- Cents retain half-peso annual ceilings; gross payroll withholding is reported separately.
def singleBeneficiaryFonasaCeilingCents (year : Nat) : Int :=
  let (annualCpe, _) := serviceHealthCpe year
  annualCpe * 125

def singleBeneficiaryFonasaRefundCents (year : Nat) (grossFonasa : Int) : Int :=
  pos (100 * grossFonasa - singleBeneficiaryFonasaCeilingCents year)

def outFor (monthlyAdvance : Bool) (c : HouseholdLine) : Out :=
  let is26 := c.year == 2026
  let yrBpc := if is26 then bpc26 else bpc
  let yrCap := if is26 then montepioMonthlyCap26 else montepioMonthlyCap
  let yrJanuaryCap := if is26 then montepioMonthlyCap else montepioMonthlyCap24
  let sc := if is26 then scaleA26 else scaleA
  let n := c.adults.length
  let kids := c.childrenUnder 18
  let share : Int := if n == 2 then 5 else 10
  -- Decreto 148/007 art. 57 (redacción Decreto 444/008):
  -- "En defecto del acuerdo opcional de los padres ... será compartida en partes iguales".
  -- An explicit parent index (0 or 1) records the optional agreement; absent it, the equal split applies.
  let childElection : Option Int :=
    match c.int? "uyChildDeductionBeneficiary" with
    | some i => if n == 2 && (i == 0 || i == 1) then some i else none
    | none => none
  let useFrl := (c.bool? "uyFrl").getD true
  let bonuses := (List.range n).map (adultBonus c.raw)
  let anyBonus := bonuses.any (· > 0)
  let depSpouseFor (idx : Nat) : Bool :=
    if c.married && n == 2 then
      let othIdx := 1 - idx
      match c.adults[othIdx]? with
      | some oth => !hasOwnSnis oth (bonuses[othIdx]?.getD 0)
      | none => false
    else false
  let healthChildrenEligibleFor (idx : Nat) : Bool :=
    -- Decreto 2/008 art. 14, wording Decreto 518/009 art. 4 (09.11.2009),
    -- applicable in 2025/2026: stepchildren qualify "exclusivamente en caso
    -- de que ambos padres biológicos o adoptivos de dichos hijos carezcan de
    -- la condición de beneficiarios - atributarios". An insured parent here
    -- therefore excludes the child rate for an explicitly non-parent adult.
    -- https://www.impo.com.uy/bases/decretos/2-2008/14, fetched 28.11.2026,
    -- SHA256 05324d717a1eb484df18af9811457a8e8ad2e07981f9d64255af71558d8164b7.
    -- Ley 18.211 art. 61 B: "4,5% ... no tienen a cargo hijos menores de 18 años";
    -- art. 61 A retains "6%" for the covered parent above 2.5 BPC/month.
    let otherCoveredParent := c.adults.zipIdx.any fun (other, otherIdx) =>
      otherIdx != idx && adultParentOfChildren c.raw otherIdx &&
        (other.wages > 0 || (bonuses[otherIdx]?.getD 0) > 0)
    adultParentOfChildren c.raw idx || !otherCoveredParent
  let ownPensions := c.adults.zipIdx.map fun (a, idx) => independentPensionFor c.year c.raw a idx
  let ownHealth := c.adults.zipIdx.map fun (a, idx) =>
    -- Ley 18.211 arts. 61, 66 and 70, current text (Ley 18.922 art. 2), 2025 and 2026:
    -- For ordinary full-year BPS first-category IRPF service providers without wages or
    -- pension, apply arts. 61 and 66 rates to 70 % of receipts with the monthly CPE minimum
    -- (100 % in 2025; 75 % in 2026 under Decreto 221/011 art. 24, wording Decreto 25/026 art. 1).
    -- Current-year full-year providers remain covered even at <= 30 BPC (loss of coverage
    -- starts in the following fiscal year); the art. 41 bound excludes annual refunds.
    let depSpouse := depSpouseFor idx
    let hasMinorChildren := kids > 0 && healthChildrenEligibleFor idx
    -- Ley 18.211 art. 71 (wording Ley 18.731 art. 15) and the BPS 2026 guide: a single-owner business combining
    -- capital and labour without staff contributes FONASA on a fixed 6.5 BPC a month at the art. 61 personal rates
    -- (3 % + 1.5 %, or + 3 % with minor children; + 2 % for a dependent spouse); 2026, adults[].uyCapitalLabourUnipersonal.
    let capLab := c.year == 2026 && adultCapitalLabourUnipersonal c.raw idx
    if capLab && adultBpsFirstCategoryFullYear c.raw a idx then
      divR .halfUp (65 * yrBpc * 12 * ((if hasMinorChildren then fonasaChildren else fonasaNoChildren) + (if depSpouse then fonasaSpouse else 0))) (10 * BP)
    else
    if a.wages == 0 && a.pension == 0 &&
        adultBpsFirstCategoryFullYear c.raw a idx &&
        (serviceHealthCpe c.year).1 > 0 && a.selfEmployment > 0 then
      serviceHealthAnnualForFamily c.year yrBpc a.selfEmployment kids hasMinorChildren depSpouse
    else if n == 1 && !c.married && kids == 0 && a.wages == 0 &&
        (a.pension == 0 || (a.pension > 0 && adultRetireeContinuedSnis c.raw a idx)) &&
        adultIrpfServicesNoFonasaRefund c.raw idx then
      independentFonasaFor yrBpc a.selfEmployment
    else 0
  let ps := c.adults.zipIdx.map fun (a, idx) =>
    let b := bonuses[idx]?.getD 0
    let depSpouse := depSpouseFor idx
    let childShare : Int :=
      match childElection with
      | some elected => if (idx : Int) == elected then 10 else 0
      | none => share
    let healthChildrenEligible := healthChildrenEligibleFor idx
    personFor yrBpc yrJanuaryCap yrCap sc a.wages a.selfEmployment kids childShare useFrl depSpouse b
      (ownPensions[idx]?.getD 0) (ownHealth[idx]?.getD 0) monthlyAdvance healthChildrenEligible
  -- Ley 18.211 arts. 61 (3% / 4,5% / 6% around 2,5 BPC monthly), 62 and 66 (+2% dependent
  -- spouse), and Ley 18.731 arts. 1-2 (in force 2025 and 2026). The annual pension represents
  -- twelve equal monthly payments; adults[i].uyRetireeContinuedSnis = false opts out for
  -- excluded regimes (Ley 18.211 art. 63, Ley 16.713 art. 187, Armed Forces, Police).
  let retireeFonasa :=
    sumInts (c.adults.zipIdx.map fun (a, idx) =>
      if adultRetireeContinuedSnis c.raw a idx && a.pension > 0 then
        let depSpouse := depSpouseFor idx
        let hasMinorChildren := kids > 0 && healthChildrenEligibleFor idx
        retireeFonasaFor yrBpc a.pension hasMinorChildren depSpouse
      else 0)
  -- Art. 41: restrict this estimate to one beneficiary and the entered employment.
  -- Full-year coverage and regular equal monthly pay follow the payroll profile.
  let singleEmployeeSettlement := n == 1 && !c.married && c.children.isEmpty && !anyBonus &&
    (c.year == 2025 || c.year == 2026) &&
    c.adults.all (fun a => a.wages > 0 && a.selfEmployment == 0 && a.pension == 0)
  let grossPayrollFonasa := sumInts (ps.map (·.fonasa))
  let settlementDetails := if singleEmployeeSettlement then
    [Out.d "fonasaAnnualSingleBeneficiaryCeilingCents" (singleBeneficiaryFonasaCeilingCents c.year),
     Out.d "fonasaAnnualRefundBeforeIrpfEstimateCents" (singleBeneficiaryFonasaRefundCents c.year grossPayrollFonasa),
     Out.d "fonasaAnnualNetContributionEstimateCents"
       (100 * grossPayrollFonasa - singleBeneficiaryFonasaRefundCents c.year grossPayrollFonasa)]
    else []
  let labourTax := sumInts (ps.map (·.irpf))
  let divTax := divR .halfUp (pos c.dividends * dividendRate) BP
  -- T.O. 2023 Título 7 art. 37 A, Ley 20.075 art. 485, in force 2025 and 2026:
  -- "En moneda nacional con tasa fija nominal A un año o menos 5,5%" for interest on deposits
  -- at an institution of financial intermediation in Uruguay. Held official text:
  -- https://www.impo.com.uy/bases/todgi-2023/7-2024 (04.04.2024),
  -- SHA-256 cbeed04fc25e990b8c067b312a6d0b5b27d08030df6b7409f27d08030df6.
  -- The input flag asserts all three conditions for the interest amount.
  let nominalShortDeposit := (c.bool? "uyDomesticBankDepositNominalUYUUpToOneYear").getD false
  let intRate := if nominalShortDeposit then 550 else otherCapitalRate
  let intTax := divR .halfUp (pos c.interest * intRate) BP
  let rentTax := divR .halfUp (pos c.rentalIncome * otherCapitalRate) BP
  -- T.O. 2023 Título 7 arts. 35 B and 37 B, 2025 and 2026: "Restantes Rentas 12 %".
  -- Art. 38 E exempts shares meeting public-subscription, domestic-listing and pro-rata conditions
  -- together, or shares listed on 30 September 2010; art. 38 I covers qualifying small transfers.
  -- The exemption facts are recorded by uyCapitalGainExempt; otherwise capitalGains is an ordinary net gain.
  let cgTax := if (c.bool? "uyCapitalGainExempt").getD false then 0
               else divR .halfUp (pos c.capitalGains * otherCapitalRate) BP
  let unsup :=
    (if singleEmployeeSettlement then
      ["FONASA annual refund estimate (Decreto 221/011 art. 41) assumes twelve months of own SNS coverage, no covered dependants and only the entered employment; employeeSocial and net retain gross payroll withholding; refund-related IRPF and payment timing are not computed"]
     else []) ++
    (if anyBonus then [] else
      ["aguinaldo (SAC) and salario vacacional taxed at a proportional rate (T.O. 2023 Titulo 7 arts. 47-48) not separated unless adults[i].mandatoryBonus is given: all wages enter the scale"]) ++
    ["montepio 15 % uses separate January and February-December BPS monthly ceilings (Ley 16.713 art. 7 C, Ley 20.130 art. 22); twelve equal monthly regular wages assumed; uneven monthly wages and voluntary above-ceiling contributions not modelled"] ++
    (if childElection.isSome then
      ["nucleo familiar elections (art. 48 B/C) not modelled"]
     else
      ["nucleo familiar elections (art. 48 B/C) not modelled; child deduction shared equally between two parents (Decreto 148/007 art. 57 default)"]) ++
    (if c.adults.any (·.pension != 0) then ["pensions: taxed by the IASS (Ley 18.314), not by the IRPF: not modelled in 1.x line"] else []) ++
    (if c.adults.any (·.pension != 0) then
      ["retiree FONASA: Ley 18.211 arts. 61, 62, 66 and Ley 18.731 arts. 1-2 applied assuming twelve equal monthly pension payments and SNIS coverage (set adults[i].uyRetireeContinuedSnis = false for excluded regimes)"]
     else []) ++
    (if c.interest != 0 && !nominalShortDeposit then ["interest: art. 37 A rates depend on currency and term (0,5 % to 12 %); 12 % (restantes rentas) applied to unspecified interest"] else []) ++
    (if c.rentalIncome != 0 then ["rent: art. 37 B 12 % on gross rent (deductible costs and the 40 BPC exemption not modelled)"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: ordinary net gain taxed at 12 % unless uyCapitalGainExempt is true under T.O. 2023 Título 7 art. 38 E or I; art. 34 loss offsets not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: art. 45 30 % expense deduction applied; BPS first-category pension contributions require adults[i].uyBpsFirstCategoryFullYear; personal-service FONASA includes the monthly minimum for each unmarried, childless, wage/pension-free first-category adult with receipts above30BPC and within the published annual CPE ceiling; twelve equal monthly receipts and full-year SNS coverage are assumed; partial-year coverage, uneven receipts and annual refunds are not modelled; other cases retain the explicit single-adult uyIrpfPersonalServicesNoFonasaRefund input and, for a positive pension, uyRetireeContinuedSnis; IRAE and other nondependent regimes are not modelled"] else [])
  Out.make c "UY" "UYU" (labourTax + cgTax)
    (surtaxes := [("IRPF_CatI_dividendos", divTax), ("IRPF_CatI_intereses", intTax), ("IRPF_CatI_arrendamientos", rentTax)])
    (employeeSocial := sumInts (ps.map fun p => p.montepio + p.fonasa + p.frl) + retireeFonasa + sumInts ownPensions + sumInts ownHealth)
    (detail := [Out.d "independentPension" (sumInts ownPensions),
                Out.d "independentFonasa" (sumInts ownHealth),
                Out.d "retireeFonasa" retireeFonasa,
                Out.d "taxableIncome" (sumInts (ps.map (·.labour))),
                Out.d "taxBeforeCredits" (sumInts (ps.map (·.taxBefore))),
                Out.d "deductionsBase" (sumInts (ps.map (·.deductions))),
                Out.d "deductionCredit" (sumInts (ps.map (·.credit))),
                Out.d "montepio" (sumInts (ps.map (·.montepio))), Out.d "fonasa" (sumInts (ps.map (·.fonasa))),
                Out.d "frl" (sumInts (ps.map (·.frl))),
                Out.d "bpc" yrBpc] ++ settlementDetails)
    (unsupported := (if monthlyAdvance then
      ["IRPF legacy endpoint retains the Decreto 148/007 art. 60 monthly advance basis; use global/2.0 for the Titulo 7 arts. 46-48 annual assessment"] else []) ++ unsup)

/-- Legacy calculation based on monthly advances (Decreto 148/007 art. 60). -/
def out : HouseholdLine → Out := outFor true

/-- Annual individual assessment (T.O. 2023 Titulo 7 arts. 46-48). -/
def annualOut : HouseholdLine → Out := outFor false

def country : Country :=
  { code := "UY", name := "Uruguay (IRPF Categorias I y II; BPS montepio, FONASA)", currency := "UYU", year := "2025",
    compute := out }

/-- The annual global model does not add the monthly advance adjustment. -/
def annualCountry : Country :=
  { code := country.code, name := country.name, currency := country.currency, year := country.year,
    compute := annualOut }

/- Art. 48 A at BPC 6.576: 84 BPC = 552.384 exempt; the next 36 BPC at 10 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard scaleA.tax { mode := .halfUp, step := 1 } (84 * bpc) == 0
#guard scaleA.tax { mode := .halfUp, step := 1 } (120 * bpc) == 23674

/- BPS 2025: January 256.821 + February-December 11 × 272.564 = 3.255.025;
Ley 16.713 art. 181 gives 15 %, rounded to UYU 488.254; below the cap unchanged. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 4000000 0 0 10).montepio == 488254
#guard (person 1000000 0 0 10).montepio == 150000

/- FONASA dependent spouse surcharge (+2 %, Ley 18.211 art. 66): 4,5 % -> 6,5 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 1000000 0 0 10 true true).fonasa == 65000

/- Mandatory bonus proportional rate (T.O. 2023 Título 7 arts. 47-49): 780.000 regular + 65.000 bonus -> 6.075 in 2025. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 780000 0 0 10 true false 65000).irpf == 6075

/- D9 review: FRL 0,10 % of 1.000.000 = 1.000; deducted at the art. 49 rate; `uyFrl := false` gives the old person. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 1000000 0 0 10).frl == 1000 ∧ (person 1000000 0 0 10 false).frl == 0
#guard (person 1000000 0 0 10).deductions == (person 1000000 0 0 10 false).deductions + 1000

-- CPE boundaries for an ordinary childless provider, before integer peso rounding.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard serviceHealthNeedsNoAdjustment 2026 bpc26 2959200
#guard independentFonasaFor bpc26 2959200 == 93215
#guard !serviceHealthNeedsNoAdjustment 2025 bpc 2959200
#guard serviceHealthNeedsNoAdjustment 2025 bpc 2000000
#guard independentFonasaFor bpc 2000000 == 63000
#guard !serviceHealthNeedsNoAdjustment 2025 bpc 1839238
#guard serviceHealthNeedsNoAdjustment 2025 bpc 1839239
#guard serviceHealthNeedsNoAdjustment 2025 bpc 2277380
#guard !serviceHealthNeedsNoAdjustment 2025 bpc 2277381
#guard !serviceHealthNeedsNoAdjustment 2026 bpc26 2612571
#guard serviceHealthNeedsNoAdjustment 2026 bpc26 2612572
#guard serviceHealthNeedsNoAdjustment 2026 bpc26 3226428
#guard !serviceHealthNeedsNoAdjustment 2026 bpc26 3226429

-- Full-year minima from the two published half-year CPE values, rounded annually.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard serviceHealthWithinAnnualCeiling 2025 bpc 332910
#guard serviceHealthWithinAnnualCeiling 2026 bpc26 804533
#guard serviceHealthWithMinimumFor 2025 bpc 332910 == 57390
#guard serviceHealthWithMinimumFor 2025 bpc 443880 == 57390
#guard serviceHealthWithMinimumFor 2026 bpc26 804533 == 60980
#guard serviceHealthWithMinimumFor 2026 bpc26 1072710 == 60980
-- Percentage contributions still govern above the minimum, in both years.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard serviceHealthWithMinimumFor 2025 bpc 2000000 == 63000
#guard serviceHealthWithMinimumFor 2026 bpc26 2959200 == 93215
#guard !serviceHealthWithinAnnualCeiling 2025 bpc (30 * bpc)
#guard !serviceHealthWithinAnnualCeiling 2025 bpc 2959200

-- Guards for Ley 18.211 arts. 61, 66, 70 family service health (2025 and 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard serviceHealthWithinAnnualCeilingForFamily 2025 bpc 191885 0 false true
#guard serviceHealthWithinAnnualCeilingForFamily 2025 bpc 1479600 0 false true
#guard serviceHealthWithMinimumForFamily 2025 bpc 191885 false true == 57390
#guard serviceHealthWithMinimumForFamily 2025 bpc 1479600 false true == 67322
#guard serviceHealthWithMinimumForFamily 2025 bpc 191885 false false == 57390
#guard serviceHealthWithMinimumForFamily 2025 bpc 1479600 false false == 57390
#guard serviceHealthWithMinimumForFamily 2026 bpc26 191885 false true == 60980
#guard serviceHealthWithMinimumForFamily 2026 bpc26 1479600 false true == 67322
#guard serviceHealthWithMinimumForFamily 2025 bpc 1479600 true false == 62143

-- Guards for Ley 18.211 arts. 61, 62, 66 & Ley 18.731 arts. 1-2 retiree FONASA (2025 and 2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard retireeFonasaFor bpc 123553 false false == 3707
#guard retireeFonasaFor bpc26 123553 false false == 3707
#guard retireeFonasaFor bpc 197280 false false == 5918
#guard retireeFonasaFor bpc 197281 false false == 8878
#guard retireeFonasaFor bpc 197281 true false == 11837
#guard retireeFonasaFor bpc 197281 false true == 12823
#guard retireeFonasaFor bpc26 205920 false false == 6178
#guard retireeFonasaFor bpc26 205921 false false == 9266
#guard retireeFonasaFor bpc26 205921 true false == 12355
#guard retireeFonasaFor bpc26 205921 false true == 13385
#guard retireeFonasaFor bpc26 123553 false true == 6178

end UyTax

-- B5 statute tests: begin (rates in basis points; expected values from the anchored rates (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (Ley 18.211 art. 61 as amended by Ley 18.731: FONASA 3 % for monthly income not over 2,5 BPC, otherwise 4,5 %, 6 % with children under 18 and + 2 % for a dependent spouse, via anchors anchor_UyTax_fonasaLimitTenthsBPC, anchor_UyTax_fonasaChildren, anchor_UyTax_fonasaSpouse): BPC taken as 100 000, monthly income 250 000 / 250 001
#guard UyTax.fonasaRateFor 100000 250000 true == 300
#guard UyTax.fonasaRateFor 100000 250001 false == 450
#guard UyTax.fonasaRateFor 100000 250001 true == 600
#guard UyTax.fonasaRateFor 100000 250001 true true == 800
#guard UyTax.fonasaRateFor 100000 250000 false true == 500
-- B5 statute tests: end

-- B6 statute tests: begin (pesos, tax year 2026: BPC $ 6.864 (Decreto 11/026), montepío caps $ 272.564 (January) / $ 288.836 (February-December), the parameters outFor passes for a 2026 line; expected values by arithmetic from the anchored values (UyTax/Anchors.lean) and the quoted provisions; not the model's output)
/- T.O. 2023 Título 7 art. 49 D: 20 BPC a year a child: 20 x 6 864 = 137 280; two children half each (art. 57 Decreto
   148/007): 20 x 6 864 x 2 x 5/10 = 137 280; three children whole: 411 840. -/
-- provenance: statute (T.O. 2023 Título 7 art. 49 D "20 BPC ... anuales por hijo", via anchors anchor_UyTax_childDeductionBPC / anchor_UyTax_bpc26)
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 1000000 0 1 10).childDed == 137280
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 1000000 0 2 5).childDed == 137280
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 1000000 0 3 10).childDed == 411840
/- Art. 49 penúltimo inciso: deductions credited at 14 % if annual income is at most 180 BPC (180 x 6 864 = 1 235 520),
   else 8 %. Wage 1 235 520, no children: montepío 15 % x 1 235 520 = 185 328 (below both caps); FONASA (Ley 18.211
   art. 61, above 2,5 BPC a month, no children) 4,5 % = 55 598,4 -> 55 598; FRL 0,10 % = 1 235,52 -> 1 236;
   deductions 242 162; credit 14 % = 33 902,68 -> 33 903.
   Wage 1 235 521: 185 328,15 -> 185 328; 55 598,45 -> 55 598; 1 235,52 -> 1 236; deductions 242 162; 8 % = 19 372,96 -> 19 373. -/
-- provenance: statute (T.O. 2023 Título 7 art. 49 (Ley 20.124 art. 1) 14 % to 180 BPC and 8 % above, via anchors anchor_UyTax_deductionRateLow / anchor_UyTax_deductionRateHigh / anchor_UyTax_deductionRateLimitBPC; Ley 16.713 art. 181 15 %, via anchor anchor_UyTax_montepioRate; Ley 18.211 art. 61 4,5 %, via anchor anchor_UyTax_fonasaNoChildren; Ley 19.689 art. 17 0,10 %)
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 1235520 0 0 10).deductionRate == 1400
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 1235520 0 0 10).credit == 33903
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 1235521 0 0 10).deductionRate == 800
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 1235521 0 0 10).credit == 19373
/- Art. 45: 30 % of independent-service income deducted for expenses: 1 000 000 -> 700 000 computable. Art. 48 A on
   700 000: exempt to 84 BPC (576 576), 10 % on 123 424 = 12 342,4 -> 12 342 (below 120 BPC = 823 680). -/
-- provenance: statute (T.O. 2023 Título 7 art. 45 "30% ... en concepto de gastos", via anchor anchor_UyTax_selfEmployedExpenseRate; art. 48 A 84 / 120 BPC, 10 %)
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 0 1000000 0 10).labour == 700000
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 0 1000000 0 10).taxBefore == 12342
/- Ley 16.713 art. 181: montepío 15 %. Wage 1 200 000 (below the caps): 180 000. Wage 4 000 000: January capped at
   12 x 272 564 = 3 270 768 a year, February-December at 12 x 288 836 = 3 466 032 a year:
   (3 270 768 + 11 x 3 466 032) / 12 = 41 397 120 / 12 = 3 449 760; 15 % = 517 464. -/
-- provenance: statute (Ley 16.713 art. 181 "será del 15%", via anchor anchor_UyTax_montepioRate; BPS caps Febrero/2025 $ 272.564, Febrero/2026 $ 288.836)
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 1200000 0 0 10).montepio == 180000
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 4000000 0 0 10).montepio == 517464
/- Art. 37 B (Categoría I): dividends of IRAE taxpayers 7 %, "Restantes Rentas 12 %". A 2026 household with no wages:
   dividends 1 000 000 -> 70 000; interest 1 000 000 (no deposit conditions given) -> 120 000; rent 1 000 000 -> 120 000;
   capital gain 1 000 000 -> 120 000 (income tax). -/
-- provenance: statute (T.O. 2023 Título 7 art. 37 B 7 % and 12 %, via anchors anchor_UyTax_dividendRate / anchor_UyTax_otherCapitalRate)
#guard (UyTax.outFor false { id := "b6", year := 2026, dividends := 1000000, interest := 1000000, rentalIncome := 1000000 }).surtaxes == [("IRPF_CatI_dividendos", 70000), ("IRPF_CatI_intereses", 120000), ("IRPF_CatI_arrendamientos", 120000)]
#guard (UyTax.outFor false { id := "b6", year := 2026, capitalGains := 1000000 }).incomeTax == 120000
-- B6 statute tests: end
-- O6C probe pins (2026; expected values by hand from the quoted provisions; BPC 2026 $ 6.864, BFC Enero/2026 $ 1.847,96, CPE Enero/2026 $ 6.693 and Julio/2026 $ 6.858 as quoted above)
/- Decreto 148/007 art. 60 (redacción Decreto 199/011): monthly advances add 6 % to the wage base when the wage exceeds
   10 BPC a month (120 BPC a year = 120 x 6 864 = 823 680). Wage 830 000 (> 823 680): base 830 000 + 49 800 = 879 800;
   art. 37 A scale: 10 % x (823 680 - 576 576) = 24 710,4; 15 % x (879 800 - 823 680) = 8 418; total 33 128,4 -> 33 128.
   Annual assessment (no 6 %): 24 710,4 + 15 % x 6 320 = 948 -> 25 658,4 -> 25 658. -/
-- provenance: statute (Decreto 148/007 art. 60 "6% (seis por ciento)", 10 BPC monthly; T.O. 2023 Título 7 art. 37 A scale)
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 830000 0 0 10 true false 0 0 0 true).taxBefore == 33128
#guard (UyTax.personFor UyTax.bpc26 UyTax.montepioMonthlyCap UyTax.montepioMonthlyCap26 UyTax.scaleA26 830000 0 0 10 true false 0 0 0 false).taxBefore == 25658
/- Ley 16.713 arts. 155, 173, 181: first category 11 BFC a month at 15 %: 11 x 1 847,96 = 20 327,56; x 12 = 243 930,72;
   15 % = 36 589,608 -> 36 590. -/
-- provenance: statute (Ley 16.713 art. 181 "será del 15%"; first category 11 BFC; DGI BFC Enero/2026 "$ 1.847,96")
#guard UyTax.independentPensionFor 2026 (Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj []])]) { selfEmployment := 1000000 } 0 == 36590
/- Ley 18.211 art. 70: 70 % of receipts; art. 61 3 % up to 2,5 BPC a month (30 BPC a year = 205 920), 4,5 % above.
   Receipts 294 171: 70 % = 205 919,70 <= 205 920 -> 3 % = 6 177,591 -> 6 178. Receipts 294 172: 205 920,40 > 205 920
   -> 4,5 % = 9 266,418 -> 9 266; with minor children 6 %. -/
-- provenance: statute (Ley 18.211 art. 70 "70%" and art. 61 "3%", "4,5%", "6%", 2,5 BPC monthly)
#guard UyTax.independentFonasaFor UyTax.bpc26 294171 == 6178
#guard UyTax.independentFonasaFor UyTax.bpc26 294172 == 9266
#guard UyTax.serviceHealthRate UyTax.bpc26 294171 false false == 300
#guard UyTax.serviceHealthRate UyTax.bpc26 294172 false false == 450
#guard UyTax.serviceHealthRate UyTax.bpc26 294172 true true == 800
/- Ley 18.211 art. 70: annual ceiling = CPE "incrementada en un 25%". 2026 CPE year 6 x 6 693 + 6 x 6 858 = 81 306;
   x 1,25 = 101 632,5 pesos = 10 163 250 cents. One beneficiary, 4,5 %: 70 % x R x 4,5 % <= 101 632,5 iff
   R <= 101 632,5 / 0,0315 = 3 226 428,57: R = 3 226 428 within, 3 226 429 above. Wage 4 000 000: FONASA 4,5 % = 180 000
   = 18 000 000 cents; refund 18 000 000 - 10 163 250 = 7 836 750; net = 10 163 250. -/
-- provenance: statute (Ley 18.211 art. 70 "incrementada en un 25% (veinticinco por ciento)"; Decreto 221/011 art. 41; BPS CPE 2026)
#guard UyTax.serviceHealthWithinAnnualCeilingForFamily 2026 UyTax.bpc26 3226428 0 false false
#guard !UyTax.serviceHealthWithinAnnualCeilingForFamily 2026 UyTax.bpc26 3226429 0 false false
#guard UyTax.singleBeneficiaryFonasaCeilingCents 2026 == 10163250
#guard UyTax.singleBeneficiaryFonasaRefundCents 2026 180000 == 7836750
#guard ((UyTax.outFor false { id := "p", year := 2026, adults := [{ wages := 4000000 }] }).detail.lookup "fonasaAnnualNetContributionEstimateCents").map (·.compress) == some "10163250"
/- Child deduction and FONASA child rate for children under 18 (T.O. 2023 Título 7 art. 49 D; Ley 18.211 art. 61).
   Wage 1 000 000, 2026, annual assessment. Tax: 24 710,4 + 15 % x 176 320 = 26 448 -> 51 158,4 -> 51 158.
   Child aged 18 (not counted): montepío 150 000 + FONASA 4,5 % 45 000 + FRL 1 000 = 196 000; 14 % = 27 440; IRPF 23 718.
   Child aged 17: 150 000 + 6 % 60 000 + 1 000 + 20 x 6 864 = 137 280 -> 348 280; 14 % = 48 759,2 -> 48 759; IRPF 2 399. -/
-- provenance: statute (art. 49 D "hijos menores de edad" 20 BPC; Ley 18.211 art. 61 "hijos menores de 18 años"; art. 49 14 %)
#guard (UyTax.outFor false { id := "p", year := 2026, adults := [{ wages := 1000000 }], children := [{ age := 18 }] }).incomeTax == 23718
#guard (UyTax.outFor false { id := "p", year := 2026, adults := [{ wages := 1000000 }], children := [{ age := 17 }] }).incomeTax == 2399
/- Ley 18.211 art. 71 (Ley 18.731 art. 15): single-owner business, fixed 6,5 BPC a month at 4,5 %: 6,5 x 6 864 = 44 616;
   x 12 = 535 392; 4,5 % = 24 092,64 -> 24 093. -/
-- provenance: statute (Ley 18.211 art. 71 ficto 6,5 BPC; art. 61 4,5 %)
#guard ((UyTax.outFor false { id := "p", year := 2026, adults := [{ selfEmployment := 1000000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("uyCapitalLabourUnipersonal", Lean.Json.bool true)]])] }).detail.lookup "independentFonasa").map (·.compress) == some "24093"
/- Decreto 148/007 art. 57: parents' agreement gives one parent the whole child deduction. Two unmarried adults, wages
   1 000 000 each, one child aged 5, election adult 0: each 150 000 + 6 % 60 000 + 1 000 = 211 000; child 137 280 to
   adult 0 only; total deductions 2 x 211 000 + 137 280 = 559 280. -/
-- provenance: statute (Decreto 148/007 art. 57; art. 49 D 20 BPC; Ley 18.211 art. 61 6 %)
#guard ((UyTax.outFor false { id := "p", year := 2026, adults := [{ wages := 1000000 }, { wages := 1000000 }], children := [{ age := 5 }], raw := Lean.Json.mkObj [("uyChildDeductionBeneficiary", Lean.Json.num 0)] }).detail.lookup "deductionsBase").map (·.compress) == some "559280"
/- T.O. 2023 Título 7 art. 37 A: "En moneda nacional con tasa fija nominal A un año o menos 5,5%": 1 000 000 -> 55 000. -/
-- provenance: statute (T.O. 2023 Título 7 art. 37 A, Ley 20.075 art. 485, 5,5 %)
#guard (UyTax.outFor false { id := "p", year := 2026, interest := 1000000, raw := Lean.Json.mkObj [("uyDomesticBankDepositNominalUYUUpToOneYear", Lean.Json.bool true)] }).surtaxes.lookup "IRPF_CatI_intereses" == some 55000
