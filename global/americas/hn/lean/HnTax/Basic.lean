import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Honduras 2025: Impuesto Sobre la Renta of a resident individual (Decreto-Ley 25 de 1963)

Sources (read 2026-11-20, sar.gob.hn "Impuesto Sobre Renta (ISR)" document list):
* Acuerdo SAR-07-2025 (La Gaceta No. 36,735, 9 January 2025), PRIMERO: "Ajustar la escala de tasas progresivas para
  el pago del Impuesto Sobre la Renta para las personas naturales, a partir del ejercicio fiscal 2025, en un 3.88 %":
  TABLA PROGRESIVA 2025 "Exentos L 0.01 - L 217,493.16; 15% L 217,493.17 - L 331,638.50; 20% L 331,638.51 -
  L 771,252.38; 25% L 771,252.39 en adelante" (page image read at 110 dpi).
* SAR "Texto consolidado Decreto-Ley numero 25 Ley del Impuesto sobre la Renta hasta el Acuerdo SAR-07-2025"
  (PDF of 2025-02-05): art. 22 b) (the same table; "sera ajustada automaticamente de forma anual ... (IPC)"),
  art. 13 a) (deduction "hasta de CUARENTA MIL LEMPIRAS (L.40,000.00) por gastos educativos y por honorarios ...
  sin necesidad de presentar comprobante alguno"; "mayores de sesenta y cinco (65) anos ... OCHENTA MIL LEMPIRAS").

Unit: the individual. The tax is computed in centavos (the table is printed to the centavo) and rounded half-up to the
lempira.
-/

namespace HnTax
open TaxKernel

/-- Acuerdo SAR-07-2025 / LISR art. 22 b): marginal bands in centavos ("Desde" of each taxed band less one centavo). -/
def tabla2025 : Schedule := Schedule.ofList [(0, 0), (21749316, 1500), (33163850, 2000), (77125238, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem tabla2025_valid : TaxKernel.Schedule.wf tabla2025 = true := by decide
/-- LISR art. 13 a): L 40,000 without receipts; L 80,000 for persons over 65. -/
def art13Deduction : Int := 40000
def art13DeductionOver65 : Int := 80000

structure Person where
  base : Int
  tax : Int
  deriving Repr

/- National Decreto 199-2006 arts. 3 and 30(14), La Gaceta 31,361 (21 July 2007):
   "gozarán de un crédito adicional de TREINTA MIL LEMPIRAS (Lps.30,000.00)
   por la compra de medicamentos, materiales médicos, prótesis".
   Fixed deductible allowance: SAR withholding workbooks 2025 AB12 and 2026 AC12,
   "Monto deducible otorgado por Ley por concepto de gastos médicos", grant it
   from age 60 without a purchase-amount input. Art. 3 also covers institutionally
   recognized retirees of any age. hnAdultBenefit1/2 declares that exception, or
   false declares exclusion from the national/resident beneficiary class.
   Official SAR decree URL: https://www.sar.gob.hn/download/decreto-199-2006-no-31361-del-21-de-julio-de-2007-contentivo-de-la-ley-integral-de-proteccion-al-adulto-mayor-y-jubilados/
   Held decree SHA256 45b0d3c3f59b8a827c5149d73a69a146ceff83faa29fda5273aa2c75a1a3d966.
   Annual SAR publication/version URLs and hashes: owners/HN/FIXES.md. -/
def adultMedicalDeduction (age : Nat) (beneficiary : Option Bool := none) : Int :=
  if beneficiary.getD (decide (age >= 60)) then 30000 else 0

def person (wage se rent : Int) (age : Nat) (pensionPaid : Int := 0)
    (adultBeneficiary : Option Bool := none) : Person :=
  let gross := pos wage + pos se + pos rent
  let ded := (if age >= 65 then art13DeductionOver65 else art13Deduction) +
    adultMedicalDeduction age adultBeneficiary -- LISR art. 13(a); SAR 2025 AB12 / 2026 AB12, AC12.
  let base := pos (gross - ded - pos pensionPaid)
  { base, tax := divR .halfUp (tabla2025.ticks (base * 100)) (BP * 100) }


/-! Employee contributions: explicit covered-worker inputs, income year 2025 only.
Official La Gaceta 36,545, 28 May 2024, Decreto 48-2024 art. 1:
"dos puntos cinco por ciento (2.5%) para el trabajador" (IVM);
art. 2 table for 2025: EM and IVM "L. 11,903.13" monthly.
https://www.tsc.gob.hn/web/leyes/Decreto-48-2024.pdf
SHA256 5987d5fcf811c6289af360fba733c37cc1bbc7e20b631a0e90e3bc331fd6444a.
Official Reglamento de Aplicacion art. 28: "El trabajador asegurado aportará una cotización personal equivalente al 2.5 % de su salario" (EM).
https://www.tsc.gob.hn/web/leyes/Reglamento_de_Apliaci%C3%B3n_de_Ley_IHSS.pdf
SHA256 ee3073396c5341b0338d98bb45584756879a0a7afaa47d24d9af37bd6c09cf6b.
Decreto 47-2024 art. 16 (RAP art. 43): "uno punto cinco por ciento (1.5%) del salario
mensual ordinario"; "La retención se hará sobre el monto que exceda el techo" (IVM).
https://www.tsc.gob.hn/web/leyes/Decreto-47-2024.pdf
SHA256 ca771eac5452548420b1d2fbca6427119cc6da0ec34e0a71415da272c3a25ffc.
Conditions: Reglamento arts. 4-5 generally cover wage workers, so an unmarked wage
defaults to IHSS coverage. Reglamento arts. 6-8 exclusions or another uncovered class
are declared by hnIHSSMember1/2 = false. RAP membership and public-scheme exclusions
are declared separately by hnRAPMember1/2; RAP does not default from wages alone.
Wages mean ordinary salary paid evenly over twelve months; extra-month salary is not
represented. Pension income and self-employment are outside this employee base.
2026: art. 2 requires a separately published board ceiling; that announcement is unread,
so no 2025 ceiling or contribution amount is carried into the 2026 key here.
LISR art. 10(h), official SAR consolidated text through SAR-07-2025 (2025-02-05):
"Las aportaciones hechas a las correspondientes instituciones para la obtención de
estos tres (3) últimos beneficios, también serán deducibles de la renta bruta gravable
del contribuyente" (jubilaciones, pensiones y montepíos).
https://www.sar.gob.hn/download/texto-consolidado-decreto-ley-numero-25-ley-del-impuesto-sobre-la-renta/
SHA256 168f06c14e9cbeb4c7c27149667b56f28a76cc1eb11cc65986e081478180db2d.
The declared covered employee's IVM contribution is a pension payment and is deducted
from gross income in 2025. EM is excluded; RAP savings deductibility is not established
by the cited pension provision and is not deducted. In 2026 no amount is calculated
without that year's published ceiling. Resident individual scope is unchanged.
National Honduras; no sub-national contribution rate.
-/
def employeeContributionAt2025 (ihssRate : Int) (ihss rap : Bool) (annualWage : Int) : Int :=
  let monthCents := pos annualWage * 100 / 12
  let ceilingCents := 1190313
  let ihssCents := if ihss then divR .halfUp (ihssRate * min monthCents ceilingCents * 12) BP else 0
  let rapCents := if rap then divR .halfUp (150 * pos (monthCents - ceilingCents) * 12) BP else 0
  divR .halfUp (ihssCents + rapCents) 100

def employeeContribution2025 (ihss rap : Bool) (annualWage : Int) : Int :=
  employeeContributionAt2025 (250 + 250) ihss rap annualWage

def employeePension2025 (ihss : Bool) (annualWage : Int) : Int :=
  employeeContributionAt2025 250 ihss false annualWage

/- National LISR art. 10(h), SAR consolidation dated 5 Feb 2025:
   "Las aportaciones hechas a las correspondientes instituciones ... también
   serán deducibles de la renta bruta gravable del contribuyente."
   hnIVMPaid1/2 declare annual HNL amounts actually paid by that adult to the
   qualifying IVM pension institution; no sickness/maternity or RAP savings.
   Zero is an explicit payment fact. Missing fields retain the existing estimate.
   SAR withholding workbook 2026 v_12_02_2026: "Pensiones y previsión social
   (Público) anual", deducted in total deductions (AF -> AI -> AN -> AJ).
   Held source URLs, versions and SHA256 are recorded in owners/HN/FIXES.md. -/
/- National LISR art. 10(h), SAR consolidation 5 Feb 2025:
   "Las aportaciones hechas a las correspondientes instituciones ... también
   serán deducibles de la renta bruta gravable del contribuyente."
   HN maps an explicitly supplied pensionContributions household total to actual
   qualifying annual pension payments, including public/private pension institutions
   for retirement, pensions and survivors' benefits; sickness/maternity and RAP
   savings are outside this input. The canonical contract permits country mappings
   and equal household shares (cmp/shared/CONTRACT.md, lines 21-28).
   Two adults share the full total equally, with the odd unit assigned to adult 1,
   adjusted only to accommodate known hnIVMPaid1/2 public-pension subtotals.
   Known public payments form a lower bound when an aggregate conflicts with them.
   An absent aggregate retains the covered-worker estimate (2025 only); explicit
   zero declares no qualifying actual payment and leaves employeeSocial liability on.
   Official annual SAR 2025 AD11/AE11 and 2026 AF11/AG11 label "Pensiones y previsión
   social (Público) anual" / "(Privado) anual"; total deductions reduce taxable income.
   Source URLs, versions, hashes and input conditions: owners/HN/FIXES.md. -/
def pensionPaidInput (c : HouseholdLine) (i : Nat) (fallback : Int) : Int :=
  match c.int? "pensionContributions" with
  | none => pos ((c.int? (if i = 0 then "hnIVMPaid1" else "hnIVMPaid2")).getD fallback)
  | some total =>
    -- LISR art. 10(h), "aportaciones ... jubilaciones, pensiones y montepíos":
    -- SAR 2025 AD/AE and 2026 AF/AG sum public and private actual payments.
    let public1 := pos ((c.int? "hnIVMPaid1").getD 0)
    if c.adults.length == 2 then
      let public2 := pos ((c.int? "hnIVMPaid2").getD 0)
      let paid := max (pos total) (public1 + public2)
      let first := max public1 (min (paid - public2) (half1 paid))
      if i = 0 then first else paid - first
    else max (pos total) public1

/-- The IVM subtotal is separate from the qualifying public/private total. -/
def pensionIvmDetail (c : HouseholdLine) (paid : List Int) :=
  if (c.int? "pensionContributions").isNone || sumInts paid == 0 then
    [Out.d "ivmPensionDeduction" (sumInts paid)]
  else if (List.range c.adults.length).all
      (fun i => (c.int? (if i = 0 then "hnIVMPaid1" else "hnIVMPaid2")).isSome) then
    [Out.d "ivmPensionDeduction" (sumInts ((List.range c.adults.length).map
      (fun i => pos ((c.int? (if i = 0 then "hnIVMPaid1" else "hnIVMPaid2")).getD 0))))]
  else []

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let pensionPaid := (c.adults.zip (List.range n)).map fun (a, i) =>
    pensionPaidInput c i (if c.year = 2025 then employeePension2025
      ((c.bool? (if i = 0 then "hnIHSSMember1" else "hnIHSSMember2")).getD true) a.wages else 0)
  /- Decreto 59-2020 arts. 1-2, La Gaceta 35,273 (4 June 2020): "renta bruta
     hasta de TRESCIENTOS CINCUENTA MIL LEMPIRAS (L. 350,000.00)" for a
     taxpayer in the tax year turning 65; separately taxed interest and
     capital gains excluded. Above the limit, art. 13(a)'s "OCHENTA MIL
     LEMPIRAS (L 80,000.00)" deduction applies at 65. Official SAR URL
     and held SHA256 are in owners/HN/FIXES.md. National 2025 rule. -/
  let ps := ((((c.adults.zip (List.range n)).zip (sh c.rentalIncome)).zip (sh c.dividends)).zip pensionPaid).map fun ((((a, i), r), d), p) =>
    let benefit := c.bool? (if i = 0 then "hnAdultBenefit1" else "hnAdultBenefit2")
    let prior := person a.wages a.selfEmployment r a.age p benefit
    /- SAR LISR, consolidated through Acuerdo SAR 07-2025, art. 10(h):
       “No forman parte de la Renta Bruta ... jubilaciones, pensiones y montepíos.”
       Pension receipts therefore do not enter the L350,000 gross-income test.
       Official SAR consolidated PDF dated 5 Feb 2025, SHA256
       168f06c14e9cbeb4c7c27149667b56f28a76cc1eb11cc65986e081478180db2d. -/
    let gross := pos a.wages + pos a.selfEmployment + pos r + pos d
    if c.year == 2025 && a.age >= 65 && gross <= 350000 then { prior with tax := 0 }
    else prior
  let contributions := if c.year = 2025 then sumInts ((c.adults.zip (List.range n)).map fun (a, i) =>
    employeeContribution2025
      ((c.bool? (if i = 0 then "hnIHSSMember1" else "hnIHSSMember2")).getD true)
      ((c.bool? (if i = 0 then "hnRAPMember1" else "hnRAPMember2")).getD false) a.wages) else 0
  /- Decreto199-2006 art.30(14), La Gaceta31361, 21July2007: "por la compra de medicamentos, materiales médicos, prótesis".
     Official SAR held PDF SHA25645b0d3c3f59b8a827c5149d73a69a146ceff83faa29fda5273aa2c75a1a3d966; URL in owners/HN/FIXES.md.
     Fixed2025/2026 amount confirmed by annual SAR workbooks; full amendment chain unread. -/
  let unsup :=
    [(if c.year == 2025 then "employee contributions: 2025 wage workers default to IHSS coverage; hnIHSSMember1/2 = false declares a statutory exclusion, hnRAPMember1/2 declares RAP membership; pensionContributions declares actual qualifying annual household pension payments shared equally; hnIVMPaid1/2 identify known public subtotals within the full pension total; absence retains the covered-worker estimate; RAP savings PIT deductibility unread" else "employee contributions: 2026 IHSS board ceiling and current RAP rate unread; employeeSocial not calculated; the 2025 ceiling is not carried forward"),
     "the 13th and 14th month salaries are taxed with the rest of the wage (their exemptions, Codigo del Trabajo / LISR art. 10, not modelled)",
     "Decreto 199-2006 arts. 3, 30(14): resident adults aged 60+ receive the published fixed medical allowance; hnAdultBenefit1/2 declare beneficiary exceptions including recognized retirees; detailed purchase discounts not modelled"] ++
    (if c.interest != 0 || c.dividends != 0 || c.capitalGains != 0 then ["interest, dividends and capital gains: final withholding regimes (10 %) not read; ignored"] else []) ++
    (if c.rentalIncome != 0 then ["rent: taxed in the global base; the cedular tax on residential rent (Codigo 106) not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: gross taxed; art. 13 b) expenses not modelled"] else []) ++
    (if c.year != 2025 && c.adults.any (·.pension != 0) then ["pensions: 2026 amendment chain unread"] else [])
  Out.make c "HN" "HNL" (sumInts (ps.map (·.tax)))
    (employeeSocial := contributions)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.base))), Out.d "ihssRapEmployee" contributions, Out.d "pensionContributionDeduction" (sumInts pensionPaid)] ++ pensionIvmDetail c pensionPaid)
    (unsupported := unsup)

def country : Country :=
  { code := "HN", name := "Honduras (Impuesto Sobre la Renta, personas naturales)", currency := "HNL", year := "2025",
    compute := out }

/- The exempt band ends at L 217,493.16: a wage of L 257,493 (base 217,493) pays nothing. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person 257493 0 0 40).tax == 0
/- At base L 331,638.50 the 15 % band is full: 15 % of 114,145.34 = 17,121.80 -> L 17,122. -/
#guard divR .halfUp (tabla2025.ticks 33163850) (BP * 100) == 17122

end HnTax
