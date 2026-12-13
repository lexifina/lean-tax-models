import HnGlobal.Model
import TaxKernel.WellFormed

/-! # Honduras 2026: Impuesto Sobre la Renta of a resident individual (builder 5, errata reviewer L5 hn pit)

Written for fiscal year 2026 from the 1.x model `HnTax` (vendored, not edited), reusing `HnTax.art13Deduction`,
`HnTax.art13DeductionOver65` and the 1.x output shape, with the 2026 scale:
* Acuerdo SAR-01-2026 (La Gaceta No. 37,051, 23 January 2026; sar.gob.hn download page, A) raises the LISR art. 22 b)
  scale by 4.98 % from fiscal year 2026: TABLA PROGRESIVA 2026 "Exentos L 0.01 - L228,324.32; 15% L228,324.33 -
  L348,154.10; 20% L348,154.11 - L809,660.75; 25% L809,660.76 en adelante". Rates unchanged.
* LISR art. 13 a) deductions confirmed by SAR2026 AB12: L40,000 below65 / L80,000 from65; Art30(14) fixed L30,000 from60 confirmed by AC12. -/
namespace HnGlobal.Y2026
open TaxKernel TaxKernel.Global Lean

/-- Acuerdo SAR-01-2026 / LISR art. 22 b): marginal bands in centavos ("Desde" of each taxed band less one centavo). -/
def tabla2026 : Schedule := Schedule.ofList [(0, 0), (22832432, 1500), (34815410, 2000), (80966075, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem tabla2026_valid : TaxKernel.Schedule.wf tabla2026 = true := by decide

/-- As `HnTax.person`, on the 2026 scale. -/
def person26 (wage se rent : Int) (age : Nat) (pensionPaid : Int := 0)
    (adultBeneficiary : Option Bool := none) : HnTax.Person :=
  let gross := pos wage + pos se + pos rent
  let ded := (if age >= 65 then HnTax.art13DeductionOver65 else HnTax.art13Deduction) +
    HnTax.adultMedicalDeduction age adultBeneficiary -- Decreto 199-2006 arts. 3, 30(14); SAR 2026 AB12 / AC12.
  let base := pos (gross - ded - pos pensionPaid) -- LISR art. 10(h): "aportaciones hechas"; SAR 2026 AF -> AI -> AN -> AJ.
  { base, tax := divR .halfUp (tabla2026.ticks (base * 100)) (BP * 100) }

/-! 2026 employee IHSS (EM 2.5 % + IVM 2.5 % up to L 11,903.13/month) and RAP FOVIIF (1.5 % above L 11,903.13/month).
National rules in force for fiscal year 2026:
* **Reglamento de Aplicación de la Ley del Seguro Social** (Acuerdo 193, 17 Dec 1971; TSC copy
  `https://www.tsc.gob.hn/web/leyes/Reglamento_de_Apliaci%C3%B3n_de_Ley_IHSS.pdf`, SHA256 `ee3073396c5341b0338d98bb45584756879a0a7afaa47d24d9af37bd6c09cf6b`)
  arts. 4-5 (compulsory coverage), arts. 6 & 8 (exclusions via `hnIHSSMember1/2 = false`), art. 28 (EM employee "2.5% de sus salarios").
* **Decreto 48-2024** arts. 1-2 (La Gaceta 36,545, 28 May 2024; held gazette SHA256 `103f9ebb98456897d9e3fd636fd86324932e912557b43aa0f2f67be626113164`,
  TSC SHA256 `5987d5fcf811c6289af360fba733c37cc1bbc7e20b631a0e90e3bc331fd6444a`): IVM employee "dos puntos cinco por ciento (2.5%) para el trabajador"
  up to equalized IVM and EM ceiling L 11,903.13/month.
* **Ley del RAP** (Decreto 107-2013) arts. 42-43 as reformed by **Decreto 47-2024 art. 16** (La Gaceta 36,545, 28 May 2024; TSC SHA256
  `ca771eac54525484202b1d2fbca6427119cc6da0ec34e0a71415da272c3a25ffc`): compulsory for all employers and workers (`hnRAPMember1/2`, default `true`),
  1.5 % employee FOVIIF contribution on ordinary monthly wage exceeding the IHSS IVM ceiling.
* **RAP Comunicado de Techos 2026** (Tegucigalpa, 12 May 2026; `https://www.rap.hn/wp-content/uploads/2026/05/Comunicado-de-Techos-2026.pdf`,
  an archived copy `20261010033935`, SHA256 `53d44690b28e1119f23fb68aa4b111378b719865315ed395c83fa633a7e28f48`): confirms for January 2026 onward
  the IHSS IVM ceiling / RAP FOVIIF floor of L 11,903.13/month and 1.5 % worker FOVIIF rate.
* **LISR art. 10(h)** (SAR consolidation 5 Feb 2025, SHA256 `168f06c14e9cbeb4c7c27149667b56f28a76cc1eb11cc65986e081478180db2d`) and
  SAR 2026 withholding workbook v_12_02_2026: employee IVM pension contribution (2.5 % up to ceiling) is deductible from PIT; RAP savings
  PIT deductibility intervening amendment chain unread (not deducted from PIT). -/
def employeeContribution2026 (ihss rap : Bool) (annualWage : Int) : Int :=
  HnTax.employeeContributionAt2025 (250 + 250) ihss rap annualWage

def employeePension2026 (ihss : Bool) (annualWage : Int) : Int :=
  HnTax.employeeContributionAt2025 250 ihss false annualWage

/-- As `HnTax.out`, on the 2026 scale with 2026 IHSS and RAP FOVIIF employee contributions. -/
def out26 (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let pensionPaid := (c.adults.zip (List.range n)).map fun (a, i) =>
    HnTax.pensionPaidInput c i (employeePension2026 ((c.bool? (if i = 0 then "hnIHSSMember1" else "hnIHSSMember2")).getD true) a.wages)
  let contributions := sumInts ((c.adults.zip (List.range n)).map fun (a, i) =>
    employeeContribution2026
      ((c.bool? (if i = 0 then "hnIHSSMember1" else "hnIHSSMember2")).getD true)
      ((c.bool? (if i = 0 then "hnRAPMember1" else "hnRAPMember2")).getD true)
      a.wages)
  let ps := (((c.adults.zip (List.range n)).zip (sh c.rentalIncome)).zip pensionPaid).map fun (((a, i), r), p) =>
    person26 a.wages a.selfEmployment r a.age p
      (c.bool? (if i = 0 then "hnAdultBenefit1" else "hnAdultBenefit2"))
  /- Decreto199-2006 art.30(14), La Gaceta31361, 21July2007: "por la compra de medicamentos, materiales médicos, prótesis".
     Official SAR held PDF SHA25645b0d3c3f59b8a827c5149d73a69a146ceff83faa29fda5273aa2c75a1a3d966; URL in owners/HN/FIXES.md.
     Fixed2025/2026 amount confirmed by annual SAR workbooks; full amendment chain unread. -/
  let unsup :=
    ["employee contributions (2026): IHSS EM 2.5 % + IVM 2.5 % up to L 11,903.13/month (Decreto 48-2024 arts. 1-2; Reglamento art. 28; RAP Comunicado de Techos 2026) and RAP FOVIIF 1.5 % above L 11,903.13/month (Ley del RAP arts. 42-43, Decreto 47-2024 art. 16); hnIHSSMember1/2 and hnRAPMember1/2 default true (false for statutory exclusions); IVM 2.5 % deducted from PIT under LISR art. 10(h) unless overridden by pensionContributions/hnIVMPaid1/2; RAP savings PIT deductibility unread (not deducted)",
     "the 13th and 14th month salaries are taxed with the rest of the wage (their exemptions, Codigo del Trabajo / LISR art. 10, not modelled)",
     "Decreto 199-2006 arts. 3, 30(14): resident adults aged 60+ receive the published fixed medical allowance; hnAdultBenefit1/2 declare beneficiary exceptions including recognized retirees; detailed purchase discounts not modelled",
     "2026: LISR art. 13(a) L40,000 below 65 / L80,000 from 65 confirmed by SAR 2026 AB12; full intervening amendment chain not read"] ++
    (if c.interest != 0 || c.dividends != 0 || c.capitalGains != 0 then ["interest, dividends and capital gains: final withholding regimes (10 %) not read; ignored"] else []) ++
    (if c.rentalIncome != 0 then ["rent: taxed in the global base; the cedular tax on residential rent (Codigo 106) not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: gross taxed; art. 13 b) expenses not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pensions: not modelled"] else [])
  Out.make c "HN" "HNL" (sumInts (ps.map (·.tax)))
    (employeeSocial := contributions)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.base))), Out.d "ihssRapEmployee" contributions, Out.d "pensionContributionDeduction" (sumInts pensionPaid)] ++ HnTax.pensionIvmDetail c pensionPaid)
    (unsupported := unsup)

def k26 : Country := { HnTax.country with year := "2026", compute := out26, computeWith := fun _ c => out26 c }

def pitEvidence : String :=
  "Acuerdo SAR-01-2026 (La Gaceta 37,051, 23.1.2026, A): LISR art. 22 b) TABLA PROGRESIVA 2026 exempt to L228,324.32, 15 % to L348,154.10, 20 % to L809,660.75, 25 % above (+4.98 %); art. 13 a) deductions confirmed by SAR2026 AB12; Art30(14) AC12 (errata reviewer L5 hn pit; builder 5)"

/-! Guards (PATTERN.md section 7), one resident aged 40 (deduction L 40,000): every moved threshold on both sides in
both years. Base 228,324: 2026 exempt, 2025 15 % x 10,830.84 = 1,624.63 -> 1,625. Base 348,154: 2026 15 % x
119,829.68 = 17,974.45 -> 17,974; 2025 17,121.80 + 20 % x 16,515.50 = 20,424.90 -> 20,425. Base 1,000,000: 2026
17,974.47 + 92,301.33 + 25 % x 190,339.25 = 157,860.61 -> 157,861; 2025 162,231.48 -> 162,231. Base 200,000 (no
threshold moved below it): 0 in both years. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person26 268324 0 0 40).tax == 0
#guard (HnTax.person 268324 0 0 40).tax == 1625
#guard (person26 278324 0 0 40).tax == 1500
#guard (person26 388154 0 0 40).tax == 17974
#guard (HnTax.person 388154 0 0 40).tax == 20425
#guard (person26 1040000 0 0 40).tax == 157861
#guard (HnTax.person 1040000 0 0 40).tax == 162231
#guard (person26 240000 0 0 40).tax == (HnTax.person 240000 0 0 40).tax
#guard divR .halfUp (tabla2026.ticks 34815410) (BP * 100) == 17974
#guard employeePension2026 true 331638 == 3571
#guard employeePension2026 false 331638 == 0
#guard employeeContribution2026 true true 165819 == 7487
#guard employeeContribution2026 true true 331638 == 9974
#guard employeeContribution2026 true true 663276 == 14948
#guard employeeContribution2026 true true 1658190 == 29872
#guard employeeContribution2026 true false 331638 == 7142
#guard employeeContribution2026 false true 331638 == 2832

end HnGlobal.Y2026
