import MxGlobal.Cdmx
import MxGlobal.Consumption
import MxGlobal.Corporate
import MxGlobal.CxxConcepts
import MxGlobal.HouseholdConcepts
import MxGlobal.SharedWiring
import MxGlobal.Social
import MxGlobal.Transfers
import MxGlobal.Y2026.Consumption
import MxGlobal.Y2026.IsolatedShares
import MxGlobal.Y2026.Pit.Params

/-!
# MxGlobal: parameters anchored in the in-force text

Each theorem states that a model parameter equals the number printed in the saved official text,
times the model unit (money x100, rates x100 per percentage point). The expected value is computed from the
text by the anchoring tool, never copied from the model, so a wrong number in the model breaks the build.
Text, file and SHA-256 are in each docstring; `the anchor check` re-verifies them against the saved files.
-/

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dof_anexo8_rmf2026_20251228.txt (sha256 1d3a77872cc8c79f, offset 148870), in force: Anexo 8 de la Resolución Miscelánea Fiscal para 2026, DOF 28-12-2025 (dof.gob.mx nota 5777219), tarifa anual 2026 (LISR arts. 97, 152; regla 3.17.1): "correspondiente al ejercicio de 2026 a que se refieren los artículos 97 y 152 de la Ley del ISR, así como la regla 3.17.1. Límite inferior Límite superior Cuota fija Por ciento para aplicarse sobre el excedente del límite inferior $ $ $ % 0.01 10,135.11 0 1.92 10,135.12 86,022.11 194.59 6.40 86,022.12 151,176.19 5,051.37 10.88 151,176.20 175,735.66 12,140.13 16.00 175,735.67 210,403.69 16,069.64 1". Reviewed. -/
theorem anchor_MxTax26_tarifa152_2026 : MxTax26.tarifa152_2026 = ([⟨1, 0, 192⟩, ⟨1013512, 19459, 640⟩, ⟨8602212, 505137, 1088⟩, ⟨15117620, 1214013, 1600⟩, ⟨17573567, 1606964, 1792⟩, ⟨21040370, 2228214, 2136⟩, ⟨42435398, 6798192, 2352⟩, ⟨66884015, 12548507, 3000⟩, ⟨127692599, 30791081, 3200⟩, ⟨170256798, 44411623, 3400⟩, ⟨510770393, 160186246, 3500⟩] : List MxTax26.Row) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dof_anexo8_rmf2026_20251228.txt (sha256 1d3a77872cc8c79f, offset 126040), in force: Anexo 8 de la Resolución Miscelánea Fiscal para 2026, DOF 28-12-2025 (dof.gob.mx nota 5777219), tarifa mensual (LISR art. 96; regla 3.12.2): "mensuales a que se refieren los artículos 96 de la Ley del ISR y 175 de su Reglamento, así como la regla 3.12.2. Límite inferior Límite superior Cuota fija Por ciento para aplicarse sobre el excedente del límite inferior $ $ $ % 0.01 844.59 0.00 1.92 844.60 7,168.51 16.22 6.40 7,168.52 12,598.02 420.95 10.88 12,598.03 14,644.64 1,011.68 16.00 14,644.65 17,533.64 1,339.14 17.92 17,533.65 35,362.83 ". Reviewed. -/
theorem anchor_MxTax26_tarifa96_2026 : MxTax26.tarifa96_2026 = ([⟨1, 0, 192⟩, ⟨84460, 1622, 640⟩, ⟨716852, 42095, 1088⟩, ⟨1259803, 101168, 1600⟩, ⟨1464465, 133914, 1792⟩, ⟨1753365, 185684, 2136⟩, ⟨3536284, 566516, 2352⟩, ⟨5573669, 1045709, 3000⟩, ⟨10641051, 2565923, 3200⟩, ⟨14188067, 3700969, 3400⟩, ⟨42564200, 13348854, 3500⟩] : List MxTax26.Row) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LISR.txt (sha256 8707b3765069bde7, offset 47888), in force: LISR art. 9, Cámara de Diputados text (última reforma DOF 01-04-2024); art. 9 first paragraph unchanged for 2026 (no later amendment of the rate; the current Diputados PDF could not be fetched from the build server on 11 Dec): "Artículo 9. Las personas morales deberán calcular el impuesto sobre la renta, aplicando al resultado fiscal obtenido en el ejercicio la tasa". Reviewed. -/
theorem anchor_MxTax26_citRate : MxTax26.citRate = 30 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LIVA.txt (sha256 1a102029b7b7e480, offset 1138), in force: LIVA art. 1o, Cámara de Diputados text (última reforma DOF 12-11-2021); rate unchanged for 2026: "El impuesto se calculará aplicando a los valores que señala esta Ley, la tasa del 16%.". Reviewed. -/
theorem anchor_MxGlobal_Consumption_vat : MxGlobal.Consumption.vat.standard = 16 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/dof_anexo8_rmf2026_20251228.txt (sha256 1d3a77872cc8c79f, offset 148889), in force: Anexo 8 de la RMF para 2026 (DOF 28.12.2025, dof.gob.mx nota 5777219), apartado C.II: tarifa del ejercicio 2026, LISR arts. 97 y 152: "ejercicio de 2026 a que se refieren los artículos 97 y 152 de la Ley del ISR, así como la regla 3.17.1. Límite inferior Límite superior Cuota fija Por ciento para aplicarse sobre el excedente del límite inferior $ $ $ % 0.01 10,135.11 0 1.92 10,135.12 86,022.11 194.59 6.40 86,022.12 151,176.19 5,051.37 10.88 151,176.20 175,735.66 12,140.13 16.00 175,735.67 210,403.69 16,069.64 17.92 210,403.70 424". Reviewed. -/
theorem anchor_MxGlobal_Y2026_IsolatedShares_annualRows : MxGlobal.Y2026.IsolatedShares.annualRows = [⟨1, 0, 192⟩, ⟨1013512, 19459, 640⟩, ⟨8602212, 505137, 1088⟩, ⟨15117620, 1214013, 1600⟩, ⟨17573567, 1606964, 1792⟩, ⟨21040370, 2228214, 2136⟩, ⟨42435398, 6798192, 2352⟩, ⟨66884015, 12548507, 3000⟩, ⟨127692599, 30791081, 3200⟩, ⟨170256798, 44411623, 3400⟩, ⟨510770393, 160186246, 3500⟩] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art093_gl_20240402.txt (sha256 18181ac77b2e6772, offset 5619), in force: LISR art. 93 fr. XIV, text of the latest LISR reform (DOF 01-04-2024, in force 2024-04-02; no later reform in Global law mexico-law@7acf88ed, which follows the Cámara de Diputados consolidation https://www.diputados.gob.mx/LeyesBiblio/pdf/LISR.pdf), so in force in 2026: "hasta el equivalente del salario mínimo general del área geográfica del trabajador elevado a 30 días, cuando dichas gratificaciones se otorguen en forma general;" -- text 30 x 1 = 30. Reviewed. -/
theorem anchor_MxTax26_aguinaldoExemptDays : MxTax26.aguinaldoExemptDays = 30 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art093_gl_20240402.txt (sha256 18181ac77b2e6772, offset 5979), in force: LISR art. 93 fr. XIV (primas vacacionales, PTU), latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): "hasta por el equivalente a 15 días de salario mínimo general del área geográfica del trabajador, por cada uno de los conceptos señalados." -- text 15 x 1 = 15. Reviewed. -/
theorem anchor_MxTax26_primaExemptDays : MxTax26.primaExemptDays = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art093_gl_20240402.txt (sha256 18181ac77b2e6772, offset 1884), in force: LISR art. 93 fr. IV, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): 'quince veces': "cuyo monto diario no exceda de quince veces el salario mínimo general del área geográfica del contribuyente". Reviewed. -/
theorem anchor_A11_MxTax26_pensionExemptDays : MxTax26.pensionExemptDays = 15 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art093_gl_20240402.txt (sha256 18181ac77b2e6772, offset 20252), in force: LISR art. 93 penúltimo párrafo, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): 'siete veces': "el monto de la exención exceda de una cantidad equivalente a siete veces el salario mínimo general del área geográfica del contribuyente, elevado al año". Reviewed. -/
theorem anchor_A11_MxTax26_psLimitUma : MxTax26.psLimitUma = 7 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art151_gl_20240402.txt (sha256 c68a46f9853a1497, offset 13297), in force: LISR art. 151 último párrafo, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): 'cinco veces el valor anual de la UMA': "no podrá exceder de la cantidad que resulte menor entre cinco veces el valor anual de la Unidad de Medida y Actualización, o del 15% del total de los ingresos del contribuyente". Reviewed. -/
theorem anchor_A11_MxTax26_dedCapUma : MxTax26.dedCapUma = 5 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art151_gl_20240402.txt (sha256 c68a46f9853a1497, offset 13297), in force: LISR art. 151 último párrafo, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): "no podrá exceder de la cantidad que resulte menor entre cinco veces el valor anual de la Unidad de Medida y Actualización, o del 15% del total de los ingresos del contribuyente" -- text 15 x 100 = 1500. Reviewed. -/
theorem anchor_MxTax26_dedCapPct : MxTax26.dedCapPct = 1500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art151_gl_20240402.txt (sha256 c68a46f9853a1497, offset 5633), in force: LISR art. 151 fr. III, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): "será deducible hasta por una cantidad que no exceda del 7% de los ingresos acumulables que sirvan de base para calcular el impuesto sobre la renta a cargo del contribuyente en el ejercicio inmediato anterior" -- text 7 x 100 = 700. Reviewed. -/
theorem anchor_MxTax26_donPct : MxTax26.donPct = 700 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art151_gl_20240402.txt (sha256 c68a46f9853a1497, offset 8477), in force: LISR art. 151 fr. V, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): 'cinco salarios mínimos ... elevados al año' (UMA): "será de hasta el 10% de los ingresos acumulables del contribuyente en el ejercicio, sin que dichas aportaciones excedan del equivalente a cinco salarios mínimos generales del área geográfica del contribuyente elevados al año.". Reviewed. -/
theorem anchor_A11_MxTax26_pprCapUma : MxTax26.pprCapUma = 5 ∧ MxTax26.pprPct = 10 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art140_gl_20240402.txt (sha256 6ecc3187d2b8f42f, offset 845), in force: LISR art. 140, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed); the model keeps the factor in ten-thousandths (1.4286 x 10 000): "l dividendo o utilidad percibido por el factor de 1.4286.". Reviewed. -/
theorem anchor_A11_MxTax26_grossUpNum : MxTax26.grossUpNum = 14286 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art115_gl_20240402.txt (sha256 c421beebb09aaa68, offset 1480), in force: LISR art. 115, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): "podrán optar por deducir el 35% de los ingresos a que se refiere este Capítulo, en substitución de las deducciones" -- text 35 x 100 = 3500. Reviewed. -/
theorem anchor_MxTax26_rentBlindPct : MxTax26.rentBlindPct = 3500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art113-e_gl_20240402.txt (sha256 0e94ade3201fcd13, offset 365), in force: LISR art. 113-E, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): 'tres millones quinientos mil pesos' (model in centavos): "obtenidos en el ejercicio inmediato anterior, no hubieran excedido de la cantidad de tres millones quinientos mil pesos.". Reviewed. -/
theorem anchor_A11_MxTax26_resicoLimit : MxTax26.resicoLimit = 3500000 * 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art113-f_gl_20240402.txt (sha256 b8fdc638e9305bcf, offset 540), in force: LISR art. 113-F TABLA ANUAL, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed); upper limits in centavos, rates in basis points: "TABLA ANUAL Monto de los ingresos amparados por comprobantes fiscales efectivamente cobrados, sin impuesto al valor agregado (pesos anuales) Tasa aplicable Hasta 300,000.00 1.00% Hasta 600,000.00 1.10% Hasta 1,000,000.00 1.50% Hasta 2,500,000.00 2.00% Hasta 3,500,000.00 2.50%". Reviewed. -/
theorem anchor_A11_MxTax26_resicoAnnual : MxTax26.resicoAnnual = [(300000 * 100, 100), (600000 * 100, 110), (1000000 * 100, 150), (2500000 * 100, 200), (3500000 * 100, 250)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art113-f_gl_20240402.txt (sha256 b8fdc638e9305bcf, offset 540), in force: LISR art. 113-F TABLA ANUAL (mexico-law@7acf88ed, in force 2024-04-02, unchanged in 2026); boundary values in pesos checked on both sides of each limit: "TABLA ANUAL Monto de los ingresos amparados por comprobantes fiscales efectivamente cobrados, sin impuesto al valor agregado (pesos anuales) Tasa aplicable Hasta 300,000.00 1.00% Hasta 600,000.00 1.10% Hasta 1,000,000.00 1.50% Hasta 2,500,000.00 2.00% Hasta 3,500,000.00 2.50%". Reviewed. -/
theorem anchor_A11_MxGlobal_SharedWiring_resicoAnnualBp : MxGlobal.SharedWiring.resicoAnnualBp 300000 = 100 ∧ MxGlobal.SharedWiring.resicoAnnualBp 300001 = 110 ∧ MxGlobal.SharedWiring.resicoAnnualBp 600000 = 110 ∧ MxGlobal.SharedWiring.resicoAnnualBp 600001 = 150 ∧ MxGlobal.SharedWiring.resicoAnnualBp 1000001 = 200 ∧ MxGlobal.SharedWiring.resicoAnnualBp 2500000 = 200 ∧ MxGlobal.SharedWiring.resicoAnnualBp 2500001 = 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art113-f_gl_20240402.txt (sha256 b8fdc638e9305bcf, offset 540), in force: LISR art. 113-F TABLA ANUAL (mexico-law@7acf88ed, in force 2024-04-02, unchanged in 2026): "TABLA ANUAL Monto de los ingresos amparados por comprobantes fiscales efectivamente cobrados, sin impuesto al valor agregado (pesos anuales) Tasa aplicable Hasta 300,000.00 1.00% Hasta 600,000.00 1.10% Hasta 1,000,000.00 1.50% Hasta 2,500,000.00 2.00% Hasta 3,500,000.00 2.50%". Reviewed. -/
theorem anchor_A11_MxGlobal_HouseholdConcepts_resicoRate : MxGlobal.HouseholdConcepts.resicoRate 300000 = 100 ∧ MxGlobal.HouseholdConcepts.resicoRate 300001 = 110 ∧ MxGlobal.HouseholdConcepts.resicoRate 600001 = 150 ∧ MxGlobal.HouseholdConcepts.resicoRate 1000001 = 200 ∧ MxGlobal.HouseholdConcepts.resicoRate 2500001 = 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art113-e_gl_20240402.txt (sha256 0e94ade3201fcd13, offset 2543), in force: LISR art. 113-E TABLA MENSUAL (mexico-law@7acf88ed, in force 2024-04-02, unchanged in 2026); for whole pesos 'hasta 83,333.33' = up to 83 333 and 'hasta 208,333.33' = up to 208 333: "TABLA MENSUAL Monto de los ingresos amparados por comprobantes fiscales efectivamente cobrados, sin impuesto al valor agregado (pesos mensuales) Tasa aplicable Hasta 25,000.00 1.00% Hasta 50,000.00 1.10% Hasta 83,333.33 1.50% Hasta 208,333.33 2.00% Hasta 3,500,000.00 2.50%". Reviewed. -/
theorem anchor_A11_MxGlobal_SharedWiring_resicoMonthlyBp : MxGlobal.SharedWiring.resicoMonthlyBp 25000 = 100 ∧ MxGlobal.SharedWiring.resicoMonthlyBp 25001 = 110 ∧ MxGlobal.SharedWiring.resicoMonthlyBp 50001 = 150 ∧ MxGlobal.SharedWiring.resicoMonthlyBp 83333 = 150 ∧ MxGlobal.SharedWiring.resicoMonthlyBp 83334 = 200 ∧ MxGlobal.SharedWiring.resicoMonthlyBp 208333 = 200 ∧ MxGlobal.SharedWiring.resicoMonthlyBp 208334 = 250 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art009_gl_20240402.txt (sha256 22e23c585037acd8, offset 78), in force: LISR art. 9, latest reform in force 2024-04-02, unchanged in 2026 (mexico-law@7acf88ed): "aplicando al resultado fiscal obtenido en el ejercicio la tasa del 30%.". Reviewed. -/
theorem anchor_A11_MxGlobal_Corporate_regime : MxGlobal.Corporate.regime.sched = TaxKernel.Schedule.flat (30 * 100) := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art025_gl_20260116.txt (sha256 690ac6c2c76109ae, offset 789), in force: LSS art. 25, Ley del Seguro Social consolidated state in force from 2026-01-16 (Global law mexico-law@7acf88ed, Cámara de Diputados LSS.pdf); model unit 1/1000 of a percentage point: 0.375 % = 375: "a los trabajadores el cero punto trescientos setenta y cinco por ciento". Reviewed. -/
theorem anchor_A11_MxTax26_rPensionados : MxTax26.rPensionados = 375 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art107_gl_20260116.txt (sha256 ff74a46ecc5506eb, offset 81), in force: LSS art. 107 fr. II (state in force from 2026-01-16, mexico-law@7acf88ed): 25 % of a 1 % cuota = 0.25 %; model unit 1/1000 of a percentage point: "se financiarán con una cuota del uno por ciento sobre el salario base de cotización, que se pagará de la forma siguiente: I. A los patrones les corresponderá pagar el setenta por ciento de dicha cuota; II. A los trabajadores les corresponderá pagar el veinticinco por ciento de la misma,". Reviewed. -/
theorem anchor_A11_MxTax26_rDinero : MxTax26.rDinero = 1000 * 25 / 100 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art147_gl_20260116.txt (sha256 87b11e2c79b7a068, offset 74), in force: LSS art. 147 (state in force from 2026-01-16, mexico-law@7acf88ed): workers 0.625 %: "para el seguro de invalidez y vida el uno punto setenta y cinco por ciento y el cero punto seiscientos veinticinco por ciento sobre el salario base de cotización, respectivamente.". Reviewed. -/
theorem anchor_A11_MxTax26_rInvalidez : MxTax26.rInvalidez = 625 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art168_gl_20260116.txt (sha256 9315e9c85e1f3ad3, offset 717), in force: LSS art. 168 fr. II b) (state in force from 2026-01-16, mexico-law@7acf88ed): 1.125 %: "b) Los trabajadores cubrirán una cuota del uno punto ciento veinticinco por ciento sobre el salario base de cotización.". Reviewed. -/
theorem anchor_A11_MxTax26_rCesantia : MxTax26.rCesantia = 1125 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art028_gl_20260116.txt (sha256 c3ab2c609f311999, offset 122), in force: LSS art. 28 (state in force from 2026-01-16, mexico-law@7acf88ed): 25 times (read as UMA under the 2016 desindexación transitorios): "estableciéndose como límite superior el equivalente a veinticinco veces el salario mínimo general". Reviewed. -/
theorem anchor_A11_MxTax26_sbcCapUma : MxTax26.sbcCapUma = 25 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art106_gl_20260116.txt (sha256 9b1ac2ad4fb03ba5, offset 565), in force: LSS art. 106 fr. II (state in force from 2026-01-16, mexico-law@7acf88ed): 'tres veces': "otra adicional obrera del dos por ciento, de la cantidad que resulte de la diferencia entre el salario base de cotización y tres veces el salario mínimo citado". Reviewed. -/
theorem anchor_A11_MxTax26_excessUma : MxTax26.excessUma = 3 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-transitorios_gl_20260116.txt (sha256 2f2651de19a326ce, offset 9330), in force: LSS transitorio décimo noveno (1995 decree, mexico-law@7acf88ed) applied to art. 106 fr. II 'adicional obrera del dos por ciento' (law/lss-art106_gl_20260116.txt): 2 % - 10 x 0.16 = 0.40 %; model unit 1/1000 of a percentage point: "Las tasas a que se refiere la fracción II del artículo 106, se reducirán el primero de julio de cada año en cuarenta y nueve centésimas de punto porcentual la que corresponde a los patrones y en dieciséis centésimas de punto porcentual la que corresponde pagar a los trabajadores. Estas modificaciones comenzarán en el año de 1998 y terminarán en el año 2007.". Reviewed. -/
theorem anchor_A11_MxTax26_rExcess : MxTax26.rExcess = 2 * 1000 - (2007 - 1998 + 1) * 160 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lieps-art002_gl_20260101.txt (sha256 5912428e05397ae3, offset 513), in force: LIEPS art. 2o fr. I C) 1-2 as reformed by DOF 07-11-2025, in force 2026-01-01 (Global law mexico-law@7acf88ed; Diputados LIEPS.pdf): "C) Tabacos labrados y otros: 1. Cigarros. ... 200% 2. Puros y otros tabacos labrados. ... 200%". Reviewed. -/
theorem anchor_A11_MxGlobal_Y2026_lines26_tobacco : (MxGlobal.Y2026.Consumption.lines26.filter (fun l => l.name == "IEPS (cigarros)" || l.name == "IEPS (puros y otros tabacos)")).map (·.advBp) = [200 * 100, 200 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lieps-trans20251107_gl_20260101.txt (sha256 ed1c1dc7fb7c386a, offset 1503), in force: LIEPS transitorios of the DOF 07-11-2025 decree (mexico-law@7acf88ed): the per-cigarette cuota of art. 2o fr. I C) for 2026 is $0.8516 (the article's $1.1584 applies from 2030): "Ejercicio Fiscal Cuota 2026 $0.8516 2027 $0.9197". Reviewed. -/
theorem anchor_A11_MxGlobal_Y2026_lines26_cigQuota : (MxGlobal.Y2026.Consumption.lines26.filter (fun l => l.name == "IEPS (cigarros)")).map (fun l => (l.num, l.den)) = [(8516, 10000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lieps-art002_gl_20260101.txt (sha256 5912428e05397ae3, offset 5180), in force: LIEPS art. 2o fr. I G), state in force 2026-01-01 (mexico-law@7acf88ed): "Las cuotas aplicables serán de $3.0818 por litro cuando se trate de bebidas saborizadas que contengan cualquier tipo de azúcares añadidos". Reviewed. -/
theorem anchor_A11_MxGlobal_Y2026_lines26_sugar : (MxGlobal.Y2026.Consumption.lines26.filter (fun l => l.name == "IEPS (bebidas saborizadas)")).map (fun l => (l.num, l.den)) = [(30818, 10000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lieps-art002-a_gl_20260101.txt (sha256 cdcac8c576bdf1a7, offset 200), in force: LIEPS art. 2o-A fr. I, III (state in force 2026-01-01, mexico-law@7acf88ed) plus art. 2o fr. I D) 1 a. 6.7001 / c. 7.3634 pesos and H) 3 17.7591 / 5 21.5491 centavos per litre (law/lieps-art002_gl_20260101.txt); total per litre in millionths of a peso; LAW FIX A11: the model had petrol 7 468 081 (a sum error), corrected to 7 469 081: "I. Gasolina menor a 91 octanos 59.1390 centavos por litro. II. Gasolina mayor o igual a 91 octanos 72.1605 centavos por litro. III. Diésel 49.0817 centavos por litro.". Reviewed. -/
theorem anchor_A11_MxGlobal_Y2026_lines26_fuel : (MxGlobal.Y2026.Consumption.lines26.filter (fun l => l.name == "IEPS (gasolina + combustibles fósiles)" || l.name == "IEPS (diésel + combustibles fósiles)")).map (fun l => (l.num, l.den)) = [(67001 * 100 + 177591 + 591390, 1000000), (73634 * 100 + 215491 + 490817, 1000000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lieps-art002_gl_20260101.txt (sha256 5912428e05397ae3, offset 252), in force: LIEPS art. 2o fr. I A) 1, 3, state in force 2026-01-01 (mexico-law@7acf88ed); beer, wine to 14° and spirits above 20°: "1. Con una graduación alcohólica de hasta 14° G.L. ... 26.5% 2. Con una graduación alcohólica de más de 14° y hasta 20°G.L. ... 30% 3. Con una graduación alcohólica de más de 20°G.L ... 53%". Reviewed. -/
theorem anchor_A11_MxGlobal_Consumption_lines_alcohol : (MxGlobal.Consumption.lines.filter (fun l => l.name == "IEPS (cerveza)" || l.name == "IEPS (vino)" || l.name == "IEPS (bebidas alcohólicas)")).map (·.advBp) = [2650, 2650, 53 * 100] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt (sha256 923ad08e73cba204, offset 297902), in force: Código Fiscal de la Ciudad de México art. 158 (sub-national: Ciudad de México), texto vigente, última reforma G.O. CDMX 08-10-2026 (art. 158 reformed G.O. 27-12-2024): "ARTÍCULO 158.- El Impuesto sobre Nóminas se determinará, aplicando la tasa del 4%" -- text 4 x 100 = 400. Reviewed. -/
theorem anchor_MxGlobal_Social_isn_rateBp : (MxGlobal.Social.isn.rateBp) = 400 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt (sha256 923ad08e73cba204, offset 234351), in force: Código Fiscal de la Ciudad de México, Consejería Jurídica texto vigente (última reforma G.O. CDMX 8.10.2026); cuotas reformadas G.O. CDMX 19/12/25, in force 1 Jan 2026: "ARTÍCULO 113.- El impuesto se calculará aplicando, sobre el valor total del inmueble la siguiente tarifa:
                                                                             Artículo reformado G.O. CDMX 19/12/25


                                                                            FACTOR DE APLICACIÓN SOBRE
RANGO     LÍMITE INFERIOR       LÍMITE SUPERIOR          CUOTA FIJA       ". Reviewed. -/
theorem anchor_MxGlobal_Cdmx_isaiBands26_o8 : MxGlobal.Cdmx.isaiBands26.map (fun b => (b.lower, b.quota, b.factor)) = [(12, 32729, 1446), (12398882, 212018, 3083), (19838204, 441373, 4028), (29757277, 840914, 4699), (59514568, 2239210, 5219), (148786416, 6898309, 5702), (297572835, 15382112, 6185), (573247612, 32432598, 6425), (1492832393, 91515921, 6495), (2752993864, 173363409, 6546), (5505987722, 353574388, 9018)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt (sha256 923ad08e73cba204, offset 264947), in force: Código Fiscal de la Ciudad de México, Consejería Jurídica texto vigente (última reforma G.O. CDMX 8.10.2026); cuotas reformadas G.O. CDMX 19/12/25, in force 1 Jan 2026: "ARTÍCULO 130.- El Impuesto Predial se calculará por períodos bimestrales, aplicando al valor catastral
la tarifa a que se refiere este artículo:
                                                                             Artículo reformado G.O. CDMX 19/12/25


I. TARIFA.


              LÍMITE INFERIOR                                                        PORCENTAJE PARA
                        ". Reviewed. -/
theorem anchor_MxGlobal_Cdmx_predialBands26_o8 : MxGlobal.Cdmx.predialBands26.map (fun b => (b.lower, b.quota, b.factor)) = [(12, 23100, 2080), (23509503, 27991, 3889), (47018937, 37135, 12149), (94038048, 94260, 14625), (141056981, 163026, 14723), (188076096, 232253, 16801), (235095028, 311251, 17052), (282113961, 391429, 18305), (329133077, 477498, 18814), (376152010, 565960, 19034), (423171126, 655457, 19292), (470190057, 746167, 19490), (517208991, 837808, 20261), (564272884, 933165, 26334), (1692818462, 3905078, 26142), (3562933212, 8793933, 30909)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt (sha256 923ad08e73cba204, offset 329123), in force: Código Fiscal de la Ciudad de México, Consejería Jurídica texto vigente (última reforma G.O. CDMX 8.10.2026); cuotas reformadas G.O. CDMX 19/12/25, in force 1 Jan 2026; art. 161 BIS 4 (January = whole year, factor 1): "Cuando la enajenación o importación de vehículos nuevos se efectúe después del primer mes del año de
calendario, el impuesto causado por dicho año se pagará en la proporción que resulte de aplicar el factor
correspondiente, de acuerdo a la siguiente:

                                                  TABLA:

                                                       FACTOR APLICABLE AL IMPUESTO
      ". Reviewed. -/
theorem anchor_MxGlobal_Transfers_tenFactorBp_o8 : MxGlobal.Transfers.tenFactorBp = [10000, 9200, 8300, 7500, 6700, 5800, 5000, 4200, 3300, 2500, 1700, 800] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt (sha256 923ad08e73cba204, offset 330874), in force: Código Fiscal de la Ciudad de México, Consejería Jurídica texto vigente (última reforma G.O. CDMX 8.10.2026); cuotas reformadas G.O. CDMX 19/12/25, in force 1 Jan 2026: "I. En el caso de automóviles nuevos, destinados al transporte hasta de quince pasajeros, el impuesto será
la cantidad que resulte de aplicar al valor total del vehículo una tasa del 3%". Reviewed. -/
theorem anchor_MxGlobal_Transfers_tenCarRate_o8 : MxGlobal.Transfers.tenCarRate = 300 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/codigo_fiscal_cdmx_26.2_consejeria_b8_20261212.txt (sha256 923ad08e73cba204, offset 332078), in force: Código Fiscal de la Ciudad de México, Consejería Jurídica texto vigente (última reforma G.O. CDMX 8.10.2026); cuotas reformadas G.O. CDMX 19/12/25, in force 1 Jan 2026: "de aplicar el 0.245% al valor total del automóvil". Reviewed. -/
theorem anchor_MxGlobal_Transfers_tenPickupRate_o8 : MxGlobal.Transfers.tenPickupRate = 245 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art154_gl_20240402.txt (sha256 60a306fa1592b779, offset 318), in force: LISR (DOF 01-04-2024 text, Global law mexico-law@7acf88ed); article unchanged in 2026 (check): "I. Se estará exento por los primeros $125,900.00 obtenidos en el año de calendario de que se trate.
II. Se aplicará la tasa del 15% a los ingresos percibidos en el año de calendario de que se trate que excedan del monto señalado en la fracción que antecede y que no sean superiores a $1,000,000.00.
III. Se aplicará la tasa del 30% a los ingresos percibidos en el año de calendario de que se trate qu". Reviewed. -/
theorem anchor_MxGlobal_CxxConcepts_nrBands_o8 : MxGlobal.CxxConcepts.nrBands = [(0, 0), (125900, 1500), (1000000, 3000)] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art164_gl_20240402.txt (sha256 28829d24f9a80d94, offset 1517), in force: LISR (DOF 01-04-2024 text, Global law mexico-law@7acf88ed); article unchanged in 2026 (check): "deberán retener el impuesto que se obtenga de aplicar la tasa del 10%". Reviewed. -/
theorem anchor_MxGlobal_Corporate_whtDividendBp_o8 : MxGlobal.Corporate.whtDividendBp = 1000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lisr-art167_gl_20240402.txt (sha256 0b91d859b9890373, offset 1052), in force: LISR (DOF 01-04-2024 text, Global law mexico-law@7acf88ed); article unchanged in 2026 (check): "II. Regalías distintas de las comprendidas en la fracción I, así como por asistencia técnica ... 25%". Reviewed. -/
theorem anchor_MxGlobal_Corporate_whtRoyaltyBp_o8 : MxGlobal.Corporate.whtRoyaltyBp = 2500 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art107_gl_20260116.txt (sha256 ff74a46ecc5506eb, offset 0), in force: LSS (Global law mexico-law@7acf88ed, state in force 2026-01-16): "Artículo 107. Las prestaciones en dinero del seguro de enfermedades y maternidad se financiarán con una cuota del uno por ciento sobre el salario base de cotización, que se pagará de la forma siguiente:
I. A los patrones les corresponderá pagar el setenta por ciento de dicha cuota". Reviewed. -/
theorem anchor_MxGlobal_Social_rateDinero_o8 : MxGlobal.Social.rateDinero = 70000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art025_gl_20260116.txt (sha256 690ac6c2c76109ae, offset 756), in force: LSS (Global law mexico-law@7acf88ed, state in force 2026-01-16): "uno punto cero cinco por ciento". Reviewed. -/
theorem anchor_MxGlobal_Social_ratePensionados_o8 : MxGlobal.Social.ratePensionados = 105000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art147_gl_20260116.txt (sha256 87b11e2c79b7a068, offset 0), in force: LSS (Global law mexico-law@7acf88ed, state in force 2026-01-16): "Artículo 147. A los patrones y a los trabajadores les corresponde cubrir, para el seguro de invalidez y vida el uno punto setenta y cinco por ciento y el cero punto seiscientos veinticinco por ciento sobre el salario base de cotización, respectivamente". Reviewed. -/
theorem anchor_MxGlobal_Social_rateInvalidez_o8 : MxGlobal.Social.rateInvalidez = 175000 := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/lss-art073_gl_20260116.txt (sha256 fc19612261552d0b, offset 213), in force: LSS (Global law mexico-law@7acf88ed, state in force 2026-01-16): "Prima media En por cientos Clase I 0.54355 Clase II 1.13065 Clase III 2.59840 Clase IV 4.65325 Clase V 7.58875". Reviewed. -/
theorem anchor_MxGlobal_Social_riskClassRates_o8 : MxGlobal.Social.riskClassRates = [54355, 113065, 259840, 465325, 758875] := by decide

-- provenance: statute (expected value = number printed in the in-force text x model unit; text, file and SHA-256 in the docstring)
/-- law/LSS.txt (sha256 faaae279e0fb98b3, offset 241746), in force: LSS Cámara de Diputados text (últimas reformas DOF 07-06-2024); art. 211 unchanged in 2026: "Artículo 211. El monto de la prima para este seguro será del uno por ciento". Reviewed. -/
theorem anchor_MxGlobal_Social_rateGuarderias_o8 : MxGlobal.Social.rateGuarderias = 100000 := by decide
