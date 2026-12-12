import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Costa Rica 2022–2026: parameters with their dated sources

Global law holds no Costa Rican text (corpus "metadata-only"). Source: the official publisher SINALEVI / SCIJ
(Procuraduría General de la República, https://sinalevi.go.cr, reached from http://www.pgrweb.go.cr/scij/):
* Ley 7092 del Impuesto sobre la Renta (IdFichaNorma 10969, version 83 of 83, `ley7092_v83.txt`): structure of art. 1,
  15, 29, 29 bis, 31 ter, 32-35; prints the 2026 amounts (Decreto 45333-H & Ley N.° 10667 del 17 de marzo de 2025 (Ley para reducir el impuesto sobre la renta a las personas trabajadoras independientes de menores ingresos)).
* **2022**: Decreto Ejecutivo 43375-H (IdFichaNorma 96018, version 134054, `cr/law/dec43375_2022_sinalevi.txt`,
  SHA-256 `70c6202ab1f5cf91646fd470a2b9d9aad1a18589bdaae51e4cb1c3d11dbfe6da`), arts. 1, 2, 4, 5, 7 ("Rige a partir del
  primero de enero de dos mil veintidós").
* **2023**: Decreto Ejecutivo 43852-H (IdFichaNorma 98528, version 139015, `cr/law/dec43852_2023_sinalevi.txt`,
  SHA-256 `08915479772c54e404ab742e51fd06277bcc298f065c5ccdb414322741c6f4c9`), arts. 1, 2, 4, 5, 7 ("Rige a partir del
  primero de enero de dos mil veintitrés").
* **2024**: Decreto Ejecutivo 44276-H (IdFichaNorma 100955, version 144104, `cr/law/dec44276_2024_sinalevi.txt`,
  SHA-256 `49bdcdb6e07f7e28d57de675ab5648871825c63e6245fdbb01ecc171168035e8`), arts. 1, 2, 4, 5, 7 ("Rige a partir del
  primero de enero de dos mil veinticuatro").
* **2025**: Decreto Ejecutivo 44772-H (IdFichaNorma 103391, version 148976, `dec44772.txt`), arts. 1, 2, 4, 5, 7
  ("Rige a partir del primero de enero de dos mil veinticinco").
* **2026**: Decreto Ejecutivo 45333-H & Ley 10667 (codified in `ley7092_v83.txt`, arts. 15 c, 33, 34).
* Ley 2412 (aguinaldo, IdFichaNorma 35148): art. 1-2, one month's average salary a year, paid in December.
* CCSS: Reglamento del Seguro de Salud art. 62 (IdFichaNorma 43463, v. 32); Reglamento del Seguro de Invalidez, Vejez
  y Muerte art. 33 and Transitorio XI table (image `ivm_trXI_002.jpg`, IdFichaNorma 26485, v. 51: 2020-2022 4,00 %,
  2023-2025 4,17 %, 2026-2028 4,33 %); Ley 4351 Orgánica del Banco Popular art. 5 (IdFichaNorma 35582).
-/

namespace CrTax
open TaxKernel

/-- Decreto 44772-H art. 1 (Ley 7092 art. 33): monthly salary scale 2025: "hasta ¢ 922.000,00 ... no estarán
sujetas"; "exceso de ¢ 922.000,00 ... y hasta ¢1.352.000,00 ... diez por ciento"; "... hasta ¢ 2.373.000,00 ...
quince por ciento"; "... hasta ¢ 4.745.000,00 ... veinte por ciento"; "exceso de ¢ 4.745.000,00 ... veinticinco". -/
def salaryExemptMonth : Int := 922000
def salaryScale : Schedule :=
  Schedule.ofList [(0, 0), (922000, 1000), (1352000, 1500), (2373000, 2000), (4745000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem salaryScale_valid : TaxKernel.Schedule.wf salaryScale = true := by decide

/-- Decreto 44772-H art. 2 (Ley 7092 art. 34): monthly credits "Por cada hijo, la suma de mil setecientos veinte
colones (¢ 1 720,00)"; "Por el cónyuge, la suma de dos mil seiscientos colones (¢ 2.600,00)". -/
def creditChildMonth : Int := 1720
def creditSpouseMonth : Int := 2600

/-- Decreto 44772-H art. 4 (Ley 7092 art. 15 c): annual scale for personas físicas con actividades lucrativas:
4.094.000 exempt; 10 % to 6.115.000; 15 % to 10.200.000; 20 % to 20.442.000; 25 % above. -/
def profitExemptYear : Int := 4094000
def profitScale : Schedule :=
  Schedule.ofList [(0, 0), (4094000, 1000), (6115000, 1500), (10200000, 2000), (20442000, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem profitScale_valid : TaxKernel.Schedule.wf profitScale = true := by decide
/-- Ley 7092 art. 15 c) (added Ley 8114 art. 21 b)): reduce the self-employment exempt band by the Title II exempt
amount already used on salary/pension; if exceeded, the first band is taxed at 10 % (subinciso ii). -/
def profitScaleFor (title2ExemptUsed : Int) : Schedule :=
  let ex := pos (profitExemptYear - pos title2ExemptUsed)
  if ex == 0 then Schedule.ofList [(0, 1000), (6115000, 1500), (10200000, 2000), (20442000, 2500)]
  else Schedule.ofList [(0, 0), (ex, 1000), (6115000, 1500), (10200000, 2000), (20442000, 2500)]
/-- Decreto 44772-H art. 5: annual credits "Por cada hijo ... ¢20.640,00 anuales"; "Por el cónyuge ... ¢ 31.200,00". -/
def creditChildYear : Int := 20640
def creditSpouseYear : Int := 31200

/-- Ley 7092 art. 31 ter: "La tarifa aplicable a la renta imponible de las rentas de capital y a la de las ganancias
de capital será del quince por ciento (15%)"; art. 29.3: real-estate income "reducción del quince por ciento (15%) del
ingreso bruto, sin necesidad de prueba alguna"; art. 29 bis: movable capital "sin posibilidad de deducción". -/
def capitalRate : Int := 1500
def rentLumpRate : Int := 1500

/-- Reglamento del Seguro de Salud art. 62: "Trabajadores: 5.50% de sus salarios"; "Pensionados: 5.00% del monto de
sus pensiones". -/
def rateSEM : Int := 550
def rateSEMPension : Int := 500
/-- Reglamento IVM Transitorio XI (table, image): "Del 1º de enero del 2023 al 31 de diciembre del 2025 ... 11,16%
... Trabajadores: 4,17%". In hundredths of a bp. -/
def rateIVMcBp : Int := 41700
/-- Ley 4351 art. 5 b): "Un aporte del 1% mensual sobre las remuneraciones, sean salarios o sueldos que deben pagar los
trabajadores". -/
def rateBP : Int := 100

/-- Ley 7092 art. 35 b): the aguinaldo is not taxed "hasta por la suma que no exceda de la doceava parte de los
salarios devengados en el año"; Ley 2412 art. 1-2: "un beneficio económico anual equivalente a un mes de salario",
the average of the twelve months. So a year's pay is 13 monthly salaries, the 13th exempt. -/
def paymentsWithAguinaldo : Int := 13

/-- Tax-year specific statutory parameters (Ley 7092 arts. 15 c, 33, 34 annual decrees; CCSS RIVM Transitorio XI). -/
structure YearParams where
  salaryExemptMonth : Int
  salaryScale : Schedule
  creditChildMonth : Int
  creditSpouseMonth : Int
  profitExemptYear : Int
  profitUpper : List (Int × Int)
  creditChildYear : Int
  creditSpouseYear : Int
  rateIVMcBp : Int

def YearParams.profitScaleFor (p : YearParams) (title2ExemptUsed : Int) : Schedule :=
  let ex := pos (p.profitExemptYear - pos title2ExemptUsed)
  if ex == 0 then Schedule.ofList ((0, 1000) :: p.profitUpper)
  else Schedule.ofList ((0, 0) :: (ex, 1000) :: p.profitUpper)

/-- 2022: Decreto Ejecutivo 43375-H (SINALEVI ficha 96018, v134054, rige 1.1.2022):
* art. 1: "hasta ¢863.000,00" (0 %), "hasta ¢1.267.000,00" (10 %), "hasta ¢2.223.000,00" (15 %),
  "hasta ¢4.445.000,00" (20 %), exceso (25 %).
* art. 2: "Por cada hijo ... ¢1.610,00"; "Por el cónyuge ... ¢2.430,00".
* art. 4: "hasta ¢3.836.000,00" (0 %), "hasta ¢5.729.000,00" (10 %), "hasta ¢9.555.000,00" (15 %),
  "hasta ¢19.150.000,00" (20 %), exceso (25 %).
* art. 5: "Por cada hijo ... ¢19.320,00"; "Por el cónyuge ... ¢29.160,00".
* Reglamento IVM Transitorio XI (ivm_trXI_002.jpg): "Del 1° de enero de 2020 al 31 de diciembre del 2022 ...
  Trabajadores: 4,00%". -/
def params2022 : YearParams :=
  { salaryExemptMonth := 863000,
    salaryScale := Schedule.ofList [(0, 0), (863000, 1000), (1267000, 1500), (2223000, 2000), (4445000, 2500)],
    creditChildMonth := 1610,
    creditSpouseMonth := 2430,
    profitExemptYear := 3836000,
    profitUpper := [(5729000, 1500), (9555000, 2000), (19150000, 2500)],
    creditChildYear := 19320,
    creditSpouseYear := 29160,
    rateIVMcBp := 40000 }

/-- 2023: Decreto Ejecutivo 43852-H (SINALEVI ficha 98528, v139015, rige 1.1.2023):
* art. 1: "hasta ₵941.000,00" (0 %), "hasta ₵1.381.000,00" (10 %), "hasta ₵2.423.000,00" (15 %),
  "hasta ₵4.845.000,00" (20 %), exceso (25 %).
* art. 2: "Por cada hijo ... ₵1.750,00"; "Por el cónyuge ... ₵2.650,00".
* art. 4: "hasta ₵4.181.000,00" (0 %), "hasta ₵6.244.000,00" (10 %), "hasta ₵10.414.000,00" (15 %),
  "hasta ₵20.872.000,00" (20 %), exceso (25 %).
* art. 5: "Por cada hijo ... 21.000,00"; "Por el cónyuge ... ₵31.800,00".
* Reglamento IVM Transitorio XI (ivm_trXI_002.jpg): 2023-2025 Trabajadores 4,17 %. -/
def params2023 : YearParams :=
  { salaryExemptMonth := 941000,
    salaryScale := Schedule.ofList [(0, 0), (941000, 1000), (1381000, 1500), (2423000, 2000), (4845000, 2500)],
    creditChildMonth := 1750,
    creditSpouseMonth := 2650,
    profitExemptYear := 4181000,
    profitUpper := [(6244000, 1500), (10414000, 2000), (20872000, 2500)],
    creditChildYear := 21000,
    creditSpouseYear := 31800,
    rateIVMcBp := 41700 }

/-- 2024: Decreto Ejecutivo 44276-H (SINALEVI ficha 100955, v144104, rige 1.1.2024):
* art. 1: "hasta ¢ 929.000,00" (0 %), "hasta ¢ 1.363.000,00" (10 %), "hasta ¢ 2.392.000,00" (15 %),
  "hasta ¢ 4.783.000,00" (20 %), exceso (25 %).
* art. 2: "Por cada hijo ... ¢ 1.730,00"; "Por el cónyuge ... ¢ 2.620,00".
* art. 4: "hasta ¢ 4.127.000,00" (0 %), "hasta ¢ 6.164.000,00" (10 %), "hasta ¢ 10.281.000,00" (15 %),
  "hasta ¢ 20.605.000,00" (20 %), exceso (25 %).
* art. 5: "Por cada hijo ... ¢ 20.760,00"; "Por el cónyuge ... ¢ 31.440,00".
* Reglamento IVM Transitorio XI (ivm_trXI_002.jpg): 2023-2025 Trabajadores 4,17 %. -/
def params2024 : YearParams :=
  { salaryExemptMonth := 929000,
    salaryScale := Schedule.ofList [(0, 0), (929000, 1000), (1363000, 1500), (2392000, 2000), (4783000, 2500)],
    creditChildMonth := 1730,
    creditSpouseMonth := 2620,
    profitExemptYear := 4127000,
    profitUpper := [(6164000, 1500), (10281000, 2000), (20605000, 2500)],
    creditChildYear := 20760,
    creditSpouseYear := 31440,
    rateIVMcBp := 41700 }

/-- 2025: Decreto Ejecutivo 44772-H (SINALEVI ficha 103391, v148976, rige 1.1.2025) & RIVM Transitorio XI 4,17 %. -/
def params2025 : YearParams :=
  { salaryExemptMonth := salaryExemptMonth,
    salaryScale := salaryScale,
    creditChildMonth := creditChildMonth,
    creditSpouseMonth := creditSpouseMonth,
    profitExemptYear := profitExemptYear,
    profitUpper := [(6115000, 1500), (10200000, 2000), (20442000, 2500)],
    creditChildYear := creditChildYear,
    creditSpouseYear := creditSpouseYear,
    rateIVMcBp := rateIVMcBp }

/-- 2026: Decreto Ejecutivo 45333-H & Ley 10667 (codified in Ley 7092 SINALEVI v83/148972, rige 1.1.2026)
& Reglamento IVM Transitorio XI 2026-2028 Trabajadores 4,33 % (consistent with CrGlobal/Y2026/Pit/Params.lean). -/
def params2026 : YearParams :=
  { salaryExemptMonth := 918000,
    salaryScale := Schedule.ofList [(0, 0), (918000, 1000), (1347000, 1500), (2364000, 2000), (4727000, 2500)],
    creditChildMonth := 1710,
    creditSpouseMonth := 2590,
    profitExemptYear := 6244000,
    profitUpper := [(8329000, 1500), (10414000, 2000), (20872000, 2500)],
    creditChildYear := 20520,
    creditSpouseYear := 31080,
    rateIVMcBp := 43300 }

/-- Dispatch parameters by tax year (2022–2026); default 2025 for unmodelled/unspecified years. -/
def paramsFor (year : Int) : YearParams :=
  match year with
  | 2022 => params2022
  | 2023 => params2023
  | 2024 => params2024
  | 2026 => params2026
  | _ => params2025

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard params2022.salaryScale.progressive == true
#guard params2023.salaryScale.progressive == true
#guard params2024.salaryScale.progressive == true
#guard params2025.salaryScale.progressive == true
#guard params2026.salaryScale.progressive == true
#guard (params2025.profitScaleFor 0).tax Rule.unitHalfUp 10000000 == profitScale.tax Rule.unitHalfUp 10000000

end CrTax
