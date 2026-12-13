import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Cuba: Impuesto sobre los Ingresos Personales and Contribución Especial a la Seguridad Social, 2025 (access B)

Sources (Gaceta Oficial de la República de Cuba, gacetaoficial.gob.cu; files in `cu/law/`):
* Ley 113 "Del Sistema Tributario", text "Anotada y Concordada" (G.O. Edición Especial No. 1 de 2021, GOC-2021-152-ES1,
  `goc-2021-es1.pdf`): art. 19 g) "los salarios" are taxable income; art. 20: base = income of the fiscal year less
  "a) el mínimo exento ... c) los tributos pagados, excepto el Impuesto sobre Ingresos Personales"; art. 22 (as
  modified by Decreto-Ley 21/2020): "mínimo exento anual ... treinta y nueve mil ciento veinte pesos cubanos (39 120.00
  CUP)"; art. 26: "la siguiente escala progresiva expresada en CUP: Hasta 10 000.00 15 %; El exceso de 10 000.00 hasta
  20 000.00 20 %; ... 20 000.00 hasta 30 000.00 30 %; ... 30 000.00 hasta 50 000.00 40 %; El exceso de 50 000.00 50 %".
* Ley 174 "Del Presupuesto del Estado para el Año 2025" (G.O. No. 127 Ordinaria de 2024, GOC-2024-713-O127,
  30/12/2024): art. 20.2: Contribución Especial a la Seguridad Social "un cinco por ciento (5 %) por los ingresos de
  hasta quince mil pesos mensuales; por el exceso de quince mil pesos mensuales se aplica un tipo impositivo del diez
  por ciento (10 %)"; art. 67.1: "Aplicar en el año 2025, a los trabajadores de todos los sectores, el pago del
  Impuesto sobre los Ingresos Personales por las remuneraciones salariales"; art. 65: a different 5-50 % scale for
  the 2024 declarations of artists, self-employed and others (not wage earners).
MFP Resolution41/2023 (G.O.Extraordinaria20,31March2023), III,V,VI: monthly salary withholding,
covered workers exempt from annual declaration. Operative from April2023; retained for2025 by
Ley174 art.67.1 and2026 by Ley181 art.51.1. National ordinary employee remuneration.
Official source https://www.mfp.gob.cu/ficheros/publicaciones/P-GOC%5B90-2023%5D.pdf
SHA256 e9ce28504d80804acf348313fbc30d44c80aa1956c6e8c62ea7e248e6158df5f, pp110-111.
III: "por las remuneraciones salariales, la distribución de utilidades y otras remuneraciones no salariales";
"Hasta3 260.00 Exento; El exceso de3 260.00 hasta9 510.00 3%; ...9 510.00 hasta15 000.00 5%;
...15 000.00 hasta20 000.00 7.5%; ...20 000.00 hasta25 000.00 10%;
...25 000.00 hasta30 000.00 15%; El exceso de30 000.00 20%".
VI: "están exonerados de la presentación de la declaración jurada para su liquidación y pago anual".
Although III calls the table "proporcional", the ministry's worked examples sum marginal tranches
on gross remuneration, without deducting CESS:
https://www.mfp.gob.cu/ficheros/imgnoticias/pdf828.pdf (3April2023),
SHA25621573dcf6d61bc5a2162a355de1902d0734b746c55ec60de557df55254e0e665.
CUP17,000/month -> PIT612/CESS950; CUP24,310 -> PIT1268/CESS1681; CUP12,500 -> PIT337/CESS625.
Full original wording and conditions: household/hw1/FIXES.md. Fixed2023 amounts carried2025/2026;
no annually indexed amounts. Uniform monthly pay at one employer; uneven payments/multiple employers
not modelled. Default monthly withholding. Explicit cuWageTax="annual"/"none" retain former readings
as documented compatibility inputs, with a warning; they are not ordinary salary treatment.
-/

namespace CuTax
open TaxKernel

/-- Ley 113 art. 26. -/
def sched : Schedule := Schedule.ofList [(0, 1500), (10000, 2000), (20000, 3000), (30000, 4000), (50000, 5000)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

def minimoExento : Int := 39120

/-- Resolution41/2023 III monthly thresholds annualised for equal monthly pay.
Official MFP examples sum marginal tranches on gross remuneration; quoted figures above.
Whole-CUP rounding occurs at the annual PIT result. -/
def wageSched : Schedule := Schedule.ofList
  [(0, 0), (3260 * 12, 300), (9510 * 12, 500), (15000 * 12, 750),
   (20000 * 12, 1000), (25000 * 12, 1500), (30000 * 12, 2000)]

-- provenance: property (well-formedness of the parameter record)
theorem wageSched_valid : TaxKernel.Schedule.wf wageSched = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard wageSched.tax Rule.unitDown (17000 * 12) == 612 * 12
#guard wageSched.tax Rule.unitDown (24310 * 12) == 1268 * 12
#guard wageSched.tax Rule.unitDown (12500 * 12) == 337 * 12

/-- Ley 174 art. 20.2: 5 % of monthly income up to 15,000 and 10 % of the excess. -/
def cessMonth (m : Int) : Int := divR .down (500 * min (pos m) 15000 + 1000 * pos (m - 15000)) 10000

/-- Ley 174 art. 20.2 (2025), Ley 181 art. 20.3 (2026):
"un cinco por ciento (5 %) ... hasta quince mil pesos mensuales; por el exceso ...
diez por ciento (10 %)". Same monthly bands for uniform pay, retaining fractional
pesos until the per-person annual whole-CUP output. No monthly whole-peso truncation
is specified by these provisions. Sources/conditions: owners/CU/FIXES.md CU-01. -/
def cessAnnual (w : Int) : Int :=
  divR .down (500 * min (pos w) (15000 * 12) + 1000 * pos (w - 15000 * 12)) 10000

-- CUP 1,619/month: 80.95 * 12 = 971.40, reported in annual whole CUP.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cessAnnual 19428 == 971
#guard cessAnnual (17000 * 12) == 950 * 12
#guard cessAnnual (24310 * 12) == 1681 * 12
#guard cessAnnual (12500 * 12) == 625 * 12

structure Person where
  cess : Int
  base : Int
  tax : Int

def person (a : Adult) (annual : Bool) : Person :=
  let w := pos a.wages
  let cess := cessAnnual w
  let base := pos (w - minimoExento - cess)
  { cess := cess, base := base, tax := if annual then sched.tax Rule.unitDown base else 0 }

def monthlyPerson (a : Adult) : Person :=
  let w := pos a.wages
  { cess := cessAnnual w, base := pos (w - minimoExento),
    tax := wageSched.tax Rule.unitDown w }

def out (c : HouseholdLine) : Out :=
  let reading := (c.str? "cuWageTax").getD "monthly"
  let ps := c.adults.map (fun a =>
    if reading == "annual" then person a true
    else if reading == "none" then person a false
    else monthlyPerson a)
  let unsup :=
    (if (c.adults.map (·.selfEmployment)).any (· ≠ 0) then ["self-employed (trabajadores por cuenta propia): Ley 174 art. 65 scale and quotas not modelled"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then ["other income not modelled"] else [])
  Out.make c "CU" "CUP" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.cess)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.base))), Out.d "contribucionEspecial" (sumInts (ps.map (·.cess))),
      Out.dStr "reading" (if reading == "annual" then "annual: explicit former annual reading" else if reading == "none" then "none: explicit zero reading" else "monthly: Resolution41/2023 III-VI; uniform monthly pay"),
      Out.dStr "note" "Resolution41/2023 monthly marginal PIT on gross remuneration (III; MFP worked examples); CESS5%/10% at15,000/month (I; Ley174 art.20.2; Ley181 art.20.3)"])
    (unsupported := unsup ++ (if reading == "annual" || reading == "none" then ["explicit cuWageTax annual/none compatibility reading; ordinary salaries use Resolution41/2023 withholding"] else []) ++ ["uniform monthly pay at one employer; uneven payments and separate-employer thresholds not modelled"])

def country : Country := { code := "CU", name := "Cuba (Ley 113 Del Sistema Tributario; Ley 174 presupuesto 2025)", currency := "CUP", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 50000 = 14500
#guard cessMonth 15000 = 750
#guard cessMonth 20000 = 1250

end CuTax
