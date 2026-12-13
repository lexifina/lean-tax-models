import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Dominican Republic: impuesto sobre la renta of a resident employee and SDSS contributions, 2025 (access B)

Sources (files in `do/law/`):
* Código Tributario (Ley 11-92), Título II (DGII, `CodigoTributario_Titulo2_dgii.pdf`, 2014 consolidation):
  art. 296 (as amended by Ley 253-12): "pagarán sobre la renta neta gravable del ejercicio fiscal, las sumas que
  resulten de aplicar en forma progresiva, la siguiente escala: 1. Rentas hasta los RD$399,923.00 exentas; 2. ... hasta
  RD$599,884.00, 15%, 3. ... hasta RD$833,171.00, 20%, 4. ... en adelante, 25%"; Párrafo I: "La escala establecida será
  ajustada anualmente por la inflación acumulada"; art. 327 a) 1): the adjustment applies to "Los tramos de la escala
  impositiva establecidos por el artículo 296"; art. 300: fiscal year = calendar year; art. 299 o): exempt "La renta
  neta anual de las personas naturales residentes ... hasta la suma de RD$257,280.00, ajustables por inflación"
  (FINDINGS: a second, older exempt amount left in the Code).
* The 2025 amounts (official secondary): DGII "Impuesto sobre la Renta" page as archived on 2025-06-22 (Internet
  Archive, fetched from the laptop): "Escala retención asalariados 2025": "Rentas hasta RD$416,220.00 | Exento";
  "desde RD$416,220.01 hasta RD$624,329.00 | 15% del excedente de RD$416,220.01"; "desde RD$624,329.01 hasta
  RD$867,123.00 | RD$31,216.00 más el 20% del excedente de RD$624,329.01"; "desde RD$867,123.01 en adelante |
  RD$79,776.00 más el 25% del excedente de RD$867,123.01".
* SDSS (Ley 87-01; official secondary): Tesorería de la Seguridad Social, "Preguntas frecuentes" no. 13 (tss.gob.do,
  read 2026-11-20): worker "Seguro Familiar de Salud 3.04%", "Seguro de Vejez, Discapacidad y Sobrevivencia 2.87%";
  no. 14: caps "Seguro Familiar de Salud 10 SMN", "Seguro de Vejez, Discapacidad y Sobrevivencia 20 SMN" (the page
  shows the 2026 SMN only).
  f40 correction (2026-11-26): the caps apply by default, as on the employer side (`DoGlobal/Social.lean`, pass 9):
  Ley 87-01 art. 57 (SVDS, 20 salarios mínimos nacional) and art. 143 (SFS, 10), with the monthly "tope de salario
  cotizable" of TSS Resolución 01-2024 (SFS RD$193,525.00, SVDS RD$387,050.00) and Resolución 01-2025, Tercero (from
  1 April 2025 SFS RD$216,748.00, SVDS RD$433,496.00; from 1 February 2026 RD$232,230.00, RD$464,460.00); texts held
  as `do/law/tss_reso01-2024_wb20240211.txt` and `tss_reso01-2025_wb20250404.txt`. Annual sums of the monthly topes
  (even monthly pay): 2025 SFS 3 x 193,525 + 9 x 216,748 = 2,531,307, SVDS 3 x 387,050 + 9 x 433,496 = 5,062,614;
  2026 SFS 216,748 + 11 x 232,230 = 2,771,278, SVDS 433,496 + 11 x 464,460 = 5,542,556. Input `doSmn` (monthly)
  still overrides.
-/

namespace DoTax
open TaxKernel

/-- DGII 2025 annual scale (whole pesos; thresholds as printed, the cents dropped). -/
def sched : Schedule := Schedule.ofList [(0, 0), (416220, 1500), (624329, 2000), (867123, 2500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- The printed fixed amounts of the DGII table. -/
def printedTax (x : Int) : Int :=
  if x ≤ 416220 then 0
  else if x ≤ 624329 then divR .down (1500 * (x - 416220)) 10000
  else if x ≤ 867123 then 31216 + divR .down (2000 * (x - 624329)) 10000
  else 79776 + divR .down (2500 * (x - 867123)) 10000

structure Person where
  sfs : Int
  afp : Int
  socialScaled : Int
  taxable : Int
  tax : Int

/-- Ley 87-01 arts. 15, 18: monthly pension strictly below five national minimum salaries is exempt.
Ordinary domestic contributory pension, twelve equal payments. SMN in cents: TSS Res. 01-2024 PRIMERO
RD$19,352.50; Res. 01-2025 PRIMERO RD$21,674.80 from April 2025 and SEGUNDO RD$23,223.00 from February 2026.
The full payment is taxable at or above the limit; this is no deduction from a larger pension. -/
def taxablePension (amount : Int) (smn : Option Int) (y : Nat) : Int :=
  let p := pos amount
  match smn with
  | some s => if p < 12 * 5 * s then 0 else p
  | none =>
    let months : Int := if y ≥ 2026 then 1 else 3
    let firstSmn : Int := if y ≥ 2026 then 2167480 else 1935250
    let laterSmn : Int := if y ≥ 2026 then 2322300 else 2167480
    let firstPart := divR .down (p * months) 12
    (if p * 100 < 12 * 5 * firstSmn then 0 else firstPart) +
      (if p * 100 < 12 * 5 * laterSmn then 0 else p - firstPart)

/-- AFP annual contribution numerator over 12 * 10000; each monthly wage is capped before summing.
TSS Res. 01-2024/01-2025: AFP RD$387,050 until March 2025, RD$433,496 until January 2026,
RD$464,460 from February 2026 (Ley 87-01 art. 57: twenty national minimum salaries).
Twelve equal wage payments; explicit monthly doSmn applies in every month. -/
def afpNumerator (w : Int) (smn : Option Int) (y : Nat) : Int :=
  match smn with
  | some s => 12 * 287 * min w (12 * 20 * s)
  | none =>
    let months : Int := if y ≥ 2026 then 1 else 3
    let early : Int := if y ≥ 2026 then 433496 else 387050
    let later : Int := if y ≥ 2026 then 464460 else 433496
    287 * (months * min w (12 * early) + (12 - months) * min w (12 * later))

def person (a : Adult) (smn : Option Int) (y : Nat := 2025) (gain : Int := 0) (don : Int := 0) : Person :=
  let w := pos a.wages
  -- Ley 87-01 art. 143; TSS Res. 01-2024 SEGUNDO, 01-2025 TERCERO: cap each month's SFS wage.
  let sfsBaseScaled := match smn with
    | some s => 12 * min w (12 * 10 * s)
    | none =>
      let months : Int := if y ≥ 2026 then 1 else 3
      let early : Int := if y ≥ 2026 then 216748 else 193525
      let later : Int := if y ≥ 2026 then 232230 else 216748
      months * min w (12 * early) + (12 - months) * min w (12 * later)
  let sfsScaled := 304 * sfsBaseScaled
  let sfs := divR .down sfsScaled 120000
  let afpScaled := afpNumerator w smn y
  let afp := divR .down afpScaled 120000
  -- Ley 87-01 arts. 56, 140: employee rates 2.87% and 3.04%; keep their exact sum until the output rounding.
  let socialScaled := sfsScaled + afpScaled
  let social := divR .down socialScaled 120000
  -- f37 correction (2026-11-26): Ley 87-01 art. 15 ("Exención impositiva"; consolidated text of the Superintendencia
  -- de Bancos, July 2020, held as `do/law/ley87-01_art15_sb2020.txt`): "Las cotizaciones y contribuciones a la
  -- Seguridad Social y las reservas y rendimientos de las inversiones que generen los fondos de pensiones de los
  -- afiliados estarán exentas de todo impuesto o carga directa o indirecta." The worker's own cotizaciones (SFS and
  -- SVDS/AFP) are therefore outside the renta gravable of the wage; self-employment income is not reduced (these
  -- contributions are computed on the wage only).
  -- 2 Dec 2026: Código Tributario art. 287 i): donations to public-benefit institutions are deducted «hasta un cinco
  -- por ciento (5%) de la renta neta imponible del ejercicio»; a deduction of art. 287 is taken from business income,
  -- so `don` (the household's `charitable`) is set against the self-employment income, up to 5 % of it.
  let donDed := min (pos don) (pos a.selfEmployment * 5 / 100)
  let taxable := (w - social) + pos a.selfEmployment - donDed + taxablePension a.pension smn y + pos gain
  { sfs := sfs, afp := afp, socialScaled := socialScaled, taxable := taxable, tax := printedTax taxable }

def out (c : HouseholdLine) : Out :=
  let smn := c.int? "doSmn"
  -- CT arts. 283(3), 284, 289, 296: aggregate ordinary realised gains are already net of adjusted fiscal cost.
  -- Household totals follow the canonical split: half each for a couple, otherwise all to the sole adult.
  let gain := pos c.capitalGains
  let ps := c.adults.zipIdx.map (fun (a, i) => person a smn c.year
    (if c.isCouple then (if i == 0 then half1 gain else half2 gain) else gain)
    (don := if i == (match c.adults with | [x, y] => if y.selfEmployment > x.selfEmployment then 1 else 0 | _ => 0) then pos c.charitable else 0))
  let unsup :=
    (if smn.isNone then ["SDSS: AFP and SFS monthly wages capped before summing at TSS Res. 01-2024/01-2025 effective topes; twelve equal payments assumed (input doSmn overrides)"] else []) ++
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 then
      ["interest, dividends (withholding arts. 308, 306 bis), rents not modelled in the base PIT line"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["Pension: ordinary domestic contributory pension in twelve equal monthly payments; Ley 87-01 arts. 15, 18 exemption tested at each period's national minimum salary; other pension regimes and health-premium deductions not modelled"] else [])
  let social := divR .down (sumInts (ps.map (·.socialScaled))) 120000
  let rounding := social - sumInts (ps.map (fun p => p.sfs + p.afp))
  Out.make c "DO" "DOP" (sumInts (ps.map (·.tax))) (employeeSocial := social)
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.taxable))), Out.d "sfs" (sumInts (ps.map (·.sfs))),
      Out.d "afp" (sumInts (ps.map (·.afp))),
      Out.d "socialRoundingAdjustment" rounding,
      Out.dStr "note" "individual taxation; art. 296 scale indexed, DGII 2025 table (official secondary) with its printed fixed amounts; SDSS 3.04 % + 2.87 % (TSS, official secondary); ISR on wages after the employee's SDSS contributions (Ley 87-01 art. 15: exentas de todo impuesto)"])
    (unsupported := unsup ++ [
      "salario de Navidad (13th month) exemption (Codigo de Trabajo) not modelled"])

def country : Country := { code := "DO", name := "Dominican Republic (Codigo Tributario art. 296; DGII 2025 scale)", currency := "DOP", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- F: the printed fixed amounts against the bands: 15 % x 208,109 = 31,216.35 (printed 31,216);
   31,216.35 + 20 % x 242,794 = 79,775.15 (printed 79,776). -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 624329 = 31216
#guard sched.tax Rule.unitDown 867123 = 79775
#guard printedTax 867123 = 79774
#guard printedTax 867124 = 79776
#guard printedTax 867124 - printedTax 867123 = 2      -- the printed table jumps by 2 pesos at its own threshold

end DoTax
