import BoGlobal.PensionHealth
import TaxKernel.World

-- Copied from the vendored 1.x `BoTax/Basic.lean` by y2026/tools/pit_copy.py (namespace BoTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Bolivia 2025: Regimen Complementario al Impuesto al Valor Agregado (RC-IVA), Ley 843 Titulo II

Sources (read 2026-11-20):
* Ley 843 (Texto Ordenado), SIN compilation "Ley N° 843 ... actualizado" `sac.impuestos.gob.bo/formularios/pdf/
  1.-LEY N° 843-09-23.pdf` (Internet Archive capture 2024-08-09; 576 pages; sha256 in src/NOTES.md): arts. 19 (objeto:
  wages e), rents a), interest c) excluding dividends and term deposits, independent professions g)), 25 (contributions
  excluded), 26 ("deducir, en concepto de minimo no imponible el monto equivalente a dos salarios minimos nacionales"),
  28 ("El periodo fiscal sera mensual"), 30 ("alicuota del 13%"), 31 (VAT in invoices "como pago a cuenta").
  Reglamento D.S. 21531 art. 8 (same compilation, as modified by D.S. 24050 and D.S. 3448): pago a cuenta of 1. the IVA
  in invoices presented and 2. "la alicuota ... del IVA aplicada sobre el monto de dos (2) Salarios Minimos Nacionales";
  a balance in the taxpayer's favour is carried forward to the following months.
* D.S. 5383 of 1 May 2025 art. 7: Salario Minimo Nacional "Bs2.750.-", Disposicion Final Primera I: "efecto retroactivo
  al 1 de enero de 2025" (impuestos.gob.bo/wp-content/uploads/2025/09/DS-5383.pdf).
* Ley 065 art. 66 (quoted in the same compilation under art. 19): pensions "no constituyen hecho generador de tributos".

Unit: the individual (art. 22). The year is twelve equal months; the monthly balances in favour carry forward
(mantenimiento de valor in UFV ignored), so the year's tax is max(0, sum of monthly taxes - sum of credits).

W5 pattern A (2026-11-20): when `boEmployeeContrib` is not given, each dependent worker's SIP contributions are
computed (APS copies on aps.gob.bo, `bo/law/w5/`): Ley 065 de Pensiones (text updated to Nov 2019) art. 88 (Cotización
10 % of Total Ganado), art. 87 b) (Aporte Solidario del Asegurado 0,5 %), art. 151 a) (Comisión 0,5 %), art. 83 b)
(Prima por Riesgo Común, deducted from Total Ganado, paid until 65), art. 87 f) (Aporte Nacional Solidario: 1 % of
Total Solidario over Bs 13.000, 5 % over 25.000, 10 % over 35.000, each on the difference), glossary "Total Ganado":
"El máximo Total Ganado a efecto de la Contribución es de sesenta (60) veces el Salario Mínimo Nacional"; D.S. 778
(Reglamento de contribuciones, 2011) annex table: Riesgo Común 1,71 % (under 65 only), Comisión 0,50 %, and art.
(II-III) the ANS on the Total Ganado without the 60-SMN cap. So 12,71 % (11 % from 65) of the monthly wage up to
60 x 2.750 = Bs 165.000, plus the ANS; deducted under Ley 843 art. 25 as before. A given `boEmployeeContrib` still wins;
`"w5Contrib": false` restores the earlier default (0). The owner update below applies Ley 1582 art. 2 II from 2024; no indexed annual threshold is introduced.
-/

namespace BoTax26
open TaxKernel

-- Y2026: SMN 2026 Bs 3 300 (D.S. 5516 of 13.1.2026, from 1.1.2026; SIN Ley 843 T.O. al 31.10.2026), builder B5
/-- Salario Minimo Nacional 2026 = Bs 3.300 (Y2026 copy). -/
def smn : Int := 3300
-- Y2026: D.S. 21531 art. 8 c) 2 as modified by D.S. 5383 (1.5.2025), Disposicion Adicional Unica: the IVA rate
-- "aplicada sobre el monto de un (1) Salario Minimo Nacional" (all of 2026)
def creditSMNs : Int := 1
/-- Ley 843 art. 30: "la alicuota del 13% (trece por ciento)". -/
def rcivaRate : Int := 1300
/-- Ley 843 art. 26 I: minimo no imponible of two SMN a month for employees. -/
def mniSMN : Int := 2
/-- Bono Juancito Pinto (2026: Bs 300/year per eligible school-age child, national level).
Legal basis: Decreto Supremo N° 28899 (26 October 2006) arts. 1–2, official Ministerio de Educación PDF
`https://www.minedu.gob.bo/files/ministerio-educacion/Creacion-Unidad-Ejecutora-DSN-28899.pdf`
(SHA256 `67f62ef553fd75b81f1396591ce40ff42dfc950093eb737ef2024d29c40215d9`):
Art. 1 I: "Instituir el subsidio de incentivo a la permanencia escolar denominado 'Bono Juancito Pinto'";
Art. 2 I: "como incentivo a la matriculación, permanencia y culminación del año escolar ... en las unidades
educativas públicas de todo el territorio nacional."
2026 amount & scope: Ministerio de Educación official release (26 October 2026),
`https://www.minedu.gob.bo/index.php?option=com_content&view=article&id=8504:bonojp-beneficia-2-2-mill-estudiantes&catid=182&Itemid=854`
(SHA256 `a7e2371a5758becc2c6584a8fdc515db25e4548392951c873e5f9175986ad3db`):
"El Gobierno nacional iniciará el pago del Bono Juancito Pinto 2026 el lunes 26 de octubre, con un monto
incrementado de Bs 200 a Bs 300 por estudiante, un aumento del 50%" and
"dirigido a estudiantes matriculados como efectivos en unidades educativas fiscales y de convenio de los
niveles de primaria y secundaria del Subsistema de Educación Regular."
Compulsory primary (6 years, ages 6–11) and secondary (6 years, ages 12–17) levels: Ley N° 070 de la Educación
(20 December 2010) arts. 1, 13, 14. Tax-exempt (outside RC-IVA object, Ley 843 art. 19, T.O. 31/10/2026).
Conditions:
- Regular-education primary/secondary age (6–17): modelled.
- Resident in national territory: input flag `nonResident` (default false).
- Fiscal or convenio school vs private school: input flag `boPrivateSchool` (default false = fiscal/convenio).
- Effective enrolment/attendance, registered collector, students aged 18–20 still in school, and special
  education (Educación Especial fiscal/convenio, any age): not modelled. -/
def bonoJuancitoPintoPerChild : Int := 300

structure Person where
  baseYear : Int
  taxBeforeCredits : Int
  creditSMN : Int
  creditInvoices : Int
  wageTax : Int
  indepTax : Int
  deriving Repr

/-- One person. `contrib` = annual employee social-security contributions (Ley 843 art. 25: excluded from the base);
`invoices` = annual value of invoices presented (VAT credit at 13 %, D.S. 21531 art. 8 c) 1). -/
def person (wage se rent contrib invoices : Int) : Person :=
  let isEmployee := wage > 0
  -- D.S. 21531 art. 8 a)-b), operative in 2026: "La diferencia entre los ingresos
  -- y las deducciones ... constituye la base"; retain fractional monthly values.
  -- Official SIN compilation 31 October 2026:
  -- https://www.impuestos.gob.bo/wp-content/uploads/2026/11/1.-LEY-N%C2%B0-843-10-26.pdf
  -- SHA256 0214cc99697f77fa8b51d4531e3c6bc36dc061518da16ff745adedbf1e813c92.
  -- Equal-month annual ordinary dependent wages; diplomatic additional deduction not modelled.
  let baseYear := if isEmployee then pos (pos wage - pos contrib - 12 * mniSMN * smn) else 0
  let taxBefore := divR .halfUp (baseYear * rcivaRate) BP
  -- Y2026: the credit on creditSMNs (1) SMN, the minimum (art. 26 I) stays mniSMN (2) SMN
  let creditSMN := if isEmployee then 12 * divR .halfUp (creditSMNs * smn * rcivaRate) BP else 0
  let creditInv := divR .halfUp (pos invoices * rcivaRate) BP
  let wageTax := pos (taxBefore - creditSMN - creditInv)
  let indepTax := divR .halfUp ((pos se + pos rent) * rcivaRate) BP
  { baseYear, taxBeforeCredits := taxBefore, creditSMN, creditInvoices := creditInv, wageTax, indepTax }

/-- W5 pattern A: monthly employee SIP contributions on a monthly Total Ganado `m` (Bs), by age. -/

/- Owner parameter update (generated from owners/BO/PENSION_INPUTS.json).
Ley 1582 (1 October 2024), art. 2 II, Ley 065 art. 87(f):
"uno coma quince por ciento (1,15%)" above "Bs13.000.-";
"cinco coma setenta y cuatro por ciento (5,74%)" above "Bs25.000.-";
"once coma cuarenta y ocho por ciento (11,48%)" above "Bs35.000.-";
each on the positive difference. Final second: "a partir de la gestión 2024".
Official APS PDF: https://www.aps.gob.bo/documentos/webdocs/DJ/normativa/pensiones/Ley_1582.pdf
SHA256 2bc897fb178ccc394ab8f0dc21c16bd4e3b7bf8c349453cdae0005a4c52d51fc.
Same national rule in 2025 and 2026. DS778 art6III: ANS on uncapped Total Ganado;
the existing dependent-wage scope is retained; other Total Solidario income not computed.
The old 2019 paragraphs below/above describe the earlier source, superseded here. -/
def sipMonthly (m : Int) (age : Nat) : Int :=
  let tg := min (pos m) (60 * smn)
  let rate : Int := if age ≥ 65 then 1100 else 1271
  let ans := divR .halfUp (115 * pos (m - 13000) + 574 * pos (m - 25000) + 1148 * pos (m - 35000)) BP
  divR .halfUp (rate * tg) BP + ans

/-- D.S. 778 art. 6 II-III: "deducir y retener del Total Ganado"; ANS uses
uncapped Total Ganado. Ley 1582 art. 2 II: "porcentajes aplicados sobre el Total
Solidario", each difference "cuando ... sea positiva"; final second: from 2024,
including 2025 and 2026. Above the function, the three operative rates/amounts are quoted.
The DS 778 annex gives "Cotización Mensual 10%", "Aporte Solidario del Asegurado
0,50%", "Comisión 0,50%", "Prima por Riesgo Común 1,71%" (under age 65).
Official DS 778, 26 January 2011:
https://www.aps.gob.bo/documentos/webdocs/DJ/normativa/pensiones/PRINCIPALES/DS_778.pdf
SHA256 5749e6fd4bb470f8a21cd2e1c86e3ec79abb54f4003e2a997cff73e12fdafc3e.
Equal-month annual dependent wages: retain percentage precision to whole-BOB output;
monthly wage truncation and monthly whole-BOB rounding discard part of the Total Ganado.
Existing age/rate/cap scope retained; pensioner contribution elections and other
Total Solidario income are not modelled. -/
def sipAnnual (w : Int) (age : Nat) : Int :=
  let tg := min (pos w) (12 * 60 * smn)
  let rate : Int := if age ≥ 65 then 1100 else 1271
  let ansNumerator := 115 * pos (w - 12 * 13000) + 574 * pos (w - 12 * 25000) + 1148 * pos (w - 12 * 35000)
  divR .halfUp (rate * tg + ansNumerator) BP

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sipMonthly 10000 40 = 1271 ∧ sipMonthly 30000 40 = 3813 + 483 ∧ sipMonthly 200000 40 = 25166 + 31138
#guard sipMonthly 10000 70 = 1100

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  /- W5 review pass 2 (sweep P2-6): the household-total employee contribution is allotted to the adults in
  proportion to their wages (each person's own contribution is deducted from that person's income); it was halved, which
  gave a one-earner couple half its deduction. Halves only when nobody has wages. -/
  let socW : List Int := c.adults.map (fun a => pos a.wages)
  let wsumS := sumInts socW
  let socBy (x : Int) (i : Nat) : Int :=
    if n ≤ 1 then x else if wsumS = 0 then (if i = 0 then half1 x else half2 x)
    else if i = 0 then x - divR .down (x * socW.getD 1 0) wsumS else divR .down (x * socW.getD 1 0) wsumS
  let shW := fun (x : Int) => if n == 2 then [socBy x 0, socBy x 1] else [x]
  let w5 := (c.bool? "w5Contrib").getD true
  let given := c.int? "boEmployeeContrib"
  let statC : List Int := c.adults.map fun a => if a.wages > 0 then sipAnnual (pos a.wages) a.age else 0
  let contrib := match given with
    | some x => x
    | none => if w5 then sumInts statC else 0
  let contribBy : List Int := match given with
    | some x => shW x
    | none => if w5 then statC else shW 0
  let inv := (c.int? "boInvoices").getD 0
  let rows := (((c.adults.zip (sh c.rentalIncome)).zip contribBy).zip (sh inv))
  let ps := rows.map fun (((a, r), k), i) => person a.wages a.selfEmployment r k i

  -- Ley 843 art. 19 c): "Los provenientes de la colocación de capitales";
  -- art. 30: "13% (trece por ciento)". D.S. 21531 art. 6 limits the wage
  -- deduction to employment; art. 9 c) 2 gives "dos (2) Salarios Mínimos
  -- Nacionales, por cada mes" to quarterly declarers. Same clauses in 2025/2026.
  -- Official SIN September 2023 compilation (held capture 9 August 2024):
  -- https://sac.impuestos.gob.bo/formularios/pdf/1.-LEY%20N%C2%B0%20843-09-23.pdf
  -- SHA256 b206b8a2ef43bb0fa2aee27c8f0406fb4f9ccc7a301ec656fa8241fe8a3ae660.
  -- Official SIN compilation updated 31 October 2026:
  -- https://www.impuestos.gob.bo/wp-content/uploads/2026/11/1.-LEY-N%C2%B0-843-10-26.pdf
  -- SHA256 0214cc99697f77fa8b51d4531e3c6bc36dc061518da16ff745adedbf1e813c92.
  -- Default interest is ordinary domestic capital income. Article 19 c) exclusions
  -- require boInterestExempt or a qualified boTaxableInterest amount; early
  -- redemption is taxable. IUE income and foreign-source classification are inputs.
  -- Art. 9 a): "aportes a la seguridad social efectivamente pagados en plazo";
  -- boIndependentContrib and boIndependentVAT are eligible annual amounts.
  -- Art. 9 c) 1: invoices "a nombre del contribuyente", within "ciento veinte
  -- (120) días". boIndependentInvoices supplies qualified invoice values;
  -- boInvoices is used here only when there are no wages, preventing reuse.
  -- Aggregate income/expenses belong to the first adult unless boIndependentOwner=1;
  -- boIndependentShared certifies equal shares. Eligibility/ownership are input facts.
  -- Equal monthly income retained; actual filing dates, invoice verification,
  -- other ownership splits, additional invoice credits and UFV are not computed.
  let taxableInterest := if (c.bool? "boInterestExempt").getD false then 0 else
    min (pos c.interest) (pos ((c.int? "boTaxableInterest").getD c.interest))
  -- D.S.21531 arts.12/13, both 2025 and 2026: "a quienes no acrediten"
  -- NIT, "monto total del pago, sin lugar a deducción alguna"; Ley843
  -- art.30: "13% (trece por ciento)". Same art.12 in the official SIN
  -- September2023 (held9August2024) and 31October2026 copies cited above.
  -- boInterestDomesticInstitution certifies a domestic legal/institutional
  -- payer and resident individual recipient; boInterestNITPresented=false
  -- certifies that the recipient did not establish NIT registration.
  -- Absent facts retain the declarer route; NIT=true also retains it.
  -- Qualified art.19(c) exclusions are applied before either route.
  let withheldInterest := if
      (c.bool? "boInterestDomesticInstitution").getD false &&
      c.bool? "boInterestNITPresented" == some false then taxableInterest else 0
  let declaredInterest := taxableInterest - withheldInterest
  let interestWithholding := divR .halfUp (withheldInterest * rcivaRate) BP
  let independentContrib := pos ((c.int? "boIndependentContrib").getD 0)
  let independentVAT := pos ((c.int? "boIndependentVAT").getD 0)
  let independentInvoices := pos ((c.int? "boIndependentInvoices").getD
    (if wsumS = 0 then inv else 0))
  let otherShare := fun (x : Int) =>
    if (c.bool? "boIndependentShared").getD false then sh x
    else if n = 2 then
      if (c.int? "boIndependentOwner").getD 0 = 1 then [0, x] else [x, 0]
    else [x]
  let independent : List (Int × Int × Int) := (c.adults.zipIdx).map fun (a, i) =>
    let feeRent := pos a.selfEmployment + pos ((otherShare c.rentalIncome).getD i 0)
    let gross := feeRent + (otherShare declaredInterest).getD i 0
    -- D.S. 21531 art. 9 a): IVA "aplicable a las mismas"; ordinary bank
    -- interest is not reduced by VAT paid on fee or rental receipts (2025/2026).
    let vatReduction := min feeRent ((otherShare independentVAT).getD i 0)
    let taxable := pos (gross - vatReduction -
      (otherShare independentContrib).getD i 0)
    let before := divR .halfUp (taxable * rcivaRate) BP
    let creditSMN := if gross > 0 then divR .halfUp (12 * 2 * smn * rcivaRate) BP else 0
    let creditInvoices := divR .halfUp ((otherShare independentInvoices).getD i 0 * rcivaRate) BP
    (before, creditSMN, pos (before - creditSMN - creditInvoices))
  -- DS5301 art.49 (2January2025), official SIN31October2026 pp83-84:
  -- "los Agentes de Bolsa deben proceder con la retención"; Ley843art30
  -- "13% (trece por ciento)". Same charging provision in 2025 and 2026.
  -- URL/hash: official SIN October2026 compilation cited above.
  -- boListedShareBrokerRciva certifies a resident individual outside IUE,
  -- a domestic broker/exchange sale after DS5301 entered force, an ordinary
  -- share outside the special instrument exclusions, and the legal gain base.
  -- Aggregate gains and typed sales are distinct receipts under the contract.
  let listedShareBrokerGain := if (c.bool? "boListedShareBrokerRciva").getD false
    then pos c.capitalGains else 0
  let listedShareBrokerTax := divR .halfUp (listedShareBrokerGain * rcivaRate) BP
  let pensionHealth := BoGlobal.pensionHealthAdditional c
  let bjpPrivateSchool := (c.bool? "boPrivateSchool").getD false
  let bjpNonResident := (c.bool? "nonResident").getD false
  let bjpEligibleChildren : Int :=
    if bjpPrivateSchool || bjpNonResident then 0
    else Int.ofNat (c.children.filter (fun ch => 6 <= ch.age && ch.age <= 17)).length
  let bonoJuancitoPinto : Int := bjpEligibleChildren * bonoJuancitoPintoPerChild
  let unsup :=
    (if given.isNone && w5 then ["SIP contributions computed (Ley 065, D.S. 778): monthly wage = annual / 12; ANS rates and thresholds: Ley 1582 art. 2 II, from 2024"] else
     ["employee SIP outside the computed wage profile uses boEmployeeContrib (annual wage contribution total); paid independent contributions use boIndependentContrib separately"]) ++ [
     "invoice credit (D.S. 21531 art. 8 c) 1, plus the 20 % extra for Bolivian-made goods of D.S. 5503 from December 2025) needs boInvoices; taken as 0",
     "credit D.S. 21531 art. 8 c) 2: 13 % of 1 SMN (Bs 3 300) a month in 2026 (D.S. 5383 disposicion adicional unica; SMN D.S. 5516 of 13.1.2026); detail credit13pct2SMN holds this credit",
     "balance in favour at the year end carries to the next year (not refunded); UFV maintenance of value ignored"] ++
    (if c.interest != 0 then ["interest: ordinary domestic income taxed under Ley 843 art. 19 c); qualified exclusions use boInterestExempt/boTaxableInterest; quarterly credits and paid contributions follow D.S. 21531 art. 9; boInterestDomesticInstitution=true with boInterestNITPresented=false certifies art.12 gross withholding, without declarer credits"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: RC-IVA under Ley 843 art. 19 g) and D.S. 21531 art. 9; qualified VAT, paid social-contribution and invoice values use boIndependentVAT, boIndependentContrib and boIndependentInvoices; equal monthly income; ordinary professional IT is reported separately in global mode (Ley843arts72-77/DS21532arts4,7), with gross/regime/exemption/IUE facts"] else []) ++
    (if c.rentalIncome != 0 then ["rent: RC-IVA under Ley 843 art. 19 a) and D.S. 21531 art. 9; qualified VAT deductions and invoice credits require input amounts; equal monthly income; IT not computed"] else []) ++
    (if c.capitalGains != 0 then
      if (c.bool? "boListedShareBrokerRciva").getD false then ["capitalGains: certified domestic broker RC-IVA gain, DS5301art49/Ley843art30; resident private investor outside IUE and special instrument exclusions"]
      else ["capitalGains: not modelled; domestic broker/private-investor gain classification requires boListedShareBrokerRciva"]
     else []) ++
    (if !c.children.isEmpty then
      ["Bono Juancito Pinto (2026: Bs 300/student, D.S. 28899 arts. 1-2 & MINEDU 26.10.2026): modelled for ages 6-17 (Ley 070 arts. 13-14) assuming resident fiscal/convenio enrolment unless boPrivateSchool=true or nonResident=true; students aged 18-20, special education and attendance/registration checks not modelled"]
     else [])
  Out.make c "BO" "BOB" (sumInts (ps.map (·.wageTax)) + sumInts (independent.map fun p => p.2.2) + interestWithholding + listedShareBrokerTax)
    (employeeSocial := pos contrib + independentContrib + pensionHealth) -- Ley 065 arts. 60/67; D.S. 822 arts. 32/33.
    (benefits := bonoJuancitoPinto) -- D.S. 28899 arts. 1-2; MINEDU 26.10.2026 (2026: Bs 300/eligible student).
    (detail := [Out.d "bonoJuancitoPinto" bonoJuancitoPinto,
                Out.d "bjpEligibleChildren" bjpEligibleChildren,
                Out.d "pensionHealthAdditional" pensionHealth,
                Out.d "interestTaxable" taxableInterest,
                Out.d "interestWithheld" withheldInterest,
                Out.d "interestWithholding" interestWithholding,
                Out.d "listedShareBrokerGain" listedShareBrokerGain,
                Out.d "listedShareBrokerTax" listedShareBrokerTax,
                Out.d "independentTaxBeforeCredits" (sumInts (independent.map (·.1))),
                Out.d "independentCreditSMN" (sumInts (independent.map fun p => p.2.1)),
                Out.d "taxableIncome" (sumInts (ps.map (·.baseYear))),
                Out.d "taxBeforeCredits" (sumInts (ps.map (·.taxBeforeCredits))),
                Out.d "credit13pct2SMN" (sumInts (ps.map (·.creditSMN))),
                Out.d "creditInvoices" (sumInts (ps.map (·.creditInvoices))),
                Out.dStr "dividends" "not object of the RC-IVA (Ley 843 art. 19 c: 'No estan incluidos los dividendos')",
                Out.dStr "pensions" "not subject to income tax (Ley 065 art. 66); health deductions follow arts. 60/67 and D.S. 822", Out.d "smn" smn])
    (unsupported := unsup)

def country : Country :=
  { code := "BO", name := "Bolivia (RC-IVA, Ley 843 Titulo II)", currency := "BOB", year := "2026", compute := out }

/- With no invoices and no contributions, a monthly wage of four SMN (Bs 11.000) pays nothing: 13 % of 2 SMN of base
is cancelled by the 13 % of 2 SMN credit. -/
-- Y2026: 2026 values: base 11 000 - 2 x 3 300 = 4 400 a month, 13 % = 572, less 429 (13 % of 1 SMN): 143 a month
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person (12 * 11000) 0 0 0 0).wageTax == 1716
#guard (person (12 * 11100) 0 0 0 0).wageTax == 1872

-- provenance: statute (DS 778 annex: "Cotización Mensual 10%", "Aporte Solidario del Asegurado 0,50%", "Comisión 0,50%", "Prima por Riesgo Común 1,71%" under age 65; from 65 the 1.71 % premium falls away: 11 %; 2026 in force)
-- monthly 12,345, age 65: 12,345 * 11 % = 1,357.95 -> 1,358; age 64: 12,345 * 12.71 % = 1,569.05 -> 1,569 (below Bs 13,000, no ANS).
#guard sipMonthly 12345 65 = 1358
#guard sipMonthly 12345 64 = 1569
-- annual 123,457, age 65: 123,457 * 11 % = 13,580.27 -> 13,580; age 64: 123,457 * 12.71 % = 15,691.38 -> 15,691 (below 12 * 13,000, no ANS).
#guard sipAnnual 123457 65 = 13580
#guard sipAnnual 123457 64 = 15691

end BoTax26
