import ClGlobal.Social
import ClGlobal.Y2026.Pit.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# CL 2026: employer contributions (2200) (builder 5, research c2025/cl.json entry 18)
* Ley 19.728 art. 5 b): 2,4 %, unchanged (LeyChile version from 1.6.2026 read by research).
* Ley 21.735 art. cuarto transitorio b): "A partir del primer dia del mes decimo septimo siguiente al de la publicacion
  de esta ley, la tasa de cotizacion sera de 3,5%": 1,0 % to July 2026, 3,5 % from 1.8.2026.
* Separate SIS (Superintendencia de Pensiones capture 27.1.2026): 1,54 % from January 2026 (February to
  July not captured: 1,54 % assumed, B). Ley 21.735 art. octavo transitorio: «sustituirá la cotización que establece
  el decreto ley N° 3.500, de 1980, para tal efecto» starting 1.8.2026; the new employer contribution finances SIS.
* DL 3.500 art. 16 and Ley 19.728 art. 6: annual indexed UF ceilings, adjusted only on a positive real-wage-index
  variation; the official SP notices establish provisional January and definitive February ceilings for 2026. Exact
  Spanish quotes and amounts sit beside the copied parameters. SII daily UF is the last day before each contribution-
  payment month; values are from SII uf2025.htm and uf2026.htm.
  ClGlobal/Y2026/Pit/Params.lean.
-/

namespace ClGlobal.Y2026.Social
open TaxKernel TaxKernel.Global AmerCommon ClGlobal ClGlobal.Social

def afpCap26 (i : Nat) : Int := ClTax26.ufCap (ClTax26.topeUFTenthsOfMonth i) (ClTax26.at! ClTax26.ufPrev i)
def afcCap26 (i : Nat) : Int := ClTax26.ufCap (ClTax26.topeAFCOfMonth i) (ClTax26.at! ClTax26.ufPrev i)
def contribs26 : List EmpContrib :=
  [{ name := afcName, key := .afc, cap := afcCap26, rates := [(0, 240)],
     statute := "Ley 19.728 art. 5 b), 6; 2026 official SP notices 16885/16921 set the month-specific AFC cap" },
   { name := sisName, key := .sis, cap := afpCap26, rates := [(0, 154), (7, 0)], -- Ley 21.735 art. octavo transitorio
     statute := "DL 3.500 art. 16, 59; 2026 pension cap from SP notices 16885/16921; separate SIS replaced from August under Ley 21.735 art. octavo transitorio" },
   { name := l21735Name, cap := afpCap26, rates := [(0, 100), (7, 350)],
     statute := "Ley 21.735 art. cuarto transitorio b); DL 3.500 art. 16; 2026 monthly cap from official SP notices 16885/16921" }]
/-- Current2026 art5(b) employer unemployment rates on the representative company payroll.
The private2025year selects the existing company calculation; caps use the 2026 official SP ceilings and SII UF values. -/
def employer26 : Family :=
  { empF contribs26 with
    run := fun args g p =>
      if g.entity == .company then
        (empCharges contribs26 { g with year := 2025 }).map fun ch =>
          { ch with statute := ch.statute ++ ";2026: currentLey19728art5(b)2.4%indefinite/3%fixed/domestic read in officialLeyChile2026-11-01 version. Representativeuniformclassification andequalannualworkerpay; caps use the official 2026 SP notices and prior-month-end SII UF. SIS,retirement andaccident contributions oncompanypayroll notcomputed." }
      else (empF contribs26).run args g p }

/-!
### 2026 independent workers (2300 honorarios: health 7 % and basic individual AFP 10 %)
Sources held in `exchange/law/CL/`:
* DL 3.500 art. 17 (SUSESO `https://www.suseso.cl/612/w3-propertyvalue-185068.html`, 2026-11-27, sha256 `a9a229e1b747c94378acb2a8374fe22d2c92b89d7d109264aac215f22c15571b`):
  «Los trabajadores afiliados al Sistema, menores de 65 años de edad si son hombres, y menores de 60 años de edad si son mujeres, estarán obligados a cotizar en su cuenta de capitalización individual el 10 por ciento de sus remuneraciones y rentas imponibles.»
* DL 3.500 art. 89 (SUSESO `https://www.suseso.cl/612/w3-propertyvalue-185328.html`, 2026-11-27, sha256 `5583f8fe11dc1960ee41d76dbbd8bffaa16420cbfbdc04bf0baa28214f33b0fa`):
  mandatory affiliation for independent workers earning LIR art. 42 N° 2 income.
* DL 3.500 art. 90 inc. 1 (SUSESO `https://www.suseso.cl/612/w3-propertyvalue-184796.html`, 2026-11-27, sha256 `a956eaa393ba7e2215c5d44f5699222a5de36670c64c23bfd5e869b0617a854f`):
  «La renta imponible será anual y corresponderá al 80% del conjunto de rentas brutas gravadas por el artículo 42, N°2, de la Ley sobre Impuesto a la Renta, obtenida por el afiliado independiente en el año calendario anterior a la declaración de dicho impuesto, la que no podrá ser inferior a cuatro ingresos mínimos mensuales, ni superior al producto de multiplicar 12 por el límite máximo imponible establecido en el inciso primero del artículo 16, para lo cual la unidad de fomento corresponderá a la del último día del mes de diciembre.»
* DL 3.500 art. 92 (SUSESO `https://www.suseso.cl/612/w3-propertyvalue-184803.html`, 2026-11-27, sha256 `4bf4ba29943b74f3f51b5d4e3d9dca30eb9f85609e8e0a64961b5c2e941aff58`):
  «Los trabajadores independientes que en el año respectivo perciban rentas de las señaladas en el inciso primero del artículo 90, estarán afectos a las cotizaciones que se establecen en el Título III y a un siete por ciento destinado a financiar prestaciones de salud las que se enterarán en el Fondo Nacional de Salud, cuando correspondan.»
* IMM 2026, Ley 21.830 (Dirección del Trabajo `https://www.dt.gob.cl/portal/1628/w3-article-60141.html`, 2026-11-27, sha256 `d6dcef222bdab257b0a03bc4c6abc544004167330f4f11cb56160c07b0e658ae`):
  «A contar del 01 de mayo de 2026 el Ingreso Mínimo Mensual es de: $553.553 para trabajadores mayores de 18 años y de hasta 65 años.»
  Annual gross floor (5 IMM, giving 4 IMM on the 80% taxable base): `5 * 553553 = 2,767,765` CLP (year in force: 2026).
* Annual ceiling 2026: `12 * 90.0 UF` (Res. Ex. SP 16921, `ClTax26.topeUFTenthsOfMonth 1 == 900`) × UF of 9 Dec 2026 (`41.501,94` CLP, last published SII value in `https://www.sii.cl/valores_y_fechas/uf/uf2026.htm`, 2026-11-28, sha256 `622a15f1481bdb1fc5b26c1d59699b83d1201187dad8c94839735f75ff0e986c`, matching `ClGlobal.Y2026.Capital.ufDec31C26 := 4150194`) = `44,822,095` CLP (year in force: 2026).
* Ley 21.133 art. 2 transitorio (Subsecretaría de Previsión Social `https://previsionsocial.gob.cl/wp-content/uploads/2026/05/05-FICHA-QUE-DICE-LA-LEY.pdf`, May 2026, fetched 2026-11-27, sha256 `d69743e5ac5d1cc661ee0e5a67cd311356addb27f9f847dd0691abaa2a4d9357`):
  Age cut-off «menos de 55 años en el caso de los hombres y menos de 50 años en el caso de las mujeres al 1 de enero de 2018» (2026: women < 58, men < 63; modelled conservatively as `age < 58` absent sex input). Partial coverage election («GRADUALIDAD DE COTIZACIÓN PARA SALUD Y PENSIONES»): Operación Renta 2027 (2026 honorarios) = 90%.
Conditions: gross honorarios >= 5 IMM (modelled), annual ceiling 12 * 90.0 UF (modelled), age < 58 (modelled conservatively; men 58-62 not modelled), partial coverage election (input flag `clIndependentPartial`), legacy pension regime exclusion (input flag `clIndependentLegacyRegime`), mixed wages/pension cap interaction (not modelled; gated off via `wages == 0 && pension == 0`), AFP commissions/SIS/SANNA/Ley 16.744 (not modelled).
-/

/-- UF of 9-12-2026 in centavos (SII uf2026.htm, matching `ClGlobal.Y2026.Capital.ufDec31C26`). -/
def ufDec31C26Local : Int := 4150194

/-- Annual taxable-base ceiling for 2026 independent workers: 12 * 90.0 UF * UF(Dec 2026) = 44,822,095 CLP. -/
def independentCap26 : Int := divR .halfUp (12 * ClTax26.topeUFTenthsOfMonth 1 * ufDec31C26Local) 1000

/-- 2026 independent-worker annual taxable base in centavos (DL 3.500 art. 90; Ley 21.830 IMM $553.553; Ley 21.133 90% partial election for Operación Renta 2027). -/
def independentHealthBaseCents26 (fees : Int) (partialCoverage : Bool) : Int :=
  if fees < 2767765 then 0 else -- 5 * $553.553 (Ley 21.830 IMM from May 2026; 80% base = 4 IMM = $2.214.212).
  let covered := min (fees * 80) (independentCap26 * 100) -- DL 3.500 art. 90: 80% of gross honorarios capped at 12 * 90.0 UF.
  if partialCoverage then covered * 90 / 100 else covered -- Ley 21.133 art. 2 transitorio: 90% for 2026 income (Operación Renta 2027).

def soleIndependentProfile26 (adult : Adult) : Bool :=
  adult.wages == 0 && adult.pension == 0 && adult.age < 58

def independentHealth26 : Family :=
  { name := "2300 cotizaciones de trabajadores independientes (honorarios)", covers := [.sscSelf], run := fun args g _ =>
      if g.entity != .household || g.year != 2026 then [] else
      let records := TaxKernel.K.«adults».arr g.household.raw
      g.household.adults.zipIdx.flatMap fun (adult, index) =>
        let record := records.getD index .null
        if !soleIndependentProfile26 adult || TaxKernel.K.«clIndependentLegacyRegime».bool record false then [] else
        let basis := independentHealthBaseCents26 adult.selfEmployment (TaxKernel.K.«clIndependentPartial».bool record false)
        if basis == 0 then [] else
        let event := s!"adult {index + 1}"
        let base := divR .halfUp basis 100
        let health := flatCharge .sscSelf "Cotizacion legal de salud (honorarios)" (divR .halfUp (basis * 7) 10000) -- DL 3.500 art. 92: «un siete por ciento destinado a financiar prestaciones de salud».
          (event := event) (level := .social) (base := base)
          (statute := "DL 3.500 arts. 89, 90, 92 and 92 I; Ley 21.133 art. 2 transitorio (Operacion Renta 2027, 2026 honorarios); full coverage unless partial 90% elected")
        -- 2 Dec 2026: DL 3.500 arts. 90, 92, 92 F and Ley 21.133 (transitorios): with full
        -- coverage the contributions are paid out of the year's retention on gross honorarios (15,25 % for 2026) in the order
        -- SIS, ATEP (Ley 16.744, 0,90 %) and Ley SANNA (0,03 %), health, pension; what the retention does not cover of
        -- the pension contribution is not owed. So beyond health 7 % and pension 10 % the worker bears the SIS, ATEP and
        -- SANNA contributions (1,49 % + 0,93 % of the base) up to the retention, never more than the retention in all.
        let rest : Int := if TaxKernel.K.«clIndependentPartial».bool record false then 0 else
          pos (min (divR .halfUp (pos adult.selfEmployment * 1525) 10000 - divR .halfUp (basis * 7) 10000 - divR .halfUp (basis * 10) 10000)
            (divR .halfUp (basis * 242) 1000000))
        [health] ++ (if args.contains "--oecd" then [] else
          [flatCharge .sscSelf "Cotizacion obligatoria a cuenta individual AFP (honorarios)" (divR .halfUp (basis * 10) 10000) -- DL 3.500 art. 17 inc. 1: «en su cuenta de capitalización individual el 10 por ciento de sus remuneraciones y rentas imponibles».
            (event := event) (level := .social) (base := base)
            (statute := "DL 3.500 arts. 17, 89, 90 and 92; Ley 21.133 art. 2 transitorio (Operacion Renta 2027, 2026 honorarios); basic individual AFP contribution, excluding commissions and insurance")]) ++
          (if rest == 0 || args.contains "--oecd" then [] else
            [flatCharge .sscSelf "Cotizaciones SIS, ATEP y Ley SANNA con cargo a la retencion (honorarios)" rest
              (event := event) (level := .social) (base := base)
              (statute := "DL 3.500 arts. 90, 92, 92 F; Ley 21.133 arts. transitorios (retencion 15,25 % de los honorarios brutos); Ley 16.744; Ley 21.063")]) }

def independentHealthNotes26 (g : CanonGlobal) : List String :=
  when (g.entity == .household && g.household.adults.any fun adult => adult.selfEmployment > 0)
    "2026 honorarios: legal health (7%) and basic AFP (10%) are separate lines for ordinary independent workers under age 58 with no wages or pension (floor 5 IMM = $2,767,765; cap 12 * 90.0 UF at Dec 2026 UF = $44,822,095). The AFP amount is excluded in --oecd mode. Adult clIndependentPartial selects 90% partial coverage (Operacion Renta 2027); clIndependentLegacyRegime excludes legacy schemes. Mixed wage/pension cap interactions, men aged 58-62, AFP commissions, SIS, SANNA, and Ley 16.744 are not modelled."

def families : List Family := [employer26, independentHealth26]
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  ((empNotes g).filter fun n => !n.startsWith "employer contributions (2200) on a company")
  ++ when (g.entity == .company) "2026companypayroll: unemployment insurance only; equalannualwages anduniformfinalclassification/exemption. SIS,Law21735retirement andaccident contributions notcomputed; 2026 statutory caps and SII UF are modelled."
  ++ when (g.household.adults.any fun a => 0 < a.wages) "2026 contribution inputs spread each adult's annual wages equally over 12 months; separate apportionment among multiple employers and public-sector opt-in allowances are not modelled."
  ++ independentHealthNotes26 g

-- January/February figures are quoted at their parameter definitions; UF array is Dec 2025-Nov 2026.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ClTax26.topeUFTenthsOfMonth 0 == 899 && ClTax26.topeUFTenthsOfMonth 1 == 900
#guard ClTax26.topeAFCOfMonth 0 == 1351 && ClTax26.topeAFCOfMonth 1 == 1352
#guard ClTax26.ufPrev.head! == 3972796 && ClTax26.ufPrev.getLast! == 4143989
#guard afpCap26 0 == 3571544 && afpCap26 1 == 3573546
#guard afcCap26 0 == 5367247 && afcCap26 1 == 5368261
-- The 2025 key remains on 87.8 UF AFP/health and 131.8/131.9 UF AFC.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ClTax.topeUFTenths == 878 && ClTax.topeAFCOfMonth 0 == 1318 && ClTax.topeAFCOfMonth 1 == 1319
#guard ClTax.ufPrev.head! == 3841669 && ClTax.ufPrev.getLast! == 3964359
-- Boundaries: pension/health deductions saturate above the cap; AFC reaches its own higher cap.
#guard (ClTax26.wageContrib 0 (afpCap26 0 - 10000) 0).1 != (ClTax26.wageContrib 0 (afpCap26 0) 0).1
#guard (ClTax26.wageContrib 0 (afpCap26 0) 0).1 == (ClTax26.wageContrib 0 (afpCap26 0 + 10000) 0).1
#guard (ClTax26.wageContrib 0 (afcCap26 0 - 10000) 0).2.2 != (ClTax26.wageContrib 0 (afcCap26 0) 0).2.2
#guard (ClTax26.wageContrib 0 (afcCap26 0) 0).2.2 == (ClTax26.wageContrib 0 (afcCap26 0 + 10000) 0).2.2
-- 2026, 1 000 000 a month: separate SIS 7 x 15 400 = 107 800; Ley 21.735 7 x 10 000 + 5 x 35 000 = 245 000
-- (2025: 192 900 and 50 000); cesantia 288 000 both years; 5 000 000 a month: per-month formula (cl18_patch.py)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((contribs26.find? (fun c => c.name == sisName)).map (fun c => (yearContrib 12000000 c.cap c.rates).2)) == some 107800
#guard (yearContrib 12000000 afpCap26 [(0, 100), (7, 350)]).2 == 245000
#guard (yearContrib 12000000 afcCap26 [(0, 240)]).2 == 288000
#guard ((contribs26.find? (fun c => c.name == sisName)).map (fun c => (yearContrib 60000000 c.cap c.rates).2)) ==
  some ((List.range 7).foldl (fun total month => total + divR .halfUp (afpCap26 month * 154) 10000) 0)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (yearContrib 60000000 afpCap26 [(0, 100), (7, 350)]).2 == 899725


-- 2026 independent workers (2300 honorarios): floor, standard cases, partial 90%, and annual cap saturation.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard independentCap26 == 44822095
#guard independentHealthBaseCents26 2767764 false == 0
#guard independentHealthBaseCents26 2767765 false == 221421200
#guard divR .halfUp (independentHealthBaseCents26 6258780 false * 7) 10000 == 350492
#guard divR .halfUp (independentHealthBaseCents26 6258780 false * 10) 10000 == 500702
#guard divR .halfUp (independentHealthBaseCents26 4694085 false * 7) 10000 == 262869
#guard divR .halfUp (independentHealthBaseCents26 4694085 false * 10) 10000 == 375527
#guard divR .halfUp (independentHealthBaseCents26 3129390 false * 7) 10000 == 175246
#guard divR .halfUp (independentHealthBaseCents26 3129390 false * 10) 10000 == 250351
#guard divR .halfUp (independentHealthBaseCents26 6258780 true * 7) 10000 == 315443
#guard divR .halfUp (independentHealthBaseCents26 6258780 true * 10) 10000 == 450632
#guard independentHealthBaseCents26 60000000 false == 4482209500

-- provenance: property (L057 reviewer D13: on the 2025 and 2026 employer-contribution records, the typed key picks exactly the records the names did)
#guard ClGlobal.Social.contribs25.all fun c => (c.name == "Seguro de cesantia (aporte del empleador)") == (c.key == .afc) && (c.name == "Seguro de invalidez y sobrevivencia (SIS, empleador)") == (c.key == .sis)
#guard contribs26.all fun c => (c.name == "Seguro de cesantia (aporte del empleador)") == (c.key == .afc) && (c.name == "Seguro de invalidez y sobrevivencia (SIS, empleador)") == (c.key == .sis)
end ClGlobal.Y2026.Social
