import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Argentina: impuesto a las ganancias of a resident individual, período fiscal 2025 (employee, fourth category)

Statutes (InfoLEG consolidated texts served by argentina.gob.ar/normativa; files in `ar/law/`):
* Ley de Impuesto a las Ganancias, t.o. Decreto 824/2019 (norma-332890/actualizacion, sha256 60aaf9f0…), as replaced by
  Ley 27.743 (B.O. 08/07/2024): art. 30 (a) "pesos tres millones noventa y un mil treinta y cinco ($ 3.091.035)",
  (b) 1 cónyuge "$ 2.911.135", 2 "$ 1.468.096 por cada hijo … menor de dieciocho (18) años", (c) 2 "Tres coma ocho (3,8)
  veces" (a) for art. 82 (a)-(c) income ("incrementar … en 3,8 veces": 4,8 × (a), checked), plus "la doceava parte del total de deducciones resultantes de la suma de los
  incisos a), b) y c), apartado 2"; last paragraph "Los montos previstos en este artículo se ajustarán semestralmente, a
  partir del año fiscal 2025 … en los meses de enero y julio, por el coeficiente que surja de la variación del IPC";
  art. 94 scale (base amounts) with the same adjustment rule; art. 85 (d) pension contributions and (f) obra social
  contributions deductible.
* ARCA, "Deducciones del artículo 30 … período anual 2025" (official secondary, sha256 da74f460…): "Ganancias no
  imponibles 4.507.505,52; Cónyuge 4.245.166,13; Hijo 2.140.852,77; Deducción Especial [inciso c) apartado 2]
  21.636.026,50" ("Actualización por IPC INDEC, según el artículo 73 de la Ley N° 27.743").
* ARCA's annual 2025 art. 94 withholding table supplies the published bracket limits, fixed amounts and rates
  for annual 2025 remuneration; the table's centavo rounding is used below.
* Employee contributions: Ley 24.241 art. 11 "aporte personal … once por ciento (11 %)"; Ley 19.032 art. 8 (d) "tres
  por ciento (3%)"; Ley 23.660 art. 16 (b) "tres por ciento (3%)". The maximum contribution base (Ley 24.241 art. 9,
  updated by ANSES) was not reached: no ceiling is applied (flagged; overstated above it).
W5 pattern A (2026-11-20): the SIPA personal contribution (11 %) is computed month by month on wages / 12 capped at
the base imponible máxima of Ley 24.241 art. 9 (texto Ley 26.222) as set by ANSES for each devengado month of 2025:
Res. 1247/2024 (enero 2.910.574,49), 66/2025 (febrero 2.989.160,00), 145/2025 (marzo 3.055.220,44), 179/2025 (abril
3.128.545,73), 211/2025 (mayo 3.245.240,49), 237/2025 (junio 3.335.458,18), 251/2025 (julio 3.385.490,05), 278/2025
(agosto 3.440.334,99), 298/2025 (septiembre 3.505.701,35), 317/2025 (octubre 3.571.608,54), 338/2025 (noviembre
3.645.898), 359/2025 (diciembre 3.731.212,01), each art. 3 (Boletín Oficial, `ar/law/w5/`). Decreto 1448/2008 art. 1 extends the same art. 9 limits to INSSJP and obra social; the minimum
base, the SAC's own cap and the obra social's 1.5 % per extra dependant are not applied. `"w5Contrib": false` restores
the earlier outputs (17 % of all wages).
Unit: individual; children are deducted by one parent (the first adult; art. 30 (b) "el pariente más cercano que tenga
ganancias imponibles"). Money in centavos inside, whole pesos out.
-/

/- Decreto 1448/2008 arts. 1-2 (ARCA official library, status vigente): the Ley 24.241 art. 9 limits
apply also to employee INSSJP and obra social contributions from November 2008.
https://biblioteca.afip.gob.ar/dcp/DEC_C_001448_2008_09_10 -/

namespace ArTax
open TaxKernel

/-- art. 30 base amounts (Ley 27.743), pesos. -/
def baseMNI : Int := 3091035
/-- ARCA annual 2025 amounts, centavos. -/
def mni : Int := 450750552
def conyuge : Int := 424516613
def hijo : Int := 214085277
def especial2 : Int := 2163602650

/-- The IPC coefficient as ARCA applied it: 2025 amount / base amount (exact rational, centavos per peso). -/
def adj (pesos : Int) : Int := divR .halfUp (pesos * mni) baseMNI

/- One coefficient explains every published art. 30 amount (within one peso = 100 centavos): -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (adj 2911135 - conyuge).natAbs < 100 ∧ (adj 1468096 - hijo).natAbs < 100 ∧
  (divR .halfUp (48 * mni) 10 - especial2).natAbs < 100

/-- art. 94 scale, base amounts (Ley 27.743): limits in pesos and rates. -/
def baseLimits : List Int := [0, 1200000, 2400000, 3600000, 5400000, 10800000, 16200000, 24300000, 36450000]
def rates : List Int := [500, 900, 1200, 1500, 1900, 2300, 2700, 3100, 3500]
/- LIG art. 94; ARCA, "ESCALA DEL ARTÍCULO 94 ... RÉGIMEN DE RETENCIÓN PARA EL PERÍODO ANUAL 2025",
"Ganancia neta imponible acumulada / Pagarán / Más el % / Sobre el excedente de $":
0,00 / 0,00 / 5; 1.749.901,45 / 87.495,07 / 9; 3.499.802,89 / 244.986,20 / 12;
5.249.704,34 / 454.974,38 / 15; 7.874.556,52 / 848.702,20 / 19;
15.749.113,04 / 2.344.867,94 / 23; 23.623.669,56 / 4.156.015,94 / 27;
35.435.504,34 / 7.345.211,33 / 31; 53.153.256,52 / 12.837.714,51 / 35.
https://www.arca.gob.ar/gananciasYBienes/ganancias/personas-humanas-sucesiones-indivisas/declaracion-jurada/documentos/Tabla-Art-94-LIG-liquidacion-anual-y-final-2025.pdf
SHA256 d350da569c36f0eaf149306c60dafac061678a9a562933054c8b7fcbe42e0bee. -/
def publishedScale25 : List (Int × Int × Int) :=
  [(0, 0, 500), (174990145, 8749507, 900), (349980289, 24498620, 1200),
   (524970434, 45497438, 1500), (787455652, 84870220, 1900),
   (1574911304, 234486794, 2300), (2362366956, 415601594, 2700),
   (3543550434, 734521133, 3100), (5315325652, 1283771451, 3500)]
def sched : Schedule := Schedule.ofList ((publishedScale25.map (fun row => row.1)).zip rates)

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def annualTax25 (ti : Int) : Int :=
  publishedScale25.foldl (fun tax row => if ti ≥ row.1 then
    row.2.1 + divR .halfUp (row.2.2 * (ti - row.1)) BP else tax) 0

/- The printed fixed sums of the base scale ("60.000,00", "168.000,00", …, "8.803.500,00") are the band sums: -/
def baseSched : Schedule := Schedule.ofList (baseLimits.zip rates)

-- provenance: property (well-formedness of the parameter record)
theorem baseSched_valid : TaxKernel.Schedule.wf baseSched = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [(1200000, 60000), (2400000, 168000), (3600000, 312000), (5400000, 582000), (10800000, 1608000),
  (16200000, 2850000), (24300000, 5037000), (36450000, 8803500)].all fun (t, f) => baseSched.ticks t = f * BP

def contribRate : Int := 1700

/-- W5 pattern A: ANSES maximum monthly contribution bases for the devengado months of 2025, centavos. -/
def maxBase2025 : List Int := [291057449, 298916000, 305522044, 312854573, 324524049, 333545818, 338549005, 344033499,
  350570135, 357160854, 364589800, 373121201]
/-- Annual SIPA base (centavos): twelve equal monthly wages, each capped at that month's maximum. -/
/- Annual capped monthly bases, scaled by twelve to preserve fractional centavos.
The annual-wage input represents twelve equal monthly wages; round the total
contribution once, rather than discarding a fraction in each month's base.
Ley 24.241 art.11, Ley 19.032 art.8(d), Ley 23.660 art.16(b); rates unchanged.
Published monthly ceilings are unchanged, including the explicit unread
December2026 placeholder on the2026 key. Source/condition audit: AR_LAW_THIRD.json. -/
def sipaBaseTwelfths (w : Int) : Int := sumInts (maxBase2025.map fun mx => min (pos w) (12 * mx))
def sipaBase (w : Int) : Int := divR .down (sipaBaseTwelfths w) 12
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard maxBase2025.length = 12 ∧ sipaBase 1200000000 = 1200000000 ∧ sipaBase 12000000000 = sumInts maxBase2025

/-- Mandatory employee contributions in centavos; LIG art. 85 (d), (f). -/
def wageContrib (wages : Int) (w5 : Bool) : Int :=
  let w := wages * 100
  if w5 then divR .halfUp (contribRate * sipaBaseTwelfths w) (12 * BP) else divR .halfUp (contribRate * w) BP

/- National level, 2025 and 2026: Ley24.241 arts2(d)(1.1),3(a)(2),10/11.
Official consolidated copy held2026-11-27 (no separate consolidation date supplied):
https://www.argentina.gob.ar/normativa/nacional/ley-24241-639/actualizacion
exchange/law/AR/ley24241.html
SHA256 a7273aa5b4ddcdc6619cf475bf1de7b6109187e017a086491f8801c884f2a455.
Art2(d): "No se incluirán obligatoriamente en el inciso a)";
1.1: "Los socios de sociedades de cualquier tipo cuya participación en el capital sea
igual o superior al porcentual que resulte de dividir el número cien (100) por el número
total de socios". Ownership is expressed in basis points (100%=10000), hence share*count>=10000.
Art3(a)(2): "La incorporación al SIJP es voluntaria" for those excluded partners;
"personas mayores de dieciocho (18) años de edad". Age/threshold: modelled.
Adult arPartnerWages declares wages included in wages from that same covered national
company; arPayerOwnershipBp/arPayerPartnerCount declare its ownership and total partners.
arNoVoluntaryDependentSipa=true declares no voluntary dependent affiliation (input facts).
Unknown facts retain the ordinary treatment. This helper identifies the personal dependent
pension exclusion; ArGlobal.Social additionally checks complete payer wages and declared
ordinary private rate before excluding employer SIPA. Independent-category contributions
and automatic composer derivation remain separate; other personal subsystems retain their
existing base/rates. Both years use the non-indexed exclusion and art11 personal11%.
-/
def excludedPartnerWages (c : HouseholdLine) (i : Nat) : Int :=
  let rawAdults := (c.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]
  let a := rawAdults.getD i Lean.Json.null
  let ad := c.adults.getD i default
  let count := (a.getObjValAs? Int "arPayerPartnerCount").toOption.getD 0
  let share := (a.getObjValAs? Int "arPayerOwnershipBp").toOption.getD (-1)
  if ad.age < 18 || count <= 0 || share < 0 || share > 10000 || share * count < 10000 ||
      !(a.getObjValAs? Bool "arNoVoluntaryDependentSipa").toOption.getD false then 0 else
  min (pos ad.wages) (pos ((a.getObjValAs? Int "arPartnerWages").toOption.getD 0))

/-- Ley24.241 arts2(d)(1.1),3(a)(2),11: "once por ciento (11 %)" personal pension
is retained only on wages outside the declared excluded payer. Existing non-pension
rates/base and centavo rounding are preserved; no employer/independent exemption follows. -/
def wageContribWithPartner (wages excludedSipaWages : Int) (w5 : Bool) : Int :=
  if excludedSipaWages <= 0 then wageContrib wages w5 else
  let base := fun w => if w5 then sipaBaseTwelfths (w * 100) else 12 * pos w * 100
  let other := pos (wages - min (pos wages) (pos excludedSipaWages))
  divR .halfUp ((contribRate - 1100) * base wages + 1100 * base other) (12 * BP)

/- National level, 2025 and 2026: Ley 24.018 arts. 8 and 31, substituted by
Ley 27.546 arts. 1 and 6 (enacted text 2020, Senate PDF pp. 1, 4):
https://www.senado.gob.ar/parlamentario/parlamentaria/73706/LEY%20%20%28Texto%20Sancionado%29%20-%20Ley%20Nro.%2027546/descargarPdfParla
Held: exchange/law/AR/senate_27546_enacted.pdf
SHA256 8733073a53da08a4b19c81d478189e8fbf511724343162a08215adf96d3ee4c9.
Art. 8: "comprende exclusivamente a los magistrados y funcionarios del Poder Judicial de
la Nación y del Ministerio Público de la Nación que desempeñen los cargos comprendidos
en el Anexo I". Art. 31: "incrementada en siete (7) puntos porcentuales, sobre la
remuneración total percibida en el desempeño de sus funciones".
Ley 24.241 art. 2 ("mayores de dieciocho (18) años de edad") and art. 11 ("once por ciento
(11 %)" personal pension): https://www.argentina.gob.ar/normativa/nacional/ley-24241-639/actualizacion
Held: exchange/law/AR/ley24241.html
SHA256 a7273aa5b4ddcdc6619cf475bf1de7b6109187e017a086491f8801c884f2a455.
Combined personal pension rate: 11% + 7% = 18% (non-indexed) on uncapped judicial remuneration.
Conditions: age >= 18 (modelled); national Annex I coverage (default true when judicialSalary > 0,
opt-out via arLaw24018=false for provincial or non-Annex-I posts); additional vs wage-subset pay
(arJudicialSalaryAdditional overrides; when omitted, subset if judgeAppointedYear is supplied and
judicialSalary <= wages, otherwise additional). PIT interaction and health regimes are separate. -/
def judicialContribCents (c : HouseholdLine) (i : Nat) (w5 : Bool) : Int :=
  let rawAdults := (c.raw.getObjValAs? (Array Lean.Json) "adults").toOption.getD #[]
  let a := rawAdults.getD i Lean.Json.null
  let ad := c.adults.getD i default
  let rawSal := pos ((a.getObjValAs? Int "judicialSalary").toOption.getD 0)
  if ad.age < 18 || rawSal == 0 ||
      !(a.getObjValAs? Bool "arLaw24018").toOption.getD true then 0 else
  let additional : Bool := match a.getObjValAs? Bool "arJudicialSalaryAdditional" with
    | .ok b => b
    | .error _ => !((a.getObjVal? TaxKernel.K.«judgeAppointedYear».name).isOk && rawSal <= pos ad.wages)
  if additional then
    divR .halfUp (1800 * rawSal * 100) BP
  else
    let salary := min rawSal (pos ad.wages)
    let partnerPay := excludedPartnerWages c i
    let ordBase := fun wages =>
      let rem := pos (wages - partnerPay)
      if w5 then sipaBaseTwelfths (rem * 100) else 12 * rem * 100
    let replaced := 1100 * (ordBase (pos ad.wages) - ordBase (pos ad.wages - salary))
    divR .halfUp (1800 * salary * 1200 - replaced) (12 * BP)

def personTax (wages self rental : Int) (married : Bool) (kids : Nat) (w5 : Bool := false)
    (excludedSipaWages : Int := 0) : Int × Int × Int :=
  let w := wages * 100
  let contrib := wageContribWithPartner wages excludedSipaWages w5
  let net := w - contrib + self * 100 + rental * 100
  let famB := (if married then conyuge else 0) + hijo * kids
  -- art. 30 (c) 2: the special deduction is 'hasta una suma equivalente' to 3.8 x (a) 'cuando se trate de ganancias
  -- netas comprendidas en los incisos a), b) y c) del artículo 82': computed against the employee's own net wages,
  -- not against self-employment or rent (loophole round 2, 2026-11-21: it was the whole amount once wages > 0)
  let esp := if wages > 0 then min especial2 (pos (w - contrib)) else 0
  let twelfth := if wages > 0 then divR .down (mni + famB + esp) 12 else 0
  let ded := mni + famB + esp + twelfth
  let ti := pos (net - ded)
  (annualTax25 ti, ti, contrib)

/-- Scope of the national partner pension rules, Ley24.241 arts2(d)(1.1),3(a)(2),10. -/
def partnerSipaNotes (c : HouseholdLine) : List String :=
  if (List.range c.adults.length).any (fun i => excludedPartnerWages c i > 0) then
    ["Ley24.241 arts2(d)(1.1),3(a)(2): personal dependent pension excluded for the declared partner wages. Global employer SIPA exclusion additionally requires all wages from that payer and arPartnerEmployerRateBp declaring the applicable ordinary private rate, 1800 or 2040 bp, in 2025 or 2026 (Ley27.541arts19/20); an explicit global arHigherEmployerRate must agree. Full ordinary employer contributions remain charged when the ownership or no-voluntary-affiliation condition fails. Partial or conflicting employer profiles, other personal/employer subsystems and autonomous category/period liability remain unverified; retained amounts are not a complete assessment."]
  else []

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let w5 := (c.bool? "w5Contrib").getD true
  -- LIG art. 30 (b): test net earnings after deductible mandatory wage contributions.
  let spouseLow (j : Nat) : Bool := match c.adults[j]? with
    | some a => c.married && (a.wages + a.selfEmployment) * 100 - wageContribWithPartner a.wages (excludedPartnerWages c j) w5 ≤ mni
    | none => false
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    personTax a.wages a.selfEmployment (share c.rentalIncome i) (spouseLow (1 - i)) (if i = 0 then c.childrenUnder 18 else 0) w5 (excludedPartnerWages c i)
  let judCents := sumInts ((List.range n).map fun i => judicialContribCents c i w5)
  let empSocCents := sumInts (rs.map (·.2.2)) + judCents
  let toP (x : Int) := divR .halfUp x 100
  Out.make c "AR" "ARS" (toP (sumInts (rs.map (·.1)))) (employeeSocial := toP empSocCents)
    (detail := [Out.d "taxableIncome" (toP (sumInts (rs.map (·.2.1))))] ++
      (if judCents > 0 then [Out.d "judicialEmployeeSocial" (toP judCents)] else []))
    (unsupported := [(if w5 then "maximum base (Ley 24.241 art. 9, ANSES 2025 monthly values) applied to SIPA 11 %, INSSJP 3 % and obra social 3 % (Decreto 1448/2008 art. 1); SAC cap and minimum base not applied" else "maximum contribution base (Ley 24.241 art. 9) not applied: contributions overstated above it"),
      "interest, dividends and capital gains (impuesto cedular, arts. 95-99) not modelled; excluded",
      "pensions (art. 82 (c), specific deduction of 8 haberes mínimos) not modelled",
      "self-employed: deducción especial art. 30 (c) 1 and autonomous contributions not modelled"] ++
      partnerSipaNotes c ++
      (if judCents > 0 then ["Ley 24.018 arts. 8, 31 (Ley 27.546 arts. 1, 6); Ley 24.241 art. 11: 18% personal pension on uncapped national Annex I judicial remuneration included in employeeSocial (opt out via arLaw24018=false for provincial/non-Annex-I posts; arJudicialSalaryAdditional overrides additional vs wage-subset classification)"] else []))

def country : Country := { code := "AR", name := "Argentina (ganancias, cuarta categoría)", currency := "ARS", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Loophole round 2 (2026-11-21), LIG art. 30 (c) 2: one peso of wages no longer brings the 3.8 x special deduction to
self-employment income; an employee whose net wages exceed it keeps the whole amount (as before). Centavos. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (personTax 1 20000000 0 false 0 true).2.1 + mni / 12 + 200 ≥ (personTax 0 20000000 0 false 0 true).2.1
#guard let w : Int := 100000000 * 100
  (personTax 100000000 0 0 false 0 true).2.1 =
    pos (w - divR .halfUp (contribRate * sipaBase w) BP - (mni + especial2 + divR .down (mni + especial2) 12))

end ArTax
