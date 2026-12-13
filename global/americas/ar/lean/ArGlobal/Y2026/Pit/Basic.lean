import TaxKernel.World
import ArTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `ArTax/Basic.lean` by y2026/tools/pit_copy.py (namespace ArTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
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
* The 2025 annual art. 94 scale: ARCA's table was not reached. Both articles are adjusted "por el coeficiente" of the
  same IPC rule, so the scale is derived as base × (4.507.505,52 / 3.091.035); `#guard` checks that this single
  coefficient reproduces every other ARCA art. 30 amount to within one peso (derived, flagged).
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
Unit: individual; children are deducted by the parent with taxable gains (LIG t.o. Decreto 824/2019 art. 30 inc. b)
ap. 2 "La deducción de este inciso sólo podrá efectuarla el pariente más cercano que tenga ganancias imponibles";
Decreto 862/2019 art. 101). Money in centavos inside, whole pesos out.
-/

/- Decreto 1448/2008 arts. 1-2 (ARCA official library, status vigente): the Ley 24.241 art. 9 limits
apply also to employee INSSJP and obra social contributions from November 2008.
https://biblioteca.afip.gob.ar/dcp/DEC_C_001448_2008_09_10 -/

namespace ArTax26
open TaxKernel

/-- art. 30 base amounts (Ley 27.743), pesos. -/
def baseMNI : Int := 3091035
-- Y2026 (builder 2): ARCA annual 2026 art. 30 amounts (RESEARCH_ERRATA ar, reviewer E, A)
/-- ARCA annual 2026 amounts, centavos (this copy is the 2026 module). -/
def mni : Int := 601967136
def conyuge : Int := 566932306
def hijo : Int := 285906031
def especial2 : Int := 2889442256

/-- The IPC coefficient as ARCA applied it: 2025 amount / base amount (exact rational, centavos per peso). -/
def adj (pesos : Int) : Int := divR .halfUp (pesos * mni) baseMNI

/- One coefficient explains every published art. 30 amount (within one peso = 100 centavos): -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (adj 2911135 - conyuge).natAbs < 100 ∧ (adj 1468096 - hijo).natAbs < 100 ∧
  (divR .halfUp (48 * mni) 10 - especial2).natAbs < 100

/-- art. 94 scale, base amounts (Ley 27.743): limits in pesos and rates. -/
def baseLimits : List Int := [0, 1200000, 2400000, 3600000, 5400000, 10800000, 16200000, 24300000, 36450000]
def rates : List Int := [500, 900, 1200, 1500, 1900, 2300, 2700, 3100, 3500]
/-- ARCA annual2026 art94 table, published limits in centavos. Official determination
page links Tabla-Art-94-LIG-liquidacion-anual-y-final-2026.pdf, actually read26November2026. -/
def annualLimits26 : List Int := [0, 233695369, 467390736, 701086105, 1051629159,
  2103258318, 3154887477, 4732331216, 7098496825]
def sched : Schedule := Schedule.ofList (annualLimits26.zip rates)

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide

/-- The printed fixed sums retain their own centavo rounding; integrating the bands
would lose that rounding. Each row is lowerlimit, fixedsum, basispoint rate. -/
def publishedScale26 : List (Int × Int × Int) :=
  [(0, 0, 500), (233695369, 11684768, 900), (467390736, 32717352, 1200),
   (701086105, 60760796, 1500), (1051629159, 113342254, 1900),
   (2103258318, 313151794, 2300), (3154887477, 555026501, 2700),
   (4732331216, 980936310, 3100), (7098496825, 1714447649, 3500)]
def annualTax26 (ti : Int) : Int :=
  publishedScale26.foldl (fun tax row => if ti ≥ row.1 then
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
-- monitor:begin (MB5 ar.sipa_max_base_monthly)
/-- Monitor MB5 (2026-11-24): ANSES maximum monthly contribution bases (Ley 24.241 art. 9, texto Ley 26.222) for the
devengado months of 2026, centavos: Res. ANSES 381/2025 (enero 3.823.372,95), Res. ANSES 21/2026 (febrero
3.932.339,08), Res. ANSES 38/2026 (marzo 4.045.590,45), Res. ANSES 74/2026 (abril 4.162.912,57), Res. ANSES 110/2026
(mayo 4.303.619,01), Res. ANSES 139/2026 (junio 4.414.652,38), Res. ANSES 186/2026 (julio 4.509.567,41), Res. ANSES
232/2026 (agosto 4.594.798,23), Res. ANSES 257/2026 (septiembre 4.691.748,47), Res. ANSES 284/2026 (octubre
4.769.631,49), Res. ANSES 304/2026 (noviembre 4.861.685,38), each art. 3 (InfoLEG texts); diciembre: not set by ANSES
on 24.11.2026, noviembre's maximum stands until its resolution. -/
def maxBase2026 : List Int := [382337295, 393233908, 404559045, 416291257, 430361901, 441465238, 450956741, 459479823,
  469174847, 476963149, 486168538, 486168538]
-- monitor:end (MB5 ar.sipa_max_base_monthly)
/-- Annual SIPA base (centavos): twelve equal monthly wages, each capped at that month's maximum. -/
/- Annual capped monthly bases, scaled by twelve to preserve fractional centavos.
The annual-wage input represents twelve equal monthly wages; round the total
contribution once, rather than discarding a fraction in each month's base.
Ley 24.241 art.11, Ley 19.032 art.8(d), Ley 23.660 art.16(b); rates unchanged.
Published monthly ceilings are unchanged, including the explicit unread
December2026 placeholder on the2026 key. Source/condition audit: AR_LAW_THIRD.json. -/
def sipaBaseTwelfths (w : Int) : Int := sumInts (maxBase2026.map fun mx => min (pos w) (12 * mx))
def sipaBase (w : Int) : Int := divR .down (sipaBaseTwelfths w) 12
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard maxBase2026.length = 12 ∧ sipaBase 1200000000 = 1200000000 ∧ sipaBase 12000000000 = sumInts maxBase2026
#guard sipaBase 4800000000 = 4775571203 ∧ sumInts maxBase2026 = 5297160280

/-- Mandatory employee contributions in centavos; LIG art. 85 (d), (f). -/
def wageContrib (wages : Int) (w5 : Bool) : Int :=
  let w := wages * 100
  if w5 then divR .halfUp (contribRate * sipaBaseTwelfths w) (12 * BP) else divR .halfUp (contribRate * w) BP

/-- Ley24.241 arts2(d)(1.1),3(a)(2),11: "once por ciento (11 %)" personal pension
is retained only on wages outside the declared excluded payer. Existing non-pension
rates/base and centavo rounding are preserved; no employer/independent exemption follows. -/
def wageContribWithPartner (wages excludedSipaWages : Int) (w5 : Bool) : Int :=
  if excludedSipaWages <= 0 then wageContrib wages w5 else
  let base := fun w => if w5 then sipaBaseTwelfths (w * 100) else 12 * pos w * 100
  let other := pos (wages - min (pos wages) (pos excludedSipaWages))
  divR .halfUp ((contribRate - 1100) * base wages + 1100 * base other) (12 * BP)

/-- Ley 24.018 arts. 8, 31 (substituted by Ley 27.546 arts. 1, 6, B.O. 06/04/2020; held official Senate
enacted text senate_27546_enacted.pdf, SHA256 8733073a53da08a4b19c81d478189e8fbf511724343162a08215adf96d3ee4c9)
and Ley 24.241 art. 11: "El aporte personal de los magistrados y funcionarios ... será del dieciocho por
ciento (18%), sobre el total de sus remuneraciones" (uncapped, replacing ordinary 11% SIPA when included in
wages; full 18% when additional judicial remuneration). Applies in 2026 to adults age >= 18 with
judicialSalary > 0 unless opted out via arLaw24018=false (provincial/non-Annex-I posts);
arJudicialSalaryAdditional overrides additional vs wage-subset classification (when omitted, subset if
judgeAppointedYear is supplied and judicialSalary <= wages, otherwise additional). -/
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
    let partnerPay := ArTax.excludedPartnerWages c i
    let ordBase := fun wages =>
      let rem := pos (wages - partnerPay)
      if w5 then sipaBaseTwelfths (rem * 100) else 12 * rem * 100
    let replaced := 1100 * (ordBase (pos ad.wages) - ordBase (pos ad.wages - salary))
    divR .halfUp (1800 * salary * 1200 - replaced) (12 * BP)

/-- A SIPA retiree re-employed in a dependent job (Ley 24.241 art. 34; RG 712/99 t.o. RG 3834 Anexo II, «Condición
Jubilado»): adults[].arCondicionJubilado, by default an adult with both wages and a pension; 2026. -/
def arRetiree26 (year : Nat) (raw : Lean.Json) (a : Adult) (i : Nat) : Bool :=
  year == 2026 && a.wages > 0 &&
    (match ((TaxKernel.K.«adults».arr raw)[i]?.getD Lean.Json.null).getObjValD TaxKernel.K.«arCondicionJubilado».name with
     | .bool b => b | _ => a.pension > 0)

def personTax (wages self rental : Int) (married : Bool) (kids : Nat) (w5 : Bool := false)
    (excludedSipaWages : Int := 0) (donation : Int := 0) (retiro : Int := 0) (retiree : Bool := false) : Int × Int × Int :=
  let w := wages * 100
  -- RG 3834 Anexo II: for «Condición Jubilado» the employee pays only the 11 % SIPA contribution (Ley 24.241 arts.
  -- 11, 34 (2)); the 3 % INSSJP (Ley 19.032) and 3 % obra social (Ley 23.660 art. 16 b)) are at rate zero.
  let contrib := if retiree && w5 then divR .halfUp (1100 * sipaBaseTwelfths w) (12 * BP) else wageContribWithPartner wages excludedSipaWages w5
  let net0 := w - contrib + self * 100 + rental * 100
  -- 2 Dec 2026: LIG (t.o. 2019) art. 85 inc. c): donations to the fiscos and to the
  -- institutions of art. 26 e) and f) are deducted "hasta el límite del CINCO POR CIENTO (5 %) de la ganancia neta del
  -- ejercicio"; `donation` in centavos (the household's `charitable`, a qualifying gift).
  -- 2 Dec 2026: LIG art. 85 inc. i) (and b)): contributions to private retirement insurance
  -- plans under the Superintendencia de Seguros, up to the yearly maximum: ARCA, Deducciones generales, tope 2026
  -- 753.472,14 (arca.gob.ar, read 2 Dec 2026); `retiro` in centavos (the household's `pensionContributions`).
  let net := net0 - min (pos donation) (pos net0 * 5 / 100) - min (pos retiro) 75347214
  let famB := (if married then conyuge else 0) + hijo * kids
  -- art. 30 (c) 2: the special deduction is 'hasta una suma equivalente' to 3.8 x (a) 'cuando se trate de ganancias
  -- netas comprendidas en los incisos a), b) y c) del artículo 82': computed against the employee's own net wages,
  -- not against self-employment or rent (loophole round 2, 2026-11-21: it was the whole amount once wages > 0)
  let esp := if wages > 0 then min especial2 (pos (w - contrib)) else 0
  let twelfth := if wages > 0 then divR .down (mni + famB + esp) 12 else 0
  let ded := mni + famB + esp + twelfth
  let ti := pos (net - ded)
  (annualTax26 ti, ti, contrib)

-- Y2026 (builder B17): LIG art. 26 n) as substituted by Ley 27.802 art. 192 (B.O. 6.3.2026) exempts rent of property let as casa habitación
-- from 1.1.2026. The household's own rentalIncome is taxed by this line only when the stacked family says the let property is not a dwelling
-- (it sets the key arRentStacked on the line it asks for); the PIT line itself cannot read the let property's use, so it leaves the rent out.
def rentTaxable (c : HouseholdLine) : Bool :=
  match c.raw.getObjVal? TaxKernel.K.«arRentStacked».name with
  | .ok (Lean.Json.bool true) => true
  | _ => false

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let w5 := (c.bool? "w5Contrib").getD true
  -- LIG art. 30 (b): test net earnings after deductible mandatory wage contributions.
  let spouseLow (j : Nat) : Bool := match c.adults[j]? with
    | some a => c.married && (a.wages + a.selfEmployment) * 100 - wageContribWithPartner a.wages (ArTax.excludedPartnerWages c j) w5 ≤ mni
    | none => false
  -- art. 85 c) / i): the household's donation and private retirement contributions are deducted by the adult with the higher earned income
  let earnedClaimant : Nat := match c.adults with
    | [x, y] => if y.wages + y.selfEmployment > x.wages + x.selfEmployment then 1 else 0
    | _ => 0
  let evalAdult (a : Adult) (i : Nat) (kids : Nat) : Int × Int × Int :=
    personTax a.wages a.selfEmployment (share (if rentTaxable c then c.rentalIncome else 0) i) (spouseLow (1 - i)) kids w5 (ArTax.excludedPartnerWages c i)
      (if i = earnedClaimant then pos c.charitable * 100 else 0)
      (if i = earnedClaimant then pos c.pensionContributions * 100 else 0)
      (arRetiree26 c.year c.raw a i)
  -- LIG (t.o. Decreto 824/2019) art. 30 inc. b) ap. 2: "La deducción de este inciso sólo podrá efectuarla el
  -- pariente más cercano que tenga ganancias imponibles"; Decreto 862/2019 art. 101 (t.o. Decreto 336/2021):
  -- when both parents have taxable gains, one parent may deduct 100%. Assign child deductions symmetrically
  -- to the parent with taxable gains (greatest tax saving, tie-breaking by pre-child taxable income), never by index 0.
  let kids := c.childrenUnder 18
  let childClaimant : Nat :=
    if kids == 0 || n ≤ 1 then 0
    else
      ((c.adults.zip (List.range n)).foldl (fun (acc : Nat × Int × Int) (pair : Adult × Nat) =>
        let (a, i) := pair
        let r0 := evalAdult a i 0
        let rk := evalAdult a i kids
        let save := r0.1 - rk.1
        let ti0 := r0.2.1
        if save > acc.2.1 || (save == acc.2.1 && ti0 > acc.2.2) then (i, save, ti0) else acc)
        (0, -1, -1)).1
  let rs := (c.adults.zip (List.range n)).map fun (a, i) =>
    evalAdult a i (if i = childClaimant then kids else 0)
  let judCents := sumInts ((List.range n).map fun i => judicialContribCents c i w5)
  let empSocCents := sumInts (rs.map (·.2.2)) + judCents
  let toP (x : Int) := divR .halfUp x 100
  Out.make c "AR" "ARS" (toP (sumInts (rs.map (·.1)))) (employeeSocial := toP empSocCents)
    (detail := [Out.d "taxableIncome" (toP (sumInts (rs.map (·.2.1))))] ++
      (if judCents > 0 then [Out.d "judicialEmployeeSocial" (toP judCents)] else []))
    (unsupported := ["2026: art. 30 amounts of ARCA período anual 2026 (MNI 6.019.671,36); the SIPA monthly maxima of 2026 from ANSES's resolutions for enero-noviembre (Res. 381/2025 ... 304/2026, art. 3; diciembre = noviembre until ANSES sets it; monitor MB5)", "2026 art.94 annual scale and printed fixed sums read directly in ARCA annual2026 table; centavo arithmetic, whole-peso output",
      (if w5 then "maximum base (Ley 24.241 art. 9, ANSES 2026 monthly values, diciembre = noviembre until set) applied to SIPA 11 %, INSSJP 3 % and obra social 3 % (Decreto 1448/2008 art. 1); SAC cap and minimum base not applied" else "maximum contribution base (Ley 24.241 art. 9) not applied: contributions overstated above it"),
      "rental income of the household: rent of a dwelling let as casa habitación is exempt from 1.1.2026 (LIG art. 26 n), Ley 27.802 art. 192); this line cannot read the let property's use and leaves the rent out, the stacked family 1100 taxes it when the property use field says the property is not residential (builder B17)",
      "interest, dividends and capital gains (impuesto cedular, arts. 95-99) not modelled; excluded",
      "pensions (art. 82 (c), specific deduction of 8 haberes mínimos) not modelled",
      "self-employed: deducción especial art. 30 (c) 1 and autonomous contributions not modelled"] ++ ArTax.partnerSipaNotes c ++
      (if judCents > 0 then ["Ley 24.018 arts. 8, 31 (Ley 27.546 arts. 1, 6); Ley 24.241 art. 11: 18% personal pension on uncapped national Annex I judicial remuneration included in employeeSocial (opt out via arLaw24018=false for provincial/non-Annex-I posts; arJudicialSalaryAdditional overrides additional vs wage-subset classification)"] else []))

def country : Country := { code := "AR", name := "Argentina (ganancias, cuarta categoría)", currency := "ARS", year := "2026", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Loophole round 2 (2026-11-21), LIG art. 30 (c) 2: one peso of wages no longer brings the 3.8 x special deduction to
self-employment income; an employee whose net wages exceed it keeps the whole amount (as before). Centavos. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (personTax 1 20000000 0 false 0 true).2.1 + mni / 12 + 200 ≥ (personTax 0 20000000 0 false 0 true).2.1
#guard let w : Int := 100000000 * 100
  (personTax 100000000 0 0 false 0 true).2.1 =
    pos (w - divR .halfUp (contribRate * sipaBase w) BP - (mni + especial2 + divR .down (mni + especial2) 12))

end ArTax26
