import ClGlobal.Y2026.Pit.Params
import ClTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

-- Copied from the vendored 1.x `ClTax/Basic.lean` by y2026/tools/pit_copy.py (namespace ClTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Chile 2025: impuesto único de segunda categoría (monthly) with the global complementario overlay (annual)

Unit: the individual (LIR art. 52: the tax falls on "toda persona natural"; no joint assessment).

Per person and month m (wages paid in 12 equal instalments; pensions likewise, from a second payer):
1. contributions (employee): AFP 10 % and health 7 % on the wage up to 87,8 UF, seguro de cesantía 0,6 % up to
   131,8 UF in January and 131,9 UF from February (indefinite contract assumed), at the UF of the last day of the previous month;
2. the base of art. 43 N° 1 is the wage less those contributions (art. 42 N° 1: "exceptuadas las imposiciones
   obligatorias ... y las cotizaciones ... de salud, calculadas sobre el límite máximo imponible ... Asimismo, se
   exceptúa la cotización para el seguro de desempleo");
3. impuesto único = the art. 43 scale at the month's UTM.
Annual (art. 47, 52, 54, 56): when a person has income other than art. 42 N° 1 from one payer (a second payer,
interest, rent, fees), the art. 52 scale at the December UTA is applied to all income, art. 42 N° 1 income and the
withheld impuesto único are adjusted by the IPC (art. 54 N° 3 penúltimo inciso, art. 75: from the end of the month
before receipt to the end of November), and the adjusted impuesto único is credited (art. 54 N° 3 inc. 3; art. 56:
the excess is not refunded) — kernel `overlayTax` with credit. A single-payer wage earner may also reliquidate
(art. 47 inc. 3) for a refund: option `--reliquidar` (election, cheapest first).
-/

namespace ClTax26
open TaxKernel

def months : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

def at! (l : List Int) (i : Nat) : Int := l.getD i 0

/-- Month `i` (0..11) of an annual amount: equal instalments, the remainder to later months. -/
def monthOf (annual : Int) (i : Nat) : Int := annual * ((i : Int) + 1) / 12 - annual * (i : Int) / 12

/-- A cap in tenths of a UF in pesos at a UF value in centavos (half-up to the peso: reading). -/
def ufCap (tenths ufCent : Int) : Int := divR .halfUp (tenths * ufCent) 1000

/-- Employee contributions on a monthly wage in month `i`: (AFP incl. the AFP's commission `cm` in basis points of the
capped wage, health, cesantía), half-up to the peso. The commission (DL 3.500 art. 17 inc. 2: "cotización adicional",
fixed by each AFP) is part of the deductible compulsory contributions (LIR art. 42 N° 1 "imposiciones obligatorias");
its rate is the AFP's, not the statute's: input `clAfpCommission` (basis points), default 0 (round D2). -/
def wageContrib (cm : Int) (g : Int) (i : Nat) (pensionOffset : Int := 0)
    (profile : ClTax.PensionPayroll := {}) : Int × Int × Int :=
  let uf := at! ufPrev i
  let cap := ufCap (topeUFTenthsOfMonth i) uf
  let b := min g cap
  let healthBase := min g (pos (cap - pensionOffset)) -- DL 3.500 art. 69 inc. 4: «deducido el monto de la pensión».
  let bc := min g (ufCap (topeAFCOfMonth i) uf)
  (if profile.oldAge then 0 else divR .halfUp (b * (rateAFP + cm)) BP, -- DL 3.500 art. 69 inc. 1.
    divR .halfUp (healthBase * rateHealth) BP,
    if profile.afcExempt then 0 else divR .halfUp (bc * rateAFC) BP) -- Ley 19.728 art. 2.

/-- The health part (7 %) of a year's wage contributions (for the OECD convention below). -/
def wageHealthYear (annual : Int) (pensionOffset : Int := 0) : Int :=
  if annual ≤ 0 then 0 else
  months.foldl (fun acc i =>
    let (_, h, _) := wageContrib 0 (monthOf annual i) i (monthOf pensionOffset i)
    acc + h) 0

/-- SII daily UF table `uf2026.htm`, day 1 of each month, centavos. -/
def ufFirst : List Int := [3973179, 3970350, 3979631, 3984172, 4013350, 4062762,
  4082303, 4084479, 4087509, 4106538, 4125294, 4144678]

/-- DL 3.500 art. 85: 7 % up to 60 UF «del día de su pago»; retain the prior month-end proxy for unspecified dates. -/
def pensionContrib (p : Int) (i : Nat) (firstOfMonth : Bool := false) : Int :=
  if firstOfMonth then
    let base := min (p * 1000) (pensionCapUFTenths * at! ufFirst i)
    divR .halfUp (base * ratePensionHealth) (BP * 1000)
  else
    divR .halfUp (min p (ufCap pensionCapUFTenths (at! ufPrev i)) * ratePensionHealth) BP

/-- Impuesto único on a monthly base in month `i` (pesos, half-up: reading). -/
def iu (base : Int) (i : Nat) : Int := (scale (at! utm i)).tax Rule.unitHalfUp base

/-- IPC adjustment factor of month `i` in tenths of a percent, rounded half-up, negative variations taken as 0
(SII: "cuando el porcentaje de reajuste da como resultado un valor negativo, dicho valor no debe considerarse"). -/
def reajTenths (i : Nat) : Int := pos (divR .halfUp ((ipcNov - at! ipcPrev i) * 1000) (at! ipcPrev i))

def reaj (x : Int) (i : Nat) : Int := x + divR .halfUp (x * reajTenths i) 1000

/-- One payer's year of art. 42 N° 1 income: monthly bases, impuesto único, contributions, adjusted figures. -/
structure Payer where
  contrib : Int := 0
  base : Int := 0
  tax : Int := 0
  baseAdj : Int := 0
  taxAdj : Int := 0
  deriving Repr

def payerYear (perMonth : Int → Nat → Int × Int) (annual : Int) : Payer :=
  if annual ≤ 0 then {} else
  months.foldl (fun acc i =>
    let g := monthOf annual i
    let (ct, b) := perMonth g i
    let t := iu b i
    { contrib := acc.contrib + ct, base := acc.base + b, tax := acc.tax + t,
      baseAdj := acc.baseAdj + reaj b i, taxAdj := acc.taxAdj + reaj t i }) {}

/-- LIR art. 42° bis N° 1 (version 2026-10-17): month-end UF values (centavos; SII uf2026.htm, Dec 9-12-2026). -/
def ufEnd : List Int := [3970607, 3979063, 3984172, 4012020, 4061069, 4082031,
  4084479, 4087377, 4105720, 4124763, 4143989, 4150194]

/-- Year-end UF in centavos (41,501.94 CLP; SII uf2026.htm 9-12-2026, sha256 622a15f1481bdb1fc5b26c1d59699b83d1201187dad8c94839735f75ff0e986c). -/
def ufYearEnd : Int := ufEnd.getLast!

/-- DL 824 (LIR) art. 55° ter (Ley 20.630 art. 1 N° 21, D.O. 27.09.2012; BCN idNorma=6368, held copy lir_2025-07-01.txt,
in force 2026): annual education tax credit of 4.4 UF per qualifying child (age ≤ 25) at year-end UF when combined
parental annual income (taxable or exempt, excluding art. 17 non-income) does not exceed 792 UF at year-end UF.
SII Circular N° 6 (28.01.2013, sha256 af64516a643339ad78e5214e8bf35b790e263625f42794a7d7e1413371d77b9a): 100 % to the
sole taxpayer parent; 50 % each when both parents are IUSC/IGC taxpayers unless assigned to one via `clArt55TerAssign`
(0 or 1). Matrícula certificate, state-recognized school enrollment and ≥85 % attendance are not modelled as separate
inputs (assumed met for children aged ≤ 25). -/
def art55TerCap : Int := divR .halfUp (792 * ufYearEnd) 100
def art55TerTotal (nChildren : Int) : Int :=
  if nChildren ≤ 0 then 0 else divR .halfUp (44 * nChildren * ufYearEnd) 1000
def art55TerHalf (nChildren : Int) : Int :=
  if nChildren ≤ 0 then 0 else divR .halfUp (22 * nChildren * ufYearEnd) 1000

/-- DFL N° 150 de 1981 (BCN idNorma=4824, sha256 b10bdf029744fcc9b394e92286981b8a1f1d4486f062b625ce0b34bbabe2a71a) arts. 2,
3 b), 6, 7, 11; Ley 18.987 (BCN idNorma=30355, sha256 5a308864351543e2bd957f70f2883bd38943b1f56c026d58761ce04f02ef89f3)
arts. 1–2; Ley 21.751 art. 4 (D.O. 28.06.2025, in force 1 Jan–30 Apr 2026) and Ley 21.830 art. 4 (D.O. 22.06.2026, BCN
idNorma=1225354, sha256 ef4df43277423bbe515f9142fd154b9ec1f70b74ce8d90c17aa47bb04f38bd76, "A contar del 1 de mayo de
2026", in force 1 May–31 Dec 2026). Tax-exempt under LIR art. 17 N° 13.
- Jan–Apr 2026 (4 months, Ley 21.751 art. 4): ≤620,251 → 22,007; ≤905,941 → 13,505; ≤1,412,957 → 4,267; >1,412,957 → 0.
- May–Dec 2026 (8 months, Ley 21.830 art. 4): ≤649,039 → 22,601; ≤947,990 → 13,870; ≤1,478,539 → 4,382; >1,478,539 → 0.
Conditions modelled: resident dependent worker or pensioner (DFL 150 art. 2 a, d: wages > 0 or pension > 0); monthly
income per Ley 18.987 art. 2 = (wages + selfEmployment + pension)/12; causantes = children aged ≤ 18 (DFL 150 art. 3 b,
art. 11); non-duplication (art. 6–7: each child counted once under the eligible beneficiary yielding the highest tramo).
Not modelled: independent-worker beneficiaries under DL 3.500 art. 89–92 (art. 2 f), student causantes aged 19–24
(art. 3 b), spouse/ascendant causantes (art. 3 a, c–f), causante own-income test (art. 5). -/
def afMonthJanApr (monthlyInc : Int) : Int :=
  if monthlyInc ≤ 620251 then 22007
  else if monthlyInc ≤ 905941 then 13505
  else if monthlyInc ≤ 1412957 then 4267
  else 0

def afMonthMayDec (monthlyInc : Int) : Int :=
  if monthlyInc ≤ 649039 then 22601
  else if monthlyInc ≤ 947990 then 13870
  else if monthlyInc ≤ 1478539 then 4382
  else 0

def afPerChild26 (monthlyInc : Int) : Int :=
  4 * afMonthJanApr monthlyInc + 8 * afMonthMayDec monthlyInc

/-- DL 3.500 art. 17 inc. 1 mandatory 10 % AFP contribution (for art. 20 O 10x APV-A limit). -/
def afpArt17Year (annual : Int) (profile : ClTax.PensionPayroll) : Int :=
  if annual ≤ 0 || profile.oldAge then 0 else
  months.foldl (fun acc i =>
    let b := min (monthOf annual i) (ufCap (topeUFTenthsOfMonth i) (at! ufPrev i))
    acc + divR .halfUp (b * rateAFP) BP) 0

/-- DL 3.500 art. 20 O inc. 1: "el equivalente al quince por ciento de lo ahorrado" (15 % = 1500 bp). -/
def apvBonusBp : Int := 1500
/-- DL 3.500 art. 20 O: "la bonificación no podrá ser superior a seis unidades tributarias mensuales". -/
def apvBonusCapUtm : Int := 6
/-- DL 3.500 art. 20 O: savings "que no superen en su conjunto la suma equivalente a diez veces el total de cotizaciones" (art. 17 inc. 1). -/
def apvQualMult : Int := 10
/-- DL 3.500 art. 20 O (version 2026-11-30): APV Régimen A 15 % fiscal bonus, capped at 6 Dec UTM (436,812)
and qualifying savings capped at 10x annual art. 17 inc. 1 mandatory AFP contributions. -/
def apvRegimeABonus (apvA wage : Int) (profile : ClTax.PensionPayroll) : Int :=
  if apvA ≤ 0 then 0 else
  let qual := min apvA (apvQualMult * afpArt17Year wage profile)
  min (divR .halfUp (qual * apvBonusBp) BP) (apvBonusCapUtm * utm.getLast!)

def wageMonth (cm : Int) (g : Int) (i : Nat) (pensionOffset : Int) (profile : ClTax.PensionPayroll)
    (apvB : Int := 0) : Int × Int :=
  let (a, h, c) := wageContrib cm g i pensionOffset profile
  if apvB ≤ 0 then (a + h + c, g - a - h - c)
  else
    -- LIR art. 42° bis N° 1 (version 2026-10-17): APV Régimen B payroll deduction, max 50 UF/month.
    let apvDed := min apvB (ufCap 500 (at! ufEnd i))
    (a + h + c, pos (g - a - h - c - apvDed))

def pensionMonth (p : Int) (i : Nat) (firstOfMonth : Bool) : Int × Int :=
  let h := pensionContrib p i firstOfMonth
  (h, p - h)

/-- The annual scale of art. 52 at the December UTA. -/
def gcTax (x : Int) : Int := (scale utaDec).tax Rule.unitHalfUp x

/-- One person's year. -/
structure Person where
  wage : Payer
  pension : Payer
  fees : Int            -- art. 42 N° 2 income after the art. 50 presumed expenses
  interest : Int        -- art. 20 N° 2 interest after the art. 57 exemption
  rent : Int
  overlay : Bool
  gc : Int              -- art. 52 tax on all income
  credit : Int          -- adjusted impuesto único
  extra : Int           -- global complementario (or art. 47 reliquidation) payable
  deriving Repr

def person (reliquidar : Bool) (cm : Int) (wage pension fees interest rent : Int)
    (profile : ClTax.PensionPayroll := {}) (apvB : Int := 0) (cr55 : Int := 0) : Person :=
  let w := payerYear (fun gross i =>
    wageMonth cm gross i (if profile.oldAge then monthOf pension i else 0) profile (monthOf apvB i)) wage
  let p := payerYear (fun gross i => pensionMonth gross i profile.firstOfMonth) pension
  let feesNet := if fees ≤ 0 then 0 else fees - min (divR .down (fees * presumedRate) BP) (presumedCapUTA * utaDec)
  let onlyDependent := fees ≤ 0 && rent ≤ 0
  let intTaxable := if interest ≤ 0 then 0 else
    if onlyDependent && interest ≤ interestExemptUTM * 69542 then 0 else interest
  let other := feesNet + intTaxable + pos rent
  let twoPayers := wage > 0 && pension > 0
  let iu := w.tax + p.tax
  let overlay := other > 0 || twoPayers || reliquidar || cr55 > 0
  let total := w.baseAdj + p.baseAdj + other
  let credit := w.taxAdj + p.taxAdj
  let gc := if overlay then gcTax total else 0
  let gcAfter55 := pos (gc - cr55)
  let extra :=
    if cr55 ≤ 0 then
      if other > 0 then pos (gc - credit)                     -- art. 54 N° 3, 56: excess credit not refunded
      else if twoPayers then (if reliquidar then gc - credit else pos (gc - credit))  -- art. 47 inc. 1 / inc. 3
      else if reliquidar then min 0 (gc - credit)             -- art. 47 inc. 3: optional, for a refund only
      else 0
    else
      -- LIR art. 55° ter incs. 4–6: annual reliquidation in Dec UTA; refund of withheld IUSC allowed,
      -- excess credit over tax non-refundable (net tax iu + extra ≥ 0).
      if other > 0 then max (-iu) (gcAfter55 - credit)
      else if twoPayers then
        if reliquidar then max (-iu) (gcAfter55 - credit)
        else max (-iu) (min (pos (gc - credit)) (gcAfter55 - credit))
      else max (-iu) (min 0 (gcAfter55 - credit))
  { wage := w, pension := p, fees := feesNet, interest := intTaxable, rent := pos rent, overlay, gc, credit, extra }

/-- OECD Taxing Wages convention (`--oecd`; Taxing Wages 2025, Part II, Chile chapter, the methodology the OECD publishes
for its Chile tables): (1) "Employee social security contributions in respect of pensions and unemployment are not
classified as taxes in this report; though they are included in modelling as deductions for income tax": employeeSocial
= the 7 % health contribution only; (2) the AFP commission is deducted at the OECD's average, note 5 "Average cost in
2024 was 1.15% of gross income" (the latest published; used for 2025 unless `clAfpCommission` is given); (3) "In order
to estimate taxes, tax rates are applied on an annual basis, on the annual average income", the scale in UTA, the UTM
being the "Value up to 18 June" (note 1; 2024 table: UTM 65 967, UTA 791 604, first threshold 13,5 x 791 604): the art.
43 scale at 12 x the June UTM (68.785 in 2025) on the year's base. -/
def oecdCommission : Int := 115
def julyUTA : Int := 12 * at! utm 5

def out (args : List String) (c : HouseholdLine) : Out :=
  let reliq := args.contains "--reliquidar" || (c.bool? "reliquidar").getD false
  let oecd := args.contains "--oecd"
  let cm := (c.int? "clAfpCommission").getD (if oecd then oecdCommission else 0)
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let adults := c.adults.zipIdx.map fun (a, index) => (a, ClTax.pensionPayroll c.raw index a.pension)
  -- N1 (30 Nov 2026): an adult whose `resident` or `taxResident` key is false has no residence or domicile in Chile.
  -- LIR art. 59 inc. 4: "Este impuesto se aplicará, con tasa 35%, respecto de las rentas que se paguen o abonen en
  -- cuenta a personas a que se refiere el inciso primero por concepto de: 1) Intereses" (4 % only for the interest listed
  -- in N° 1: foreign-currency deposits, foreign bank credits, bonds); art. 60 inc. 1: other Chilean-source income of such a
  -- person (rent) "pagarán respecto de ellas un impuesto adicional de 35%". That person's interest and rent leave the
  -- global complementario (arts. 52, 54, 57 are for residents) and bear the impuesto adicional at 35 %; pay keeps the
  -- art. 43 N° 1 single tax. Household dividends reach this line as net income (ClGlobal/MF.lean), so a non-resident's
  -- dividends also bear 35 % on the dividend plus the stated first-category credit, with that credit (arts. 58 N° 2, 62,
  -- 63).
  let nrA (index : Nat) : Bool :=
    let a := (TaxKernel.K.«adults».arr c.raw).getD index Lean.Json.null
    a.getObjValD TaxKernel.K.«resident».name == Lean.Json.bool false || a.getObjValD TaxKernel.K.«taxResident».name == Lean.Json.bool false
  let adultInt (index : Nat) (k : String) : Int :=
    let a := (TaxKernel.K.«adults».arr c.raw).getD index Lean.Json.null
    intField a k 0
  let hhApvA := pos ((c.int? "clApvRegimeA").getD 0)
  let hhApvB := pos ((c.int? "clApvRegimeB").getD 0)
  let anyAdultA := (List.range n).any (fun k => adultInt k "clApvRegimeA" > 0)
  let anyAdultB := (List.range n).any (fun k => adultInt k "clApvRegimeB" > 0)
  let apvAOf (k : Nat) : Int :=
    if anyAdultA then pos (adultInt k "clApvRegimeA") else if k == 0 then hhApvA else 0
  let apvBOf (k : Nat) : Int :=
    if anyAdultB then pos (adultInt k "clApvRegimeB") else if k == 0 then hhApvB else 0
  let rows := ((adults.zip (sh c.interest)).zip (sh c.rentalIncome)).zipIdx
  let ps0 := rows.map fun ((((a, profile), i), r), k) =>
    if nrA k then person reliq cm a.wages a.pension a.selfEmployment 0 0 profile (apvBOf k)
    else person reliq cm a.wages a.pension a.selfEmployment i r profile (apvBOf k)
  let n55Children : Int := (c.children.filter (·.age ≤ 25)).length
  let combinedInc : Int :=
    sumInts ((rows.zip ps0).map fun (((((_, _), i), r), _), p) =>
      p.wage.baseAdj + p.pension.baseAdj + p.fees + pos i + pos r) +
    pos c.dividends + pos c.capitalGains
  let art55Eligible := !oecd && n55Children > 0 && combinedInc ≤ art55TerCap
  let hasTaxable (p : Person) : Bool :=
    p.wage.baseAdj + p.pension.baseAdj + p.fees + p.interest + p.rent > 0
  let cr55For (k : Nat) : Int :=
    if !art55Eligible then 0
    else
      let tot := art55TerTotal n55Children
      let hlf := art55TerHalf n55Children
      if n == 1 then
        match ps0 with
        | [p0] => if hasTaxable p0 then tot else 0
        | _ => 0
      else if n == 2 then
        match ps0 with
        | [p0, p1] =>
          let t0 := hasTaxable p0
          let t1 := hasTaxable p1
          match c.int? "clArt55TerAssign" with
          | some 0 => if k == 0 && t0 then tot else 0
          | some 1 => if k == 1 && t1 then tot else 0
          | _ =>
            if t0 && t1 then hlf
            else if t0 && !t1 then (if k == 0 then tot else 0)
            else if !t0 && t1 then (if k == 1 then tot else 0)
            else 0
        | _ => 0
      else 0
  let ps :=
    if !art55Eligible then ps0
    else rows.map fun ((((a, profile), i), r), k) =>
      let cr := cr55For k
      if nrA k then person reliq cm a.wages a.pension a.selfEmployment 0 0 profile (apvBOf k) cr
      else person reliq cm a.wages a.pension a.selfEmployment i r profile (apvBOf k) cr
  let cr55Used :=
    if !art55Eligible then 0
    else sumInts ((ps0.zip ps).map fun (p0, p) => pos (p0.extra - p.extra))
  let nAfChildren : Int := (c.children.filter (·.age ≤ 18)).length
  let afRate :=
    if oecd || nAfChildren ≤ 0 then 0
    else rows.foldl (fun best ((((a, _), _), _), k) =>
      if !nrA k && (a.wages > 0 || a.pension > 0) then
        let mInc := divR .halfUp (pos a.wages + pos a.selfEmployment + pos a.pension) 12
        max best (afPerChild26 mInc)
      else best) 0
  let asigFam := nAfChildren * afRate
  let apvBonus := sumInts (rows.map fun ((((a, profile), _), _), k) =>
    apvRegimeABonus (apvAOf k) a.wages profile)
  let ia := sumInts (rows.map fun ((((_, _), i), r), k) =>
    if nrA k then divR .halfUp ((pos i + pos r) * 3500) BP else 0)
  let wageTax (p : Person) : Int := if oecd then (scale julyUTA).tax Rule.unitHalfUp p.wage.base else p.wage.tax
  let iuTot := sumInts (ps.map fun p => wageTax p + p.pension.tax)
  let extra := sumInts (ps.map (·.extra))
  let social := if oecd then
    sumInts (adults.map fun (a, profile) => wageHealthYear a.wages (if profile.oldAge then a.pension else 0)) +
    sumInts (ps.map (·.pension.contrib))
    else sumInts (ps.map fun p => p.wage.contrib + p.pension.contrib)
  let unsup :=
    -- Y2026 (builder 2)
    ["2026: UTM / UTA of SII 2026 applied; the UF by month (AFP, health and AFC topes in pesos), IPC and the AFP commission at 2025 values (not read for 2026: grade C, builder_query)"] ++
    (if c.dividends != 0 then ["dividends: global complementario with the art. 56 N° 3 first-category credit depends on the company's regime and registers (LIR art. 14); not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: listed shares (LIR art. 107 / art. 17 N° 8) not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: honorarios under LIR art. 42 N° 2 with art. 50 presumed expenses; the independent worker's contributions (DL 3.500 art. 89-92) are not modelled"] else []) ++
    (if c.rentalIncome != 0 then ["rentalIncome: taken as net renta efectiva in global complementario; DFL 2 exemptions and expenses not modelled"] else []) ++
    (if c.charitable != 0 || c.pensionContributions != 0 then ["charitable/pensionContributions: LIR art. 42 bis (APV) and donation credits not modelled"] else []) ++
    (if (c.int? "clAfpCommission").isNone && !oecd then ["AFP commission (DL 3.500 art. 17 inc. 2, fixed by each AFP, not by statute): pass clAfpCommission (basis points) to deduct it"] else []) ++
    ["aporte familiar permanente and bolsillo familiar electrónico not modelled; LIR art. 55 ter matrícula and ≥85% attendance assumed met for children ≤25; DFL 150 asignación familiar models dependent-worker/pensioner child causantes ≤18 (student 19–24, spouse, ascendant and independent-worker art. 2 f causantes not modelled)"] ++
    (if oecd then ["--oecd: OECD Taxing Wages conventions (employeeSocial = health only; AFP commission 1,15 %; annual scale at 12 x the June UTM)"] else [])
  let unsup := unsup ++ (if ia = 0 then [] else ["impuesto adicional (LIR arts. 59, 60): a non-resident adult's interest and rent at 35 %, final; the 4 % interest of art. 59 N° 1, the art. 63 credit for first-category tax paid on the rent and treaty rates are not modelled"])
  Out.make c "CL" "CLP" (iuTot + extra + ia) (employeeSocial := social) (benefits := apvBonus + asigFam)
    (detail := [Out.d "impuestoUnico" iuTot, Out.d "globalComplementario" extra,
                Out.d "taxableIncome" (sumInts (ps.map fun p => p.wage.base + p.pension.base + p.fees + p.interest + p.rent)),
                Out.d "afpHealthCesantia" social,
                Out.dBool "annualOverlay" (ps.any (·.overlay))] ++
                (if ia = 0 then [] else [Out.d "impuestoAdicional" ia]) ++
                (if apvBonus = 0 then [] else [Out.d "apvRegimeABonus" apvBonus]) ++
                (if cr55Used = 0 then [] else [Out.d "art55TerCredit" cr55Used]) ++
                (if asigFam = 0 then [] else [Out.d "asignacionFamiliar" asigFam]))
    (unsupported := unsup)

def country : Country :=
  { code := "CL", name := "Chile (impuesto único de segunda categoría + global complementario)", currency := "CLP",
    year := "2026", compute := out [], computeWith := out }

-- Unit checks for LIR art. 55° ter (2026) and DFL 150 / Ley 18.987 / Ley 21.751 / Ley 21.830 asignación familiar (2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard art55TerCap == 32869536
#guard art55TerTotal 1 == 182609 && art55TerTotal 3 == 547826
#guard art55TerHalf 1 == 91304 && art55TerHalf 3 == 273913
#guard afPerChild26 500000 == 268836 && afPerChild26 750000 == 164980 && afPerChild26 1200000 == 52124 && afPerChild26 2000000 == 0
#guard
  let c0 : HouseholdLine := { id := "sp0", year := 2026, adults := [{ age := 35, wages := 24934820 }], children := [] }
  let c3 : HouseholdLine := { c0 with id := "sp3", children := [{ age := 10 }, { age := 8 }, { age := 6 }] }
  let o0 := out [] c0
  let o3 := out [] c3
  o0.incomeTax == 360883 && o3.incomeTax == 0 && o3.benefits == 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let cA : HouseholdLine := { id := "m75", year := 2026, adults := [{ age := 35, wages := 18701115 }, { age := 35, wages := 6233705 }], children := [{ age := 10 }, { age := 8 }, { age := 6 }] }
  let cB : HouseholdLine := { cA with id := "m25", adults := [{ age := 35, wages := 6233705 }, { age := 35, wages := 18701115 }] }
  let oA := out [] cA
  let oB := out [] cB
  oA.incomeTax == 0 && oA.benefits == 806508 && oA.incomeTax == oB.incomeTax && oA.benefits == oB.benefits
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard
  let cHi : HouseholdLine := { id := "hi", year := 2026, adults := [{ age := 40, wages := 45000000 }], children := [{ age := 10 }, { age := 8 }] }
  let cHi0 : HouseholdLine := { cHi with id := "hi0", children := [] }
  (out [] cHi).incomeTax == (out [] cHi0).incomeTax && (out [] cHi).benefits == 0

end ClTax26

-- B6 statute tests: begin (pesos, January 2026 (month index 0, UF of the prior month-end 39 727,96); expected values by arithmetic from the anchored rate and cap (ClGlobal/Anchors.lean) and the quoted provision; not the model's output)
/- DL 3.500 art. 85: health contribution 7 % of the taxable pay up to 60 UF. 60 x 39 727,96 = 2 383 677,6 -> 2 383 678.
   pay 1 000 000: 70 000; pay 2 383 678 (the cap): 7 % = 166 857,46 -> 166 857; pay 5 000 000: capped, 166 857. -/
-- provenance: statute (DL 3.500 art. 85 7 % up to 60 UF, via anchors anchor_ClTax26_ratePensionHealth / anchor_ClTax26_pensionCapUFTenths)
#guard ClTax26.pensionContrib 1000000 0 == 70000
#guard ClTax26.pensionContrib 2383678 0 == 166857
#guard ClTax26.pensionContrib 5000000 0 == 166857
-- B6 statute tests: end
