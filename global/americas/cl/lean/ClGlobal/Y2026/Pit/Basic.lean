import ClGlobal.Y2026.Pit.Params
import ClTax.Basic

-- Copied from the vendored 1.x `ClTax/Basic.lean` (namespace ClTax26); only the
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

/-- DL 3.500 art. 17 inc. 1 mandatory 10 % AFP contribution (for art. 20 O 10x APV-A limit). -/
def afpArt17Year (annual : Int) (profile : ClTax.PensionPayroll) : Int :=
  if annual ≤ 0 || profile.oldAge then 0 else
  months.foldl (fun acc i =>
    let b := min (monthOf annual i) (ufCap (topeUFTenthsOfMonth i) (at! ufPrev i))
    acc + divR .halfUp (b * rateAFP) BP) 0

/-- DL 3.500 art. 20 O (version 2026-11-30): APV Régimen A 15 % fiscal bonus, capped at 6 Dec UTM (436,812)
and qualifying savings capped at 10x annual art. 17 inc. 1 mandatory AFP contributions. -/
def apvRegimeABonus (apvA wage : Int) (profile : ClTax.PensionPayroll) : Int :=
  if apvA ≤ 0 then 0 else
  let qual := min apvA (10 * afpArt17Year wage profile)
  min (divR .halfUp (qual * 1500) BP) (6 * utm.getLast!)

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
    (profile : ClTax.PensionPayroll := {}) (apvB : Int := 0) : Person :=
  let w := payerYear (fun gross i =>
    wageMonth cm gross i (if profile.oldAge then monthOf pension i else 0) profile (monthOf apvB i)) wage
  let p := payerYear (fun gross i => pensionMonth gross i profile.firstOfMonth) pension
  let feesNet := if fees ≤ 0 then 0 else fees - min (divR .down (fees * presumedRate) BP) (presumedCapUTA * utaDec)
  let onlyDependent := fees ≤ 0 && rent ≤ 0
  let intTaxable := if interest ≤ 0 then 0 else
    if onlyDependent && interest ≤ interestExemptUTM * 69542 then 0 else interest
  let other := feesNet + intTaxable + pos rent
  let twoPayers := wage > 0 && pension > 0
  let overlay := other > 0 || twoPayers || reliquidar
  let total := w.baseAdj + p.baseAdj + other
  let credit := w.taxAdj + p.taxAdj
  let gc := if overlay then gcTax total else 0
  let extra :=
    if other > 0 then pos (gc - credit)                     -- art. 54 N° 3, 56: excess credit not refunded
    else if twoPayers then (if reliquidar then gc - credit else pos (gc - credit))  -- art. 47 inc. 1 / inc. 3
    else if reliquidar then min 0 (gc - credit)             -- art. 47 inc. 3: optional, for a refund only
    else 0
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

def out (args : List String) (c : Canon) : Out :=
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
    let a := (arrField c.raw "adults").getD index Lean.Json.null
    a.getObjValD "resident" == Lean.Json.bool false || a.getObjValD "taxResident" == Lean.Json.bool false
  let adultInt (index : Nat) (k : String) : Int :=
    let a := (arrField c.raw "adults").getD index Lean.Json.null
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
  let ps := rows.map fun ((((a, profile), i), r), k) =>
    if nrA k then person reliq cm a.wages a.pension a.selfEmployment 0 0 profile (apvBOf k)
    else person reliq cm a.wages a.pension a.selfEmployment i r profile (apvBOf k)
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
    -- Y2026
    ["2026: UTM / UTA of SII 2026 applied; the UF by month (AFP, health and AFC topes in pesos), IPC and the AFP commission at 2025 values (not read for 2026: incomplete, builder_query)"] ++
    (if c.dividends != 0 then ["dividends: global complementario with the art. 56 N° 3 first-category credit depends on the company's regime and registers (LIR art. 14); not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: listed shares (LIR art. 107 / art. 17 N° 8) not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: honorarios under LIR art. 42 N° 2 with art. 50 presumed expenses; the independent contributions (DL 3.500 art. 89-92) are not modelled"] else []) ++
    (if c.rentalIncome != 0 then ["rentalIncome: taken as net renta efectiva in global complementario; DFL 2 exemptions and expenses not modelled"] else []) ++
    (if c.charitable != 0 || c.pensionContributions != 0 then ["charitable/pensionContributions: LIR art. 42 bis (APV) and donation credits not modelled"] else []) ++
    (if (c.int? "clAfpCommission").isNone && !oecd then ["AFP commission (DL 3.500 art. 17 inc. 2, fixed by each AFP, not by statute): pass clAfpCommission (basis points) to deduct it"] else []) ++
    ["asignación familiar, aporte familiar permanente, bolsillo familiar electrónico and the education credit of LIR art. 55 ter not modelled"] ++
    (if oecd then ["--oecd: OECD Taxing Wages conventions (employeeSocial = health only; AFP commission 1,15 %; annual scale at 12 x the June UTM)"] else [])
  let unsup := unsup ++ (if ia = 0 then [] else ["impuesto adicional (LIR arts. 59, 60): a non-resident adult's interest and rent at 35 %, final; the 4 % interest of art. 59 N° 1, the art. 63 credit for first-category tax paid on the rent and treaty rates are not modelled"])
  Out.make c "CL" "CLP" (iuTot + extra + ia) (employeeSocial := social) (benefits := apvBonus)
    (detail := [Out.d "impuestoUnico" iuTot, Out.d "globalComplementario" extra,
                Out.d "taxableIncome" (sumInts (ps.map fun p => p.wage.base + p.pension.base + p.fees + p.interest + p.rent)),
                Out.d "afpHealthCesantia" social,
                Out.dBool "annualOverlay" (ps.any (·.overlay))] ++ (if ia = 0 then [] else [Out.d "impuestoAdicional" ia]) ++ (if apvBonus = 0 then [] else [Out.d "apvRegimeABonus" apvBonus]))
    (unsupported := unsup)

def country : Country :=
  { code := "CL", name := "Chile (impuesto único de segunda categoría + global complementario)", currency := "CLP",
    year := "2026", compute := out [], computeWith := out }

end ClTax26
