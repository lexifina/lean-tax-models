import EsGlobal.Y2026.Pit.Work

-- Copied from the vendored 1.x `ESTax/Assess.lean` by y2026/tools/pit_copy.py (namespace ESTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# One declaración (individual or conjunta): from rentas to cuota diferencial (LIRPF Títulos II-VII)

A `Member` is one person's income in cents. A `Ret` is one declaración: one member (tributación individual) or the
members of a unidad familiar (art. 82, tributación conjunta), with the mínimos and the household-level deductions
already worked out by `Household.lean`.
-/

namespace ESTax26
open TaxKernel

structure Member where
  age : Nat := 40
  /-- rendimientos íntegros del trabajo from employment (art. 17.1), cents -/
  wages : Int := 0
  /-- pensions (art. 17.2 a) 1.º): rendimientos del trabajo, no contributions -/
  pension : Int := 0
  /-- rendimiento neto de actividades económicas (taken as net, after own RETA cuotas) -/
  selfEmp : Int := 0
  /-- rendimiento neto del capital inmobiliario, after any art. 23.2 reducción -/
  rental : Int := 0
  /-- renta del ahorro (art. 46): interest, dividends, gains on listed shares -/
  savings : Int := 0
  /-- aportaciones a planes de pensiones (art. 51.1) -/
  pensionContrib : Int := 0
  employerPlan : Int := 0
  /-- donativos (Ley 49/2002 art. 17) -/
  charitable : Int := 0
  /-- optional weekly hours, hundredths; absent hours use the disclosed SMI-based assumption -/
  hoursPerWeek : Option Int := none
  /-- optional Social Security contribution group 1–11 -/
  contributionGroup : Option Nat := none
  /-- Ordinary General-Regime employee in the declared group for all twelve months. -/
  fullYearFullTime : Bool := false
  /-- Annual Social Security contribution base override in cents when cash-pay shortfall applies (LGSS art. 147.1). -/
  sscWages : Option Int := none
  workContributionsPaid : Option Int := none
  /-- ejercicio (round 5): selects the `YP` record -/
  year : Nat := 2025
  deriving Repr, Inhabited

def Member.yp (m : Member) : YP := ypFor m.year
def Member.sscBase (m : Member) : Int :=
  if m.fullYearFullTime then m.sscWages.getD m.wages else m.wages
def Member.ss (m : Member) : Int :=
  ssEmployeeProfileY m.yp m.sscBase m.hoursPerWeek m.contributionGroup m.fullYearFullTime
def Member.rit (m : Member) : Int := m.wages + m.pension
/-- Rendimiento neto for art. 20 (after art. 19.2 a)-e); here only a), the contributions). -/
def Member.deductibleSSC (m : Member) : Int := m.workContributionsPaid.getD m.ss -- LIRPF art. 19.2(a): «Las cotizaciones a la Seguridad Social».
def Member.rnt20 (m : Member) : Int := m.rit - m.deductibleSSC
def Member.otros (m : Member) : Int := otrosGastosApplied m.rit m.deductibleSSC
/-- Rendimiento neto del trabajo before the art. 20 reducción (art. 19.1). -/
def Member.rntPre (m : Member) : Int := m.rnt20 - m.otros
/-- Rentas distintas de las del trabajo (art. 20, DA 61.ª), net. -/
def Member.otras (m : Member) : Int := m.selfEmp + m.rental + m.savings
/-- Base imponible (general + ahorro) of the member alone, with the art. 20 reducción of a lone return
(used for the Madrid income limits, which are per contribuyente). -/
def Member.biAlone (m : Member) : Int :=
  m.rntPre - min (red20Y m.yp m.rnt20 m.otras) (pos m.rntPre) + m.selfEmp + m.rental + pos m.savings

structure Ret where
  members : List Member
  /-- art. 84.2 3.º / 4.º reducción (0 for an individual return) -/
  redJoint : Int := 0
  ordinaryWorkExpense : Option Int := none
  /-- mínimo personal y familiar, state and Madrid (arts. 56-61; Madrid arts. 2-2 quater) -/
  minEst : Int
  minMad : Int
  /-- Madrid art. 4 deducción por nacimiento (already within its art. 18.1 limits) -/
  madNac : Int := 0
  /-- Madrid art. 14 applies (two or more descendants, family bases ≤ 24.744 €) -/
  madFam2 : Bool := false
  /-- refundable: art. 81 maternidad + art. 81 bis, for this return -/
  maternidad : Int := 0
  famNum : Int := 0
  /-- ejercicio (round 5) -/
  year : Nat := 2025
  deriving Repr, Inhabited

structure Liq where
  big : Int        -- Base imponible general antes de la reducción del art. 84.2 LIRPF (casilla 0435).
  bia : Int        -- Base imponible del ahorro antes de la reducción del art. 84.2 LIRPF (casilla 0460).
  red20 : Int
  redPP : Int      -- art. 51 reducción
  blg : Int
  bla : Int
  cie : Int        -- cuota íntegra estatal (general + ahorro)
  cia : Int        -- cuota íntegra autonómica
  donEst : Int
  donAut : Int
  madNac : Int
  madFam2 : Int
  cle : Int        -- cuota líquida estatal (art. 67)
  cla : Int        -- cuota líquida autonómica (art. 77)
  smi : Int        -- DA 61.ª deduction applied
  maternidad : Int
  famNum : Int
  /-- incomeTax (state) and localIncomeTax (Madrid), after all deductions; refundables on the state line -/
  stateTax : Int
  madridTax : Int
  deriving Repr, Inhabited

/-- Ley 49/2002 art. 19.1 on a base already limited by LIRPF art. 69.1. -/
def donativosDed (base : Int) : Int :=
  bpOf donR1 (min base donTramo) + bpOf donR2 (pos (base - donTramo))

structure IncomeBases where
  general : Int
  savings : Int
  workReduction : Int
  netWork : Int
  otherIncome : Int

def incomeBases (yp : YP) (members : List Member) (ordinaryWorkExpense : Option Int := none) : IncomeBases :=
  -- Trabajo (arts. 17-20). The art. 20 reducción is one amount per declaración, on the sum of the members'
  -- rendimientos (art. 84.2: "Los importes y límites cuantitativos ... se aplicarán en idéntica cuantía").
  let rnt20 := sumL (members.map Member.rnt20)
  let otras := sumL (members.map Member.otras)
  let rntPre := match ordinaryWorkExpense with
    | some expense => rnt20 - expense
    | none => sumL (members.map Member.rntPre)
  let red := min (red20Y yp rnt20 otras) (pos rntPre)
  -- Bases imponibles (arts. 45-49).
  let netWork := rntPre - red
  let general := netWork + sumL (members.map (·.selfEmp)) + sumL (members.map (·.rental))
  let savings := pos (sumL (members.map (·.savings)))
  { general, savings, workReduction := red, netWork, otherIncome := otras }

def liquidate (r : Ret) : Liq :=
  let yp := ypFor r.year
  let ms := r.members
  let basesBeforeJoint := incomeBases yp ms r.ordinaryWorkExpense
  let big0 := basesBeforeJoint.general
  let bia0 := basesBeforeJoint.savings
  -- art. 84.2 3.º/4.º: "se aplicará, en primer lugar, a la base imponible general sin que pueda resultar negativa ...
  -- El remanente, si lo hubiera, minorará la base imponible del ahorro".
  let rg := min r.redJoint (pos big0)
  let big := big0 - rg
  let bia := pos (bia0 - (r.redJoint - rg))
  -- art. 51-52 (per partícipe, art. 84.2 1.º); art. 50.1: base liquidable general not negative.
  let ppLim := ms.map fun m => min (pos m.pensionContrib + m.employerPlan)
    (min (ppLimite + min (eur 8500) m.employerPlan) (bpOf ppLimitePct (pos (m.rntPre + m.selfEmp)))) -- LIRPF art. 52.1: «30 por 100 ... rendimientos netos», «En 8.500 euros anuales ... contribuciones empresariales».
  let redPP := min (sumL ppLim) (pos big)
  let blg := pos (big - redPP)
  let bla := bia
  -- art. 56.2: the mínimo fills the general base first, the rest goes to the ahorro base.
  let mgE := min r.minEst blg
  let maE := min (pos (r.minEst - blg)) bla
  let mgM := min r.minMad blg
  let maM := min (pos (r.minMad - blg)) bla
  let generalEst := cuotaMinusMin escalaEstatal blg mgE
  let generalMad := cuotaMinusMin yp.escalaMadrid blg mgM
  let cie := generalEst + cuotaMinusMin yp.escalaAhorro bla maE
  let cia := generalMad + cuotaMinusMin yp.escalaAhorro bla maM
  -- donativos: art. 69.1 limit 10 % of base liquidable, 50 % on each cuota (arts. 67.1 b), 77.1 a)).
  let donBase := min (sumL (ms.map fun m => pos m.charitable)) (bpOf 1000 (blg + bla))
  let don := donativosDed donBase
  let donE := don / 2
  let donA := don - donE
  let cle := pos (cie - donE)
  -- Madrid deductions on the cuota íntegra autonómica (art. 77.1 b)); art. 14 last.
  let nac := min r.madNac (pos (cia - donA))
  let base14 := pos (cia - donA - nac)
  let f2 := if r.madFam2 then bpOf madFam2Pct base14 else 0
  let cla := pos (cia - donA - nac - f2)
  -- DA 61.ª: limited to the share of (cuota íntegra estatal + autonómica) of the net work income in the bases;
  -- subtracted from the cuota líquida total (after art. 80).
  let wages := sumL (ms.map (·.wages))
  let otrasSmi := basesBeforeJoint.otherIncome + sumL (ms.map (·.pension))
  let smi0 := smiAmountY yp wages otrasSmi
  let workNet := pos basesBeforeJoint.netWork
  let generalBase := pos big0
  let smiCap := if generalBase == 0 then 0 else mulDiv (generalEst + generalMad) (min workNet generalBase) generalBase -- LIRPF DA 61.1, arts. 63, 66, 74, 76: employment is in the general base, not the savings base.
  let smi := min (min smi0 smiCap) (cle + cla)
  let smiE := min smi cle
  let smiA := smi - smiE
  { big := big0, bia := bia0, red20 := basesBeforeJoint.workReduction, redPP, blg, bla, cie, cia, donEst := donE, donAut := donA, madNac := nac,
    madFam2 := f2, cle, cla, smi, maternidad := r.maternidad, famNum := r.famNum,
    stateTax := cle - smiE - r.maternidad - r.famNum, madridTax := cla - smiA }

def Liq.total (l : Liq) : Int := l.stateTax + l.madridTax

-- provenance: statute (LIRPF art. 52.1 "1.500 euros" + "8.500 euros anuales" de contribuciones empresariales, "30 por 100" de rendimientos netos; art. 69.1 donativos base "10 por 100 de la base liquidable"; Ley 49/2002 art. 19.1 80 % hasta 250 euros, 40 % resto. Self-employed 10,000,037 cents, own 300,000 + employer 900,000: limit min(1,200,000, 150,000 + min(850,000, 900,000) = 1,000,000, 30 % x 10,000,037 = 3,000,011) = 1,000,000; blg = 9,000,037; donation base min(2,000,000, 10 % x 9,000,037 = 900,003.7 -> 900,004); deduction 80 % x 25,000 = 20,000 + 40 % x 875,004 = 350,001.6 -> 350,002; total 370,002, half state 185,001, half regional 185,001)
#guard (let l := liquidate { members := [{ selfEmp := 10000037, pensionContrib := 300000, employerPlan := 900000, charitable := 2000000, year := 2026 }], minEst := 0, minMad := 0, year := 2026 }; (l.redPP, l.blg, l.donEst, l.donAut)) == (1000000, 9000037, 185001, 185001)

end ESTax26
