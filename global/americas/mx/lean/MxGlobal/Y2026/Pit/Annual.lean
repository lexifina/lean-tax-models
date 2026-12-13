import MxGlobal.Y2026.Pit.Wage

-- Copied from the vendored 1.x `MxTax/Annual.lean` by y2026/tools/pit_copy.py (namespace MxTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# One person's annual ISR (LISR Título IV): art. 152 on the accumulated income less art. 151 deductions, the
subsidy and dividend credits, the definitive 10 % taxes, RESICO and the own-company option

Mexico taxes each individual separately (there is no joint return), so a household is the sum of its adults.
Amounts are centavos; taxes before rounding are ticks (centavos × 10,000).
-/

namespace MxTax26
open TaxKernel

/-- The regime of a person's business income (LISR Título IV): Cap. II Sección I (`general`, the statutory default),
RESICO (art. 113-E option, `resico`), or the activity run through an own company paying the 30 % CIT and distributing
the rest as dividends (`company`). L057/L018 (reviewer D4 2026-12-12): was a String compared with literals; an input value
outside the list was silently the general regime. It is now read by `Regime.ofString?`, and a value outside the list
is read as `general` and reported (`MxTax26.inputNotes`). -/
inductive Regime where
  | general | resico | company
  deriving Repr, Inhabited, BEq, DecidableEq

def Regime.name : Regime → String
  | .general => "general" | .resico => "resico" | .company => "company"

def Regime.ofString? : String → Option Regime
  | "general" => some .general | "resico" => some .resico | "company" => some .company | _ => none

-- provenance: property (the reader is the inverse of the name for every regime)
theorem Regime.ofString?_name (r : Regime) : Regime.ofString? r.name = some r := by cases r <;> rfl

/-- The art. 140 choice for dividends (`mxDividendCredit`): `best` (the gross-up and credit when it lowers the tax),
`credit` (always), `noCredit` (never; input `"none"`). L057/L018 (reviewer D4 2026-12-12): was a String; a value outside
the list is read as `best` and reported (`MxTax26.inputNotes`). -/
inductive DivCredit where
  | best | credit | noCredit
  deriving Repr, Inhabited, BEq, DecidableEq

def DivCredit.name : DivCredit → String
  | .best => "best" | .credit => "credit" | .noCredit => "none"

def DivCredit.ofString? : String → Option DivCredit
  | "best" => some .best | "credit" => some .credit | "none" => some .noCredit | _ => none

-- provenance: property (the reader is the inverse of the name for every choice)
theorem DivCredit.ofString?_name (d : DivCredit) : DivCredit.ofString? d.name = some d := by cases d <;> rfl

structure PersonIn where
  wage : WageIn := {}
  /-- pesos: jubilaciones / pensiones (art. 93 fr. IV, Cap. I) -/
  pension : Int := 0
  /-- pesos: net profit of an actividad empresarial / profesional (Cap. II Sección I, arts. 100-110) -/
  se : Int := 0
  /-- pesos: gross revenue of that activity (RESICO is a tax on revenue); default = `se` -/
  seRevenue : Int := 0
  /-- "general" (statutory default), "resico" (art. 113-E option), "company" (activity run through an own company
  paying the 30 % CIT and distributing the rest as dividends) -/
  regime : Regime := .general
  interest : Int := 0
  dividends : Int := 0
  capitalGains : Int := 0
  rental : Int := 0
  rentalResicoPayment : Option Int := none
  acquisitionGross : Int := 0
  acquisitionTaxable : Int := 0
  charitable : Int := 0
  homeLoanInterest : Int := 0
  ppr : Int := 0
  rentBlind : Bool := true
  /-- "best" (the taxpayer takes the art. 140 gross-up and credit when it lowers the tax), "credit", "none" -/
  divCredit : DivCredit := .best
  deriving Repr, Inhabited

/-- One person's 2026 result. Units (L065, reviewer D2): every amount is MXN for the whole tax year; `subsidyMonths`
and `resicoMonths` are numbers of months (0..12). `notes` (L018, reviewer D4 2026-12-12): what the person's result does
not apply as asked (RESICO elected but barred by art. 113-E); reported in the household's `unsupported`. -/
structure PersonOut where
  exemptWages : Int := 0
  taxableWages : Int := 0
  pensionTaxable : Int := 0
  seAccumulated : Int := 0
  rentalAccumulated : Int := 0
  dividendsAccumulated : Int := 0
  acumulables : Int := 0
  totalIncome : Int := 0
  donations : Int := 0
  homeLoanInterest : Int := 0
  ppr : Int := 0
  base : Int := 0
  tax152 : Int := 0
  subsidy : Int := 0
  subsidyApplied : Int := 0
  subsidyMonths : Int := 0
  dividendCredit : Int := 0
  isr : Int := 0
  usedDividendCredit : Bool := false
  divAdditional : Int := 0
  cgTax : Int := 0
  resicoTax : Int := 0
  resicoApplies : Bool := false
  resicoMonths : Int := 0
  companyCit : Int := 0
  withheld : Int := 0
  imss : Imss := {}
  notes : List String := []
  deriving Repr, Inhabited

/-- Art. 113-F "TABLA ANUAL": the single rate on the whole revenue (not a marginal rate). -/
def resicoRate (revC : Int) : Int :=
  match resicoAnnual.find? (fun p => revC ≤ p.1) with
  | some p => p.2
  | none => 0

/-- RESICO annual tax on revenue `revC` centavos, ticks: "Tasa aplicable" × the whole revenue. -/
def resicoTicks (revC : Int) : Int := resicoRate revC * pos revC

/-- Art. 93 fr. IV: the exempt part of a pension, 15 UMA a day for 365 days, centavos. -/
def pensionExempt (Y : MxYear := mxY2025) : Int := pensionExemptDays * Y.umaDaily * 365

/-- The art. 152 tax of one variant (with or without the art. 140 gross-up), ticks, and its pieces. -/
structure Variant where
  acum : Int
  don : Int
  homeLoanInterest : Int
  ppr : Int
  base : Int
  tax152 : Int
  credit : Int
  isr : Int
  divAcc : Int

def variant (p : PersonIn) (other totalIncome divC : Int) (gross : Bool) : Variant :=
  let divAcc := if gross then mulDivHU divC grossUpNum grossUpDen else divC
  let credit := if gross then mulDivHU divAcc citRate BP else 0
  let acum := other + divAcc
  -- art. 151 fr. III: donativos up to 7 % of ingresos acumulables (of the previous year: taken as this year's)
  let don0 := min (cts (pos p.charitable)) (mulDivHU (pos acum) donPct BP)
  -- art. 151 último párrafo: the overall cap (fr. V excluded)
  let cap := min (dedCapUma * (mxYearAll p.wage.yr).umaAnnual) (mulDivHU (pos totalIncome) dedCapPct BP)
  let don := min don0 cap
  let homeLoanInterest := min (cts (pos p.homeLoanInterest)) (cap - don) -- LISR art. 151 fr. IV y último párrafo
  -- art. 151 fr. V: 10 % of ingresos acumulables, at most 5 annual UMA
  let ppr := min (cts (pos p.ppr)) (min (mulDivHU (pos acum) pprPct BP) (pprCapUma * (mxYearAll p.wage.yr).umaAnnual))
  let base := pos (acum - don - homeLoanInterest - ppr)
  let t := tarifaTicks (tarifa152Y p.wage.yr) base
  let sub := p.wage.subsidyTotal
  -- SE-2024 art. Tercero fr. III: no tax and nothing paid when the subsidies exceed the tax; art. 152: the
  -- company's tax credited under art. 140 is not refunded ("únicamente se podrá solicitar la devolución ... del
  -- impuesto efectivamente pagado o que le hubiera sido retenido")
  let isr := pos (t - sub * BP - credit * BP)
  { acum, don, homeLoanInterest, ppr, base, tax152 := t, credit, isr, divAcc }

/-- Leaving RESICO during the year (art. 113-E tercer párrafo: "a partir del mes siguiente a la fecha en que tales
ingresos excedan la referida cantidad"; RMF 2025 regla 3.13.5 fr. I: the RESICO payments of the earlier months
stay definitive and the general regime covers "únicamente ... los meses que restan"). With revenue earned evenly,
the months in RESICO are those up to and including the month in which cumulative revenue first exceeds
3,500,000: `min 12 (⌊42,000,000 / R⌋ + 1)`. -/
def resicoMonths (revC : Int) : Int :=
  if revC ≤ resicoLimit then 12 else min 12 (resicoLimit * 12 / revC + 1)

/-- RESICO tax, ticks. Up to 3,500,000 the annual table (art. 113-F). Above, the months spent in RESICO paid the
monthly table (art. 113-E) on revenue above 291,666.67 a month, i.e. 2.50 %; when the excess comes only in
December the whole year stays in RESICO and the annual table has no row for it (reading: its last rate, 2.50 %). -/
def resicoTax (revC : Int) : Int :=
  if revC ≤ resicoLimit then resicoTicks revC
  else divR .halfUp (250 * revC * resicoMonths revC) 12

def personTax (p : PersonIn) : PersonOut :=
  let w := p.wage
  let revenue := if p.seRevenue = 0 then p.se else p.seRevenue
  -- 2 Dec 2026: LISR art. 113-E párrafo sexto: RESICO may be combined with Cap. I wages and
  -- Cap. VI interest only "siempre que el total de los ingresos obtenidos ... en su conjunto, no excedan" 3,500,000;
  -- párrafo octavo fr. IV bars those who receive ingresos asimilados a salarios. Otherwise the general regime applies.
  let resicoApplies := p.regime == .resico && !p.wage.asimilado &&
    ((p.wage.wages ≤ 0 && p.interest ≤ 0) || cts (pos p.wage.wages + pos revenue + pos p.interest) ≤ resicoLimit)
  let rm := if resicoApplies then resicoMonths (cts revenue) else 0
  let company := p.regime == .company
  let cit := if company then mulDivHU (cts (pos p.se)) citRate BP else 0
  let companyDiv := if company then cts (pos p.se) - cit else 0
  let seAcc := if company then 0 else if resicoApplies then mulDivHU (cts p.se) (12 - rm) 12 else cts p.se
  let pensionTaxable := pos (cts p.pension - pensionExempt (mxYearAll p.wage.yr))
  let rentAcc := if p.rentalResicoPayment.isSome then 0 else
    if p.rentBlind then cts p.rental - mulDivHU (cts p.rental) rentBlindPct BP else cts p.rental
  let divC := cts (pos p.dividends) + companyDiv
  let other := w.taxable + pensionTaxable + seAcc + rentAcc + cts p.interest + p.acquisitionTaxable
  let totalIncome := cts (pos w.wages + pos p.pension + pos p.rental + pos p.interest + pos p.dividends
    + pos p.capitalGains) + (if resicoApplies then cts revenue else if company then companyDiv else cts p.se) + p.acquisitionGross
  let vNo := variant p other totalIncome divC false
  let vYes := variant p other totalIncome divC true
  let useCredit := if p.divCredit == .credit then true else if p.divCredit == .noCredit then false
    else decide (0 < divC) && decide (vYes.isr < vNo.isr)
  let v := if useCredit then vYes else vNo
  { exemptWages := w.exempt, taxableWages := w.taxable, pensionTaxable, seAccumulated := seAcc,
    rentalAccumulated := rentAcc, dividendsAccumulated := v.divAcc, acumulables := v.acum, totalIncome,
    donations := v.don, homeLoanInterest := v.homeLoanInterest, ppr := v.ppr, base := v.base, tax152 := v.tax152, subsidy := w.subsidyTotal,
    subsidyApplied := w.subsidyApplied, subsidyMonths := w.subsidyMonths, dividendCredit := v.credit,
    isr := v.isr, usedDividendCredit := useCredit,
    divAdditional := divC * divAddRate, cgTax := cts (pos p.capitalGains) * cgRate,
    resicoTax := match p.rentalResicoPayment with
      | some payment => cts payment * BP
      | none => if resicoApplies then resicoTax (cts revenue) else 0,
    resicoApplies, resicoMonths := rm,
    companyCit := cit, withheld := w.withheldTotal, imss := imssOf w,
    notes := if p.regime == .resico && !resicoApplies then
      ["mxRegime \"resico\": barred by LISR art. 113-E (ingresos asimilados a salarios, or wages, revenue and interest above 3,500,000): general regime applied"]
      else [] }

/-- The person's federal ISR in pesos: the annual tax and the definitive 10 % taxes and RESICO, each paid
separately and rounded by CFF art. 20. -/
def PersonOut.isrPesos (o : PersonOut) : Int :=
  cffPesos (ticksToCentavos o.isr) + cffPesos (ticksToCentavos o.divAdditional)
    + cffPesos (ticksToCentavos o.cgTax) + cffPesos (ticksToCentavos o.resicoTax)

end MxTax26

-- B2 statute tests: begin (expected values hand-computed from LISR art. 113-E "TABLA ANUAL" as quoted in Params.lean; not the model's output)
-- provenance: statute (LISR art. 113-E tabla anual: "Hasta 300,000.00 1.00%", "Hasta 600,000.00 1.10%", "Hasta 1,000,000.00 1.50%", "Hasta 2,500,000.00 2.00%", "Hasta 3,500,000.00 2.50%", on the whole income, quoted): income at each limit and one centavo above
#guard MxTax26.resicoRate 30000000 == 100
#guard MxTax26.resicoRate 30000001 == 110
#guard MxTax26.resicoRate 60000000 == 110
#guard MxTax26.resicoRate 60000001 == 150
#guard MxTax26.resicoRate 100000000 == 150
#guard MxTax26.resicoRate 100000001 == 200
#guard MxTax26.resicoRate 250000000 == 200
#guard MxTax26.resicoRate 250000001 == 250
#guard MxTax26.resicoRate 350000000 == 250
#guard MxTax26.resicoTicks 30000000 == 3000000000
#guard MxTax26.resicoTicks 350000000 == 87500000000
-- B2 statute tests: end

-- B5 statute tests: begin (centavos; expected values by arithmetic from the anchored amounts (Anchors.lean) and the quoted provisions; not the model's output)
-- provenance: statute (LISR art. 93 penúltimo párrafo: previsión social exempt in full while salary + previsión do not exceed "siete veces" the annual UMA; above it, exempt "hasta de un salario mínimo general ... elevado al año" or the room to the 7x limit if larger, via anchor anchor_A11_MxTax26_psLimitUma): annual UMA taken as 100,000.00 pesos
#guard MxTax26.psExempt 40000000 20000000 10000000 == 20000000
#guard MxTax26.psExempt 50000000 20000000 10000000 == 20000000
#guard MxTax26.psExempt 50000000 20000001 10000000 == 20000000
#guard MxTax26.psExempt 50000000 25000000 10000000 == 20000000
#guard MxTax26.psExempt 65000000 20000000 10000000 == 10000000
-- provenance: statute (LSS art. 28: SBC "límite superior el equivalente a veinticinco veces" the UMA; art. 106 fr. II: the extra quota on the SBC above "tres veces", via anchors anchor_A11_MxTax26_sbcCapUma, anchor_A11_MxTax26_excessUma): daily UMA 100.00 pesos, 365 days: cap 91,250,000, excess floor 10,950,000 centavos
#guard MxTax26.branch365 100000000 365 10000 400 true == 11723800000000
#guard MxTax26.branch365 100000000 365 10000 250 false == 8326562500000
#guard MxTax26.branch365 5000000 365 10000 400 true == 0
#guard MxTax26.branch365 91250001 1 10000 1 false == 91250000
#guard MxTax26.branch365 10950001 1 10000 1 true == 1
-- provenance: statute (LSS art. 107 fr. II 0.25 %, art. 25 0.375 %, art. 147 0.625 %, art. 168 fr. II b) 1.125 %, art. 106 fr. II 0.40 % above 3 UMA; UMA 2026 annual 42,794.64 pesos (INEGI, DOF 9.1.2026), via anchors anchor_A11_MxTax26_rDinero, anchor_A11_MxTax26_rPensionados, anchor_A11_MxTax26_rInvalidez, anchor_A11_MxTax26_rCesantia, anchor_A11_MxTax26_rExcess): annual wage 200,000 pesos, OECD convention, 2026
#guard (MxTax26.imssOf { wages := 200000, imssOecd := true, yr := 2026 }).dinero == 50000
#guard (MxTax26.imssOf { wages := 200000, imssOecd := true, yr := 2026 }).pensionados == 75000
#guard (MxTax26.imssOf { wages := 200000, imssOecd := true, yr := 2026 }).invalidez == 125000
#guard (MxTax26.imssOf { wages := 200000, imssOecd := true, yr := 2026 }).cesantia == 225000
#guard (MxTax26.imssOf { wages := 200000, imssOecd := true, yr := 2026 }).excess == 28646
-- provenance: statute (LISR art. 93 fr. IV: pensions exempt while "su monto diario no exceda de quince veces" the minimum (read as UMA); UMA 2026 daily 117.31 pesos, via anchor anchor_A11_MxTax26_pensionExemptDays): 15 x 117.31 x 365
#guard MxTax26.pensionExempt MxTax26.mxY2026 == 64227225
-- B5 statute tests: end

-- B8 statute tests: begin
/- B8 (wrong-number detection): RESICO 2026, LISR art. 113-F table (law/lisr-art113-f_gl_20240402.txt: "Hasta 300,000.00
1.00% Hasta 600,000.00 1.10% ... Hasta 3,500,000.00 2.50%") and art. 113-E tercer párrafo (law/lisr-art113-e: "a partir
del mes siguiente a la fecha en que tales ingresos excedan" 3,500,000). Amounts in centavos, tax in ticks (centavos x
10,000). 300,000.00 -> 1 % = 3,000.00; 300,000.01 -> 1.10 %; 3,500,000.00 -> 2.5 % = 87,500.00 and 12 months; revenue
4,200,000.00 earned evenly passes 3,500,000 in month 11: 11 months at 2.5 % of 350,000.00 a month = 96,250.00;
7,000,000.00 reaches 3,500,000 at the end of month 6 and exceeds it in month 7: 7 months. 1,000,000.00 ("Hasta
1,000,000.00 1.50%") -> 15,000.00. -/
-- provenance: statute (LISR arts. 113-E, 113-F, law/lisr-art113-e_gl_20240402.txt, law/lisr-art113-f_gl_20240402.txt)
#guard MxTax26.resicoMonths 350000000 == 12 && MxTax26.resicoMonths 420000000 == 11 && MxTax26.resicoMonths 700000000 == 7
#guard MxTax26.resicoTax 420000000 == 96250000000
#guard MxTax26.resicoTax 350000000 == 87500000000
#guard MxTax26.resicoTax 30000000 == 3000000000
#guard MxTax26.resicoTax 30000001 == 3300000110
#guard MxTax26.resicoTax 100000000 == 15000000000
-- B8 statute tests: end
