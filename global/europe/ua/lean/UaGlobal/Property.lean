import UaGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# UA 2025: Property family not reached (grade C)

* 4400 Real-estate transfer and stamp duties (Податковий кодекс / державне мито (1 %); ПДФО on the seller): tried not read in the P5 pass; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (Податковий кодекс ст. 266 (податок на нерухоме майно, Київ)): tried not read in the P5 pass; would unlock: the act and the reference municipality's 2025 rate (registry choice)


## 4400 Державне мито (real estate sales) (pass 6)
Source: PwC Worldwide Tax Summaries, Ukraine, Corporate - Other taxes, accessed 2025-06-22 (an archived copy; `law/pwc_corpother_wb2025.txt`).
* державне мито 1 %: real estate sales, commodity-exchange operations

* **4100 Recurrent property tax (pass 6 note, grade C)**: Податковий кодекс ст. 266 (податок на нерухоме майно, Київ): податок на нерухоме майно: per-m2 rates set by local councils (up to 1,5 % of the minimum wage per m2) with a per-dwelling area exemption; Kyiv decision not read (pass 6 note (PwC WWTS 2025 captures on disk))
-/

namespace UaGlobal.Property
open TaxKernel TaxKernel.Global

/-- Декрет КМУ про державне мито (1 % of the sale price of real estate) -/
def p6mito : TransferDuty := { name := "Державне мито (real estate sales)", sched := Schedule.flat 100, kinds := [.home, .realEstate, .land] }

-- provenance: property (well-formedness of the parameter record)
theorem p6mito_valid : TaxKernel.Global.TransferDuty.wf p6mito = true := by decide

/-- National assessment formula, ПКУ 266.4.1, 266.4.3, 266.7.1-1.
Both official editions 15.06.2025 / 17.09.2026, URLs and hashes:
ownua/LAW_PROPERTY_20261128.md. The local UAH/m² rate is an input, not a city tariff.
266.4.1: "на 60 кв. метрів" / "на 120 кв. метрів".
266.4.3: "перевищує п’ятикратний розмір"; income use removes the relief.
266.7.1-1: "перевищує 300 квадратних метрів (для квартири) та/або 500"
and "збільшується на 25000 гривень на рік". -/
def annualAreaTax (apartment house incomeUse : Bool) (area rate : Int) : Int :=
  let allowance := if apartment then 60 else if house then 120 else 0
  let relief := if incomeUse || area > 5 * allowance then 0 else allowance
  let extra := if (apartment && area > 300) || (house && area > 500) then 25000 else 0
  pos (area - relief) * rate + extra

/-- The official DPS form uses zero-based months. Dates are ownership facts;
266.8.1 taxes the acquisition month and excludes the disposal month. -/
def assessmentDate (j : Lean.Json) (key : String) : Option (Int × Int) := do
  let xs := arrField j key
  let day ← ((xs[0]?).bind (fun x => x.getStr?.toOption)).bind String.toInt?
  let month ← ((xs[1]?).bind (fun x => x.getStr?.toOption)).bind String.toInt?
  let year ← ((xs[2]?).bind (fun x => x.getStr?.toOption)).bind String.toInt?
  if day < 1 || day > 31 || month < 0 || month > 11 || year < 1 then none
  else some (year, month)

/-- One privately or fractionally owned apartment, house or office, integral area and rate.
The caller supplies the assessment facts and local rate. DPS form codes
103/101/253 mean apartment/house/office (held official page hash in the evidence).
266.5.1: "не перевищує 1,5 відсотка" of the January minimum wage.
Budget 4059-IX art.8 (2025): "8000 гривень"; 4695-IX art.8 (2026): "8647 гривень".
No local ordinance, additional relief, joint title or multiple-property allocation
is inferred. Fractional residential title on whole objects above the300/500m²
supplement boundaries is outside this assessment; no ambiguous division is inferred. -/
def areaAssessment (g : CanonGlobal) : Option (Int × Int) := do
  let j ← (g.raw.getObjVal? TaxKernel.K.«uaCalculatorInputs».name).toOption
  let totalArea ← (j.getObjVal? TaxKernel.K.«area».name >>= Lean.Json.getInt?).toOption
  let ownership := TaxKernel.K.«ownership».str j
  -- ПКУ266.1.2(a): "кожна з цих осіб за належну їй частку".
  -- Official form: "Розмір частки володіння (кв. м)", not a percentage.
  let area ← if ownership == "part" then
    (j.getObjVal? TaxKernel.K.«share».name >>= Lean.Json.getInt?).toOption else some totalArea
  let rate ← (j.getObjVal? TaxKernel.K.«rate».name >>= Lean.Json.getInt?).toOption
  let start ← assessmentDate j "start"
  let stop ← assessmentDate j "stop"
  let y : Int := g.year
  let minimum := if g.year == 2026 then 8647 else 8000
  let apartment := TaxKernel.K.«type».str j == "residential" && TaxKernel.K.«code».str j == "103"
  let house := TaxKernel.K.«type».str j == "residential" && TaxKernel.K.«code».str j == "101"
  let office := TaxKernel.K.«type».str j == "untenable" && TaxKernel.K.«code».str j == "253"
  let income := TaxKernel.K.«income@text».str j
  if g.entity != .household || (g.year != 2025 && g.year != 2026) ||
      g.assets.length != 1 || !(g.assets.all (·.kind.isRealEstate)) ||
      strField ((TaxKernel.K.«assets».arr g.raw)[0]?.getD Lean.Json.null) "country" != "UA" ||
      (ownership != "private" && ownership != "part") || (!apartment && !house && !office) ||
      totalArea < 0 || area > totalArea ||
      (ownership == "part" && ((apartment && totalArea > 300) || (house && totalArea > 500))) ||
      (income != "yes" && income != "no") || area < 0 || rate < 0 ||
      rate * 1000 > minimum * 15 || TaxKernel.K.«uaTaxYear».int g.raw (-1) != y ||
      TaxKernel.K.«uaPropertyExempt».bool g.raw || TaxKernel.K.«uaPropertyAdditionalLocalRelief».bool g.raw then none
  else
    let first := if start.1 < y then 0 else if start.1 > y then 12 else start.2
    let last := if stop.1 > y then 12 else if stop.1 < y then 0 else stop.2
    let months := pos (last - first)
    let annual := annualAreaTax apartment house (income == "yes") area rate
    some (area, divR .halfUp (annual * months) 12)

def areaFamily : Family :=
  { name := "4100 Property area assessment", covers := [.propertyRecurrent],
    run := fun _ g _ => match areaAssessment g with
      | none => []
      | some (area, due) =>
        [flatCharge .propertyRecurrent "Податок на нерухоме майно" due
          (level := .local) (base := area) (event := "single property")
          (statute := "ПКУ266.1.2(a),266.4.1,266.4.3,266.5.1,266.7.1,266.7.1-1,266.8.1; national formula with declared local rate, 2025/2026")] }

def propertyNotes (g : CanonGlobal) : List String :=
  if (g.raw.getObjVal? TaxKernel.K.«uaCalculatorInputs».name).isOk then
    if (areaAssessment g).isSome then
      ["4100: single private or fractional ordinary property; supplied local rate is conditional, municipality and local ordinance are not verified; special exemptions and additional local relief are outside this assessment; integral area/rate and whole-UAH output"]
    else ["4100: assessment requires one private or eligible fractional apartment/house/office, year-matched facts, integral area/rate within the national ceiling and ownership dates; joint title, fractional large residential objects, special relief and multiple properties are not modelled"]
  else if g.assets.any (·.kind.isRealEstate) then
    ["4100: property area, class, local rate and ownership-period facts are required"] else []

-- Article266.4.3 says exceeds, so equality retains the area allowance.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard annualAreaTax true false false 300 80 == 19200
#guard annualAreaTax false true false 600 80 == 63400

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Державне мито (real estate sales)", covers := [.transactions],
     run := fun args g prev =>
       p6mito.charges g.purchases "Декрет КМУ про державне мито (1 % of the sale price of real estate)" }, areaFamily]

def absent : List Absent :=
  []

def notes : List String := ["UA 4400 Державне мито (real estate sales): PwC WWTS Corporate - Other taxes, 2025-06-22 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  propertyNotes g
  ++ (if !g.purchases.isEmpty then ["4400 the 1 % levy to the Pension Fund on real estate purchases (not in the source) not modelled"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6mito.amount { kind := .home, price := 200000 } == 2000
#guard p6mito.amount { kind := .home, price := 2000000 } == 20000
#guard p6mito.amount { kind := .vehicle, price := 100000 } == 0


-- provenance: statute (law/ptk_wb20261012.txt 266.4.1 "60 кв. метрів"/"120 кв. метрів", 266.4.3 "перевищує п’ятикратний розмір", 266.7.1-1 "300 квадратних метрів (для квартири) та/або 500", "25000 гривень на рік"; apartment 301 m2 > 5 x 60 = 300: no relief, 301 x 80 = 24,080 + 25,000 = 49,080)
#guard annualAreaTax true false false 301 80 == 49080
-- provenance: statute (law/ptk_wb20261012.txt 266.4.1 "60 кв. метрів"/"120 кв. метрів", 266.4.3 "перевищує п’ятикратний розмір", 266.7.1-1 "300 квадратних метрів (для квартири) та/або 500", "25000 гривень на рік"; apartment 300 m2 not above 300: relief 60, 240 x 80 = 19,200)
#guard annualAreaTax true false false 300 80 == 19200
-- provenance: statute (law/ptk_wb20261012.txt 266.4.1 "60 кв. метрів"/"120 кв. метрів", 266.4.3 "перевищує п’ятикратний розмір", 266.7.1-1 "300 квадратних метрів (для квартири) та/або 500", "25000 гривень на рік"; house 500 m2: relief 120, 380 x 80 = 30,400)
#guard annualAreaTax false true false 500 80 == 30400
-- provenance: statute (law/ptk_wb20261012.txt 266.4.1 "60 кв. метрів"/"120 кв. метрів", 266.4.3 "перевищує п’ятикратний розмір", 266.7.1-1 "300 квадратних метрів (для квартири) та/або 500", "25000 гривень на рік"; house 501 m2 > 500: relief 120, 381 x 80 = 30,480 + 25,000 = 55,480)
#guard annualAreaTax false true false 501 80 == 55480
-- provenance: statute (law/ptk_wb20261012.txt 266.4.1 "60 кв. метрів"/"120 кв. метрів", 266.4.3 "перевищує п’ятикратний розмір", 266.7.1-1 "300 квадратних метрів (для квартири) та/або 500", "25000 гривень на рік"; apartment used for income: no relief, 300 x 80 = 24,000)
#guard annualAreaTax true false true 300 80 == 24000

end UaGlobal.Property
