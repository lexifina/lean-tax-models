import CrGlobal.Pit

/-!
# CR 2025: capital income and gains of households (1100), stacked on the 1.x model

The 1.x model (vendored unchanged; its statute sources and grades are in its own `results/summary.json`) taxes the
household's `interest`, `dividends`, `rentalIncome` and `capitalGains` (the contract: gains on long-held listed
shares). A global line's **additional** items of exactly those kinds (income items `interest`, `dividend`, `rent`;
disposals of listed shares held over 12 months) are routed into those fields and charged as the 1.x income tax with
them less the 1.x income tax without them (kernel `stackedTax`, DESIGN §6). Gains on real estate, unlisted shares and
short holdings, and other income kinds, need the country's own gains rules: listed as unsupported (not computed).

## Pass 11 (2026-11-21): capital gains of individuals

Ley 7092, SINALEVI version 83 (`world/B01-oecd5/cr/src/sinalevi/ley7092_v83.txt`): **art. 31 ter** 15 % (2,25 % of the price
for assets acquired before the chapter, an option), **art. 30-30 bis** gain = transmission value less acquisition value
updated by the CPI (`indexBp`), **art. 28 bis** num. 7 vivienda habitual and num. 8 occasional movables exempt.
-/

namespace CrGlobal.Capital
open TaxKernel TaxKernel.Global AmerCommon CrGlobal

def capF : Family := stackFamily pitOf "1.x model income tax on household interest, dividends, rentalIncome, capitalGains (stackedTax)"

/-- One charge per taxable disposal: base = the price, relieved = the taxable gain, due = `tax d`. -/
def cgtCharges (name statute : String) (taxable : Disposal → Bool) (gain tax : Disposal → Int) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.disposals.zipIdx.filter fun (d, _) => taxable d).map fun (d, i) =>
    charge .pit name d.proceeds (fun _ => gain d) (fun _ => tax d) (event := s!"disposal {i + 1}") (disposal := some i) (statute := statute)

def other3 (d : Disposal) : Bool := d.kind == .deposits || d.kind == .pensionFund

/-- Long-held listed shares stay in the 1.x model (15 %); art. 28 bis num. 7 (vivienda habitual) and num. 8 (occasional
unregistered movables: `other`) exempt; business assets go to the profits tax. -/
def taxable (_g : CanonGlobal) (d : Disposal) : Bool :=
  !isLongListed d && !(d.kind == .home && d.mainHome) && d.kind != .other && d.kind != .business && !other3 d
/-- Art. 30 bis: signed capital gain or loss (acquisition value updated by INEC CPI `indexBp`). -/
def signedGainOf (d : Disposal) : Int := d.proceeds - divR .down (d.cost * d.indexBp) BP - d.costs
/-- Art. 30 bis: positive capital gain. -/
def gainOf (d : Disposal) : Int := pos (signedGainOf d)
/-- Acquired before the chapter (taken as a year before 2019): the taxpayer may pay 2.25 % of the price instead. -/
def preChapter (d : Disposal) : Bool := d.acquiredYear != 0 && decide (d.acquiredYear < 2019)
def taxOf (d : Disposal) : Int :=
  let t := divR .down (1500 * gainOf d) BP
  if preChapter d then min t (divR .down (225 * d.proceeds) BP) else t
/-- DE 43198-H art. 54 (2)(a): effective taxable base for loss compensation (for a pre-2019 disposal electing
the 2.25 % option, the statutory base is 15 % of proceeds so that 15 % x base = 2.25 % x proceeds). -/
def effBaseOf (d : Disposal) : Int :=
  let g := gainOf d
  if preChapter d && decide (divR .down (225 * d.proceeds) BP < divR .down (1500 * g) BP) then
    divR .down (1500 * d.proceeds) BP
  else g
/-- Ley 7092 art. 31 bis (4) & DE 43198-H art. 54: when any taxable Chapter XI disposal realizes a capital loss in
the year, total losses offset total effective gain bases across the year's disposals at 15 %; with no losses,
each disposal keeps its own charge unchanged. -/
def cgtChargesNet (name statute : String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let ds := g.disposals.filter (taxable g)
  let totalLoss := isum (ds.map fun d => pos (0 - signedGainOf d))
  if totalLoss ≤ 0 then
    cgtCharges name statute (taxable g) gainOf taxOf g
  else
    let totalGainBase := isum (ds.map effBaseOf)
    let netBase := pos (totalGainBase - totalLoss)
    let netTax := divR .down (1500 * netBase) BP
    let totalProceeds := isum (ds.map (·.proceeds))
    [charge .pit (name ++ " (neto de pérdidas art. 31 bis)") totalProceeds (fun _ => netBase) (fun _ => netTax)
      (event := "disposals (net)") (onDisposal := true) (statute := statute ++ "; Ley 7092 art. 31 bis (4) y DE 43198-H art. 54 (compensación de ganancias y pérdidas de capital del período)")]

/-- Ley 7092 art. 1 (territorial), art. 27 ter (2)(a)(ii), art. 29 bis, art. 31 ter: domestic household royalty / IP income is movable capital income taxed at 15 % gross. -/
def royaltyCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  (g.incomes.zipIdx.filter fun (inc, _) => inc.kind == .royalty && inc.amount > 0 && !inc.foreign).map fun (inc, i) =>
    charge .pit "Impuesto sobre rentas de capital mobiliario (regalías, 15 %)" inc.amount id
      (fun b => divR .down (1500 * pos b) BP) (event := s!"royalty {i + 1}")
      (statute := "Ley 7092 (SINALEVI v83/148972) art. 1 (fuente costarricense), art. 27 ter (2)(a)(ii) (\"las regalías y otros derechos de propiedad intelectual e intangibles\"), art. 29 bis (renta bruta sin deducción), art. 31 ter (15 %)")

/-- Ley 7092 arts. 1, 2, 15 c): domestic independent personal services (`incomes[]` kind `.services`, not foreign)
are taxed as Title I lucrative activity (personas físicas con actividad lucrativa) stacked onto `adults[person].selfEmployment`. -/
def servicesCharges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let svcs := g.incomes.filter fun inc => inc.kind == .services && inc.amount > 0 && !inc.foreign
  let tot := isum (svcs.map (·.amount))
  if tot ≤ 0 then [] else
  let c0 := { g.household with year := g.year }
  let addFor (k : Nat) : Int := isum ((svcs.filter fun inc => inc.person == k || (k == 0 && inc.person ≥ c0.adults.length)).map (·.amount))
  let c1 := { c0 with adults := c0.adults.zipIdx.map fun (a, k) => { a with selfEmployment := a.selfEmployment + addFor k } }
  let t0 := (CrTax.out args c0).incomeTax
  let t1 := (CrTax.out args c1).incomeTax
  let due := pos (t1 - t0)
  [charge .pit "Impuesto a las utilidades sobre servicios personales independientes (art. 15 c)" tot id
    (fun _ => due) (event := "services income")
    (statute := "Ley 7092 (SINALEVI v83/148972) art. 1 (servicios prestados en el territorio nacional), art. 15 c) (escala progresiva personas físicas con actividad lucrativa: DE 44772-H 2025 / Ley 10667 2026)")]

/-- Ley 7092 art. 6 d) & art. 15 c): gains on disposal of business assets of an individual (`d.kind == .business`)
are taxed under Title I (Impuesto a las utilidades, progressive self-employment scale) rather than Chapter XI.
Computes the incremental Title I tax for `g.year` (2025 DE 44772-H / 2026 Ley 10667) stacked onto existing income. -/
def businessGainCharges (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else
  let bg := isum ((g.disposals.filter (·.kind == .business)).map fun d => pos (d.proceeds - d.cost - d.costs))
  if bg ≤ 0 then [] else
  let c0 := { g.household with year := g.year }
  let c1 := match c0.adults with
    | a :: rest => { c0 with adults := { a with selfEmployment := a.selfEmployment + bg } :: rest }
    | [] => c0
  let t0 := (CrTax.out args c0).incomeTax
  let t1 := (CrTax.out args c1).incomeTax
  let due := pos (t1 - t0)
  [charge .pit "Impuesto a las utilidades sobre enajenación de bienes afectos (art. 6 d, 15 c)" bg id
    (fun _ => due) (event := "business disposal")
    (statute := "Ley 7092 (SINALEVI v83/148972) art. 6 d) (\"salvo las derivadas de bienes o derechos afectos a la actividad del contribuyente ... deberán tributar de acuerdo con las disposiciones de este título I, Impuesto a las utilidades\"), art. 15 c) (escala progresiva personas físicas: DE 44772-H 2025 / Ley 10667 2026)")]

def cgF : Family :=
  { name := "1100 ganancias de capital (Ley 7092 arts. 28 bis, 30, 31 ter)", covers := [.pit],
    run := fun args g _ =>
      cgtChargesNet "Impuesto sobre ganancias de capital (15 %)" "Ley 7092 (SINALEVI v. 83, Ley 9635 chapter) art. 31 ter: \"La tarifa aplicable ... a la de las ganancias de capital será del quince por ciento (15%)\"; transitional option \"aplicando al precio de enajenación una tarifa del impuesto del dos coma veinticinco por ciento (2,25%)\"; art. 30-30 bis (transmission value less acquisition value updated by the INEC CPI); art. 28 bis num. 7 (\"la transmisión de la vivienda habitual\"), num. 8 (occasional unregistered movables)" g
      ++ royaltyCharges g
      ++ servicesCharges args g
      ++ businessGainCharges args g }

def families : List Family := [capF, cgF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String := (if g.entity == .company then [] else
  when (g.disposals.any fun d => taxable g d) "ganancias de capital: same-year losses offset against gains (Ley 7092 art. 31 bis (4), DE 43198-H art. 54); 3-year carry-forward of excess losses (art. 31 bis (5)) not modelled; acquisition year 2019 (chapter in force mid-2019) read as after the chapter; the 2.25 % option taken when lower"
  ++ when (g.disposals.any fun d => d.kind == .business) "business assets: taxed under Title I (Ley 7092 art. 6 d, art. 15 c) on historical cost; accumulated depreciation adjustments not modelled")
  ++ when (g.entity != .company && g.incomes.any fun i => i.kind != .interest && i.kind != .dividend && i.kind != .rent && i.kind != .royalty && i.kind != .services) "additional income items other than interest, dividends, rent, royalties and services: not taxed by this family"
  ++ when (g.entity != .company && (g.disposals.any isLongListed || g.incomes.any fun i => i.kind == .interest || i.kind == .dividend || i.kind == .rent)) "additional capital income is routed into the 1.x household totals and taxed as the 1.x model taxes them (its conventions: split between adults, long-held listed shares)"
-- provenance: property (a property of the model for all inputs; not a check of the law's figures)

example (args : List String) (c : HouseholdLine) : capF.run args (CanonGlobal.ofCanon c) [] = [] := stackFamily_legacy _ _ args c []
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (capF.run [] { id := "g", household := { id := "g" } } []).length == 0
-- 100,000,000 - 60,000,000 = 40,000,000; 15 % = 6,000,000; bought 2010: min(6,000,000, 2.25 % x 100,000,000)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard taxOf { kind := .realEstate, proceeds := 100000000, cost := 60000000, acquiredYear := 2021 } == 6000000
#guard taxOf { kind := .realEstate, proceeds := 100000000, cost := 60000000, acquiredYear := 2010 } == 2250000
#guard taxable { id := "g", household := { id := "g" } } { kind := .home, proceeds := 1, cost := 0, mainHome := true } == false

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (royaltyCharges { id := "g", household := { id := "g" }, incomes := [{ kind := .royalty, amount := 10000000 }] }).map (·.due) == [1500000]
#guard (royaltyCharges { id := "g", entity := .company, household := { id := "g" }, incomes := [{ kind := .royalty, amount := 10000000 }] }).isEmpty

-- Ley 7092 art. 6 d) & art. 15 c): 10M business-asset gain (2025: 784.850; 2026 Ley 10667: 459.150)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (businessGainCharges [] { id := "g", year := 2025, household := { id := "g", year := 2025, adults := [{ age := 40 }] }, disposals := [{ kind := .business, proceeds := 20000000, cost := 10000000 }] }).map (·.due) == [784850]
#guard (businessGainCharges [] { id := "g", year := 2026, household := { id := "g", year := 2026, adults := [{ age := 40 }] }, disposals := [{ kind := .business, proceeds := 20000000, cost := 10000000 }] }).map (·.due) == [459150]

-- Ley 7092 arts. 1, 15 c): domestic services income (10M -> 2025: 784.850; 2026 Ley 10667: 459.150); foreign services/royalties exempt (territorial)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (servicesCharges [] { id := "g", year := 2025, household := { id := "g", year := 2025, adults := [{ age := 40 }] }, incomes := [{ kind := .services, amount := 10000000 }] }).map (·.due) == [784850]
#guard (servicesCharges [] { id := "g", year := 2026, household := { id := "g", year := 2026, adults := [{ age := 40 }] }, incomes := [{ kind := .services, amount := 10000000 }] }).map (·.due) == [459150]
#guard (servicesCharges [] { id := "g", year := 2025, household := { id := "g", year := 2025, adults := [{ age := 40 }] }, incomes := [{ kind := .services, amount := 10000000, foreign := true }] }).isEmpty
#guard (royaltyCharges { id := "g", year := 2025, household := { id := "g" }, incomes := [{ kind := .royalty, amount := 10000000, foreign := true }] }).isEmpty

-- Ley 7092 art. 31 bis (4) & DE 43198-H art. 54 guards:
-- 40M gain + 15M loss -> net 25M x 15 % = 3.75M
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cgtChargesNet "cgt" "st" { id := "g", household := { id := "g" }, disposals := [{ kind := .realEstate, proceeds := 100000000, cost := 60000000, acquiredYear := 2021 }, { kind := .unlistedShares, proceeds := 10000000, cost := 25000000, acquiredYear := 2022 }] }).map (·.due) == [3750000]
-- Pre-2019 100M proceeds (cost 60M, 2.25 % option -> DE 43198-H art. 54(2)(a) effBase 15M) + 10M loss -> net 5M x 15 % = 750.000
#guard (cgtChargesNet "cgt" "st" { id := "g", household := { id := "g" }, disposals := [{ kind := .realEstate, proceeds := 100000000, cost := 60000000, acquiredYear := 2010 }, { kind := .unlistedShares, proceeds := 10000000, cost := 20000000, acquiredYear := 2022 }] }).map (·.due) == [750000]
-- Excess loss (10M gain + 20M loss) -> 0 tax
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cgtChargesNet "cgt" "st" { id := "g", household := { id := "g" }, disposals := [{ kind := .realEstate, proceeds := 50000000, cost := 40000000, acquiredYear := 2021 }, { kind := .unlistedShares, proceeds := 10000000, cost := 30000000, acquiredYear := 2022 }] }).map (·.due) == [0]

end CrGlobal.Capital
