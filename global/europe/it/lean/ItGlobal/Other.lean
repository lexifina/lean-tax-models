import ItGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# IT 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes recorded by the registry (IRAP (D.Lgs. 446/1997) recorded under CIT; imposta di bollo on financial statements (DPR 642/1972)): tried the registry's row (background, not a read text); not modelled; would unlock: the statutes named in the registry row

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor here: IRAP recorded under CIT (P2); imposta di bollo on documents small


## 5200 Tassa automobilistica regionale (bollo) (pass 11, kernel 2.4.0, grade B)
Source: Regione Lazio, Determinazione n. G16786 dell'11/12/2024 "Tariffario Anno 2025 delle Tasse Automobilistiche della Regione Lazio" and its allegato, regione.lazio.it (`it/law/lazio_dd_g16786.txt`, `it/law/lazio_tariffario2025_g16786.pdf`).
* the tax is based on the engine's maximum power in kW from the registration certificate and on its Euro class: Euro 0 3,30 / 4,95; Euro 1 3,19 / 4,79; Euro 2 3,08 / 4,62; Euro 3 2,97 / 4,46; Euro 4, 5, 6 2,84 / 4,26 EUR per kW up to 100 kW / per kW above (the national L. 296/2006 tariff raised by 10 % under D.Lgs. 504/1992 art. 24)
* minimum 21,02 EUR; amounts are rounded to the cent (the model books whole euros, rounded down, and a 21 EUR minimum)
* exempt: electric cars for five years from first registration, cars from the 30th year after construction; the special-fuel annual base is 2,84 EUR per kW; pure-electric cars in complete years after the five-year period receive the quarter reduction below
* grade B: the region's official tariff table, read by OCR from the published PDF; the regional law text is not on disk
-/

namespace ItGlobal.Other
open TaxKernel TaxKernel.Global

/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in 2025 (-1: none computes it) -/
def p11amt (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2025 v) with
  | some t => t.amount 2025 v
  | none => -1

/-- euro cents per kW up to 100 kW, and per kW above 100 kW (den 100: whole euros, rounded down) -/
def p11itKw (a b : Int) : QtyTable := { steps := [(0, a), (100, b)], den := 100 }
def p11itBollo : String := "Tassa automobilistica regionale (bollo)"
def p11itRow (lo hi a b : Int) (st : String) : VehicleTax :=
  { name := p11itBollo, kinds := [.car], fuels := [.petrol, .diesel, .hybrid, .pluginHybrid], «when» := [(.euroClass, lo, hi)],   parts := [(.engineKw, p11itKw a b)], minAmount := 21, level := .local, statute := st }
/-- L.449/1997 art.17(5)(b), read for 2025 and 2026: "ridotto ad un quarto"
for electric cars after the DPR39/1953 art.20 exemption. Lazio G16786/2025
and G17596/2026: "per il valore annuo pari ad € 2,84"; "non può essere
inferiore a € 21,02". 284 cents / 4 = 71 cents per kW. The existing whole-EUR
reporting convention is preserved. Calendar age >=6 is wholly beyond the
five-year period; its expiry year is handled as incomplete below.
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:legge:1997-12-27;449~art17!vig=2026-11-26 -/
def electricQuarter : VehicleTax :=
  { name := p11itBollo, kinds := [.car], fuels := [.electric],
    «when» := [(.age, 5, VehicleTax.noBound)],
    parts := [(.engineKw, QtyTable.perUnit 71 100)], minAmount := 21, level := .local,
    statute := "L.449/1997 art.17(5)(b), DPR39/1953 art.20; Regione Lazio G16786 tariff2025 / G17596 tariff2026: electric car after five-year exemption, one quarter of 2.84 EUR/kW; final minimum21.02 EUR, reported in whole EUR" }

def p11itVeh : List VehicleTax :=
  [{ name := p11itBollo, kinds := [.car], «when» := [(.age, 29, VehicleTax.noBound)], level := .local,    statute := "Regione Lazio, tariffario 2025, esenzioni 2): cars from the 30th year after construction are exempt" },  { name := p11itBollo, kinds := [.car], fuels := [.electric], «when» := [(.age, -1, 4)], level := .local,    statute := "Regione Lazio, tariffario 2025, esenzioni 4) (D.P.R. 39/1953): electric cars, five years from first registration" },  electricQuarter,  { name := p11itBollo, kinds := [.car], fuels := [.electric, .lpg, .cng, .hydrogen], parts := [(.engineKw, QtyTable.perUnit 284 100)],    minAmount := 21, level := .local,    statute := "Regione Lazio, tariffario 2025, esenzioni 5): cars running only or also on electricity, methane, LPG or hydrogen, 2,84 EUR per kW whatever the Euro class" },  p11itRow (-1) 0 330 495 "Regione Lazio, tariffario 2025: Euro 0, 3,30 EUR per kW up to 100 kW, 4,95 EUR per kW above",  p11itRow 0 1 319 479 "Regione Lazio, tariffario 2025: Euro 1, 3,19 EUR per kW up to 100 kW, 4,79 EUR per kW above",  p11itRow 1 2 308 462 "Regione Lazio, tariffario 2025: Euro 2, 3,08 EUR per kW up to 100 kW, 4,62 EUR per kW above",  p11itRow 2 3 297 446 "Regione Lazio, tariffario 2025: Euro 3, 2,97 EUR per kW up to 100 kW, 4,46 EUR per kW above",  p11itRow 3 VehicleTax.noBound 284 426 "Regione Lazio, tariffario 2025: Euro 4, 5, 6, 2,84 EUR per kW up to 100 kW, 4,26 EUR per kW above"]

/-- 2025 fix (builder 5, research reviewer I c2025/it.json entry 11, superbollo part): addizionale erariale della tassa
automobilistica. D.L. 98/2011 art. 23 c. 21 (as amended by D.L. 201/2011 art. 16 c. 1): 20 euro per kW above 185 kW
on autovetture and autoveicoli per il trasporto promiscuo; D.L. 201/2011 art. 16 c. 15-ter: after 5, 10 and 15 years
from construction 60, 30 and 15 per cent, nothing after 20 years, the years running from 1 January of the year after
construction (so from age year - construction year 6, 11, 16, 21). italy-law testo vigente (no amendment since 2011).
The year of first registration stands for the year of construction.
DM7October2011 art.1(4): "dovuta in misura integrale" on first registration;
ACI official guide: "Il superbollo è dovuto per anni solari e non è frazionabile".
No monthly proration applies in either 2025 or 2026. -/
def sbTax : VehicleTax :=
  { name := "Addizionale erariale della tassa automobilistica (superbollo)", kinds := [.car],
    «when» := [(.engineKw, 185, VehicleTax.noBound)],
    parts := [(.engineKw, { steps := [(0, 0), (185, 2000)], den := 100 })],
    ageFactors := [(6, 6000), (11, 3000), (16, 1500), (21, 0)], level := .central, proRata := false,
    statute := "D.L. 98/2011 art. 23 c. 21 (D.L. 201/2011 art. 16 c. 1): 20 EUR per kW above 185 kW; D.L. 201/2011 art. 16 c. 15-ter: 60 / 30 / 15 % after 5 / 10 / 15 years, none after 20 (italy-law)" }

/-- DPR39/1953, appended TU art.20, both 2025/2026: "per il periodo di
cinque anni a decorrere dalla data del collaudo". ACI's official guide
(updated 10 October 2025), applying DL98/2011 art.23(21) and DM7October2011
arts.1/3: "il superbollo non risulta dovuto ... regime di esenzione";
"Non trovano ... applicazione ... le riduzioni". The existing first-registration
year represents the documented exemption start. Only complete years within
that five-year period are resolved here; its expiry year is not reclassified.
https://aci.gov.it/approfondimento/guida-al-bollo-auto/informazioni-utili-per-tutti-gli-automobilisti/bollo-auto-addizionale-erariale-dal-2012-veicoli-oltre-185-kw-superbollo/
Source versions, original words and hashes: owners/IT/SUPERBOLLO_SCOPE_EVIDENCE.md. -/
def sbElectricExempt (year : Nat) (v : Vehicle) : Bool :=
  v.kind == .car && v.fuel == .electric && v.firstRegYear != 0 &&
    v.firstRegYear <= year && year < v.firstRegYear + 5

def sbF : Family :=
  { name := "5200 Addizionale erariale (superbollo)", covers := [.useOfGoods],
    run := fun _ g _ => g.vehicles.zipIdx.flatMap fun (v, k) =>
      let t := if sbElectricExempt g.year v then
          { sbTax with
            multiplierBp := 0
            statute := "DPR39/1953 TU art.20; DL98/2011 art.23(21), DM7October2011 arts.1/3; ACI official guide updated10October2025: national additional vehicle tax follows the five-year pure-electric vehicle exemption; first-registration year represents its documented start" }
        else sbTax
      if t.computesIn g v then [t.toChargeIn g v k] else [] }

def sbUnsupported (g : CanonGlobal) : List String :=
  if g.vehicles.any (fun v => 185 < v.engineKw) then ["5200 superbollo: the year of first registration stands for the year of construction (D.L. 201/2011 art. 16 c. 15-ter)"] else []

/-- L.281/1970 art.4(1), both2025/2026 official versions; Lazio G16786
(2025) and G17596 (2026) tariffs. Vehicle.region states the final applicable
tax region. An unstated region retains Lazio; another stated region receives
no substituted Lazio tariff. Regional attribution for leases/moves must be
supplied by the input; residence is not inferred from the global household.
https://www.normattiva.it/uri-res/N2Ls?urn:nir:stato:legge:1970-05-16;281~art4!vig=2026-11-26
"immatricolati nelle province delle regioni a statuto ordinario". -/
def representedBolloRegion (r : String) : Bool :=
  ["", "lazio", "roma", "rome", "roma capitale", "lazio / roma capitale"].contains
    r.trimAscii.toString.toLower

def bolloScopeNotes (g : CanonGlobal) : List String :=
  if g.vehicles.any (fun v => !representedBolloRegion v.region) then
    ["5200 bollo calculation is incomplete: only Lazio's regional schedule is represented. A vehicle with another stated region receives no substituted Lazio tariff. Its correct regional amount is not computed, not a statutory exemption. Vehicle.region must state the final applicable tax region; registration, residence, lease and transfer attribution are not inferred. The national superbollo retains its separate scope."]
  else []

/-- The annual year-only representation cannot establish the first taxable
period in the exemption's expiry year. No full annual amount is substituted. -/
def electricExpiryYear (g : CanonGlobal) (v : Vehicle) : Bool :=
  v.kind == .car && v.fuel == .electric && v.firstRegYear != 0 &&
    g.year == v.firstRegYear + 5

def electricPeriodNotes (g : CanonGlobal) : List String :=
  if g.vehicles.any (fun v => representedBolloRegion v.region && electricExpiryYear g v) then
    ["5200 Lazio electric bollo calculation is incomplete (grade C): the five-year exemption expires in this input year. DPR39/1953 art.20 and L449/1997 art.17(5)(b) require the actual exemption and subsequent tax period. A registration year alone does not establish that period. No regional amount is computed for this line, not a full-year statutory exemption. Later complete years retain the quarter-rate annual charge; national superbollo remains separate."]
  else []

/-- L449/1997 art.17(5)(a), both2025/2026: "ridotto ad un quarto";
"omologati ... esclusivamente" for LPG/methane, with equipment conforming
to91/441/CEE or91/542/CEE and subsequent amendments. These two per-vehicle
facts describe that statutory relief; the fuel enum alone is insufficient.
Lazio G16786/2025 and G17596/2026: annual "€2,84", final minimum "€21,02".
Sources, quoted originals and conditions: owners/IT/GAS_QUARTER_EVIDENCE_C13.md. -/
def exclusiveGasEligible (v : Vehicle) (j : Lean.Json) : Bool :=
  v.kind == .car && (v.fuel == .lpg || v.fuel == .cng) &&
    TaxKernel.K.«itExclusiveGasHomologation».bool j && TaxKernel.K.«itGasDirectiveCompliant».bool j

def gasPeriodIncomplete (g : CanonGlobal) (v : Vehicle) (j : Lean.Json) : Bool :=
  representedBolloRegion v.region && exclusiveGasEligible v j &&
    0 < v.months && v.months < 12 &&
    ((p11itVeh.filter (·.computesIn g v)).take 1).any (fun t => !t.parts.isEmpty)

def gasPeriodNotes (g : CanonGlobal) : List String :=
  if (vehicleRecords g).any (fun (v, j, _) => gasPeriodIncomplete g v j) then
    ["5200 Lazio exclusive-gas bollo calculation is incomplete (grade C): a qualifying vehicle has a fractional annual period. The annual quarter-rate does not establish the applicable fractionated tariff or payment period. No regional amount is computed for this line, not a statutory exemption. National superbollo remains separate."] else []

def scopedBolloCharges (g : CanonGlobal) : List Charge :=
  (vehicleRecords g).zipIdx.flatMap fun ((v, j, _), k) =>
    if !representedBolloRegion v.region || electricExpiryYear g v || gasPeriodIncomplete g v j then [] else
      ((p11itVeh.filter (·.computesIn g v)).take 1).map fun t =>
        let t := if exclusiveGasEligible v j && v.months == 12 && !t.parts.isEmpty then
            { t with parts := [(.engineKw, QtyTable.perUnit 71 100)],
                      statute := "L449/1997 art.17(5)(a); Regione Lazio G16786 tariff2025 / G17596 tariff2026: exclusive LPG or methane homologation with specified EU technical compliance; one quarter of 2.84 EUR/kW, final minimum21.02 EUR, reported in whole EUR" }
          else t
        t.toChargeIn g v k

/-- The generated2026 plan has its own default-Lazio note. Refine its reach
without rewriting that generated plan or changing any represented amount. -/
def bolloNotes26 (g : CanonGlobal) (ns : List String) : List String :=
  (if g.vehicles.any (fun v => representedBolloRegion v.region) then ns else
    ns.filter (fun s => !s.startsWith "5200 bollo 2026: the region of Roma")) ++
  bolloScopeNotes g ++ electricPeriodNotes g ++ gasPeriodNotes g

/-- D.Lgs. 174/2024, Allegato, art. 74 c. 1: «applicando l'aliquota del 3 per cento all'ammontare dei ricavi tassabili»
(in force from 29.11.2024; 2026 text unchanged in the italy-law mirror); basis points. -/
def dstRateBp : Int := 300
/-- D.Lgs. 174/2024, Allegato, art. 64 c. 1: «ricavi ovunque realizzati non inferiore a 750 milioni di euro» in the
preceding calendar year; whole euros. -/
def dstWorldThreshold : Int := 750000000

/-- 2 Dec 2026. Imposta sui servizi digitali: D.Lgs. 5 novembre 2024, n. 174, Allegato (testo unico dei tributi erariali
minori; Normattiva, read 2 Dec 2026), artt. 62-74, which took over L. 145/2018 art. 1 commi 35-50. Art. 64 (text in force
from 1.1.2025): taxable persons are businesses with digital-service revenue in Italy that «singolarmente o a livello di
gruppo, nell'anno solare precedente ... realizzano un ammontare complessivo di ricavi ovunque realizzati non inferiore a
750 milioni di euro». Art. 74: «aliquota del 3 per cento all'ammontare dei ricavi tassabili». Inputs:
`company.digitalServicesRevenueItaly` (the taxable revenue of artt. 65, 71-73, gross of costs, net of VAT: art. 68) and
`company.worldwideRevenuePreviousYear` (group revenue; without it the company's own `turnover` stands for it). -/
def dstF : Family :=
  { name := "5120 Imposta sui servizi digitali", covers := [.goodsOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      let co := g.raw.getObjValD TaxKernel.K.«company».name
      let it := TaxKernel.K.«digitalServicesRevenueItaly».int co
      let world : Int := match co.getObjValAs? Int "worldwideRevenuePreviousYear" with
        | .ok x => x
        | .error _ => g.company.turnover
      if it ≤ 0 || world < dstWorldThreshold then [] else
        [flatCharge .goodsOther "Imposta sui servizi digitali (3 %)" (divR .halfUp (dstRateBp * it) BP) (base := it)
          (statute := "D.Lgs. 174/2024, Allegato, artt. 64 (ricavi ovunque realizzati non inferiori a 750 milioni di euro nell'anno precedente), 74 (3 per cento dei ricavi tassabili)")] }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Tassa automobilistica regionale (bollo) (pass 11)", covers := [.useOfGoods],
     run := fun args g prev =>
       scopedBolloCharges g },
   sbF, dstF]

def absent : List Absent :=
  []

def notes : List String := ["IT 5200 Tassa automobilistica regionale (bollo) pass 11: tariffario 2025, valid from 1 January 2025 (`it/law/lazio_dd_g16786.txt`, `it/law/lazio_tariffario2025_g16786.pdf`; the table is an image, read by OCR: `lazio_tariffario2025_g16786_ocr.txt`) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  bolloScopeNotes g ++ electricPeriodNotes g ++ gasPeriodNotes g ++
  (if true then ["6000 Other taxes recorded by the registry: not modelled (grade C: the registry's row (background, not a read text); not modelled)"] else [])
  ++ (if !(vehicleTaxUnknown "Tassa automobilistica regionale (bollo)" p11itVeh g).isEmpty then ["5200 Tassa automobilistica regionale (bollo): a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Tassa automobilistica regionale (bollo)" p11itVeh g).isEmpty then ["5200 Tassa automobilistica regionale (bollo): a vehicle no rule reaches: motorcycles, mopeds, lorries, buses and other classes (other rows of the tariffario) (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => representedBolloRegion v.region) then ["5200 bollo: the region of Roma (Lazio) is taken; the year of first registration stands for the year of construction (30-year exemption); amounts in whole euros (rounded down)"] else [])
  ++ (if g.vehicles.any (fun v => (v.fuel == .hybrid || v.fuel == .pluginHybrid) && v.firstRegYear == 2022) then ["5200 bollo: a hybrid first registered in 2022 may still be in Lazio's three-year exemption (tariffario, esenzioni 5)): taxed at the Euro-class tariff"] else [])
  ++ sbUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt p11itVeh { kind := "car", fuel := .petrol, engineKw := 110, euroClass := 6, firstRegYear := 2019 } == 326
#guard p11amt p11itVeh { kind := "car", fuel := .diesel, engineKw := 90, euroClass := 3, firstRegYear := 2004 } == 267
#guard p11amt p11itVeh { kind := "car", fuel := .petrol, engineKw := 120, euroClass := 0, firstRegYear := 1998 } == 429
#guard p11amt p11itVeh { kind := "car", fuel := .petrol, engineKw := 100, euroClass := 1, firstRegYear := 1996 } == 319
#guard p11amt p11itVeh { kind := "car", fuel := .petrol, engineKw := 101, euroClass := 2, firstRegYear := 2000 } == 312
#guard p11amt p11itVeh { kind := "car", fuel := .petrol, engineKw := 5, euroClass := 6, firstRegYear := 2020 } == 21
#guard p11amt p11itVeh { kind := "car", fuel := .lpg, engineKw := 110, euroClass := 6, firstRegYear := 2020 } == 312
#guard p11amt p11itVeh { kind := "car", fuel := .electric, engineKw := 150, euroClass := 6, firstRegYear := 2023 } == 0
#guard p11amt p11itVeh { kind := "car", fuel := .electric, engineKw := 150, euroClass := 6, firstRegYear := 2018 } == 106 -- L449/1997 art17(5)(b): 150 * 2.84 / 4 = 106.50 EUR, whole-EUR report
#guard p11amt p11itVeh { kind := "car", fuel := .petrol, engineKw := 150, euroClass := 0, firstRegYear := 1990 } == 0
#guard p11amt p11itVeh { kind := "car", fuel := .petrol, engineKw := 110, firstRegYear := 2019 } == -1

-- 2025 fix guards (builder 5): 250 kW = 65 kW above 185: 1 300 EUR new, 780 at age 6, 390 at 11, 195 at 16, 0 at 21
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sbTax.amount 2025 { kind := "car", fuel := .petrol, engineKw := 250, firstRegYear := 2024 } == 1300
#guard sbTax.amount 2025 { kind := "car", fuel := .petrol, engineKw := 250, firstRegYear := 2020 } == 1300
#guard sbTax.amount 2025 { kind := "car", fuel := .petrol, engineKw := 250, firstRegYear := 2019 } == 780
#guard sbTax.amount 2025 { kind := "car", fuel := .petrol, engineKw := 250, firstRegYear := 2014 } == 390
#guard sbTax.amount 2025 { kind := "car", fuel := .petrol, engineKw := 250, firstRegYear := 2009 } == 195
#guard sbTax.amount 2025 { kind := "car", fuel := .petrol, engineKw := 250, firstRegYear := 2004 } == 0
#guard sbTax.amount 2025 { kind := "car", fuel := .petrol, engineKw := 185, firstRegYear := 2024 } == 0
#guard sbTax.amount 2026 { kind := "car", fuel := .petrol, engineKw := 250, firstRegYear := 2020 } == 780

end ItGlobal.Other
