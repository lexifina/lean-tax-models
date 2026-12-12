import RoGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# RO 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes (none recorded by the registry): tried registry row: no other notable tax; no provision read; would unlock: a statement in the statute or the tax authority's list of taxes for 2025

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: minor: no other national tax recorded by the registry; to confirm against the country's list of taxes


## 5200 Impozitul pe mijloacele de transport (pass 11, kernel 2.4.0, grade A)
Source: Codul fiscal, Legea nr. 227/2015, forma consolidată, legislatie.just.ro DetaliiDocument/171282 via the Internet Archive 2025-05-02 (`ro/law/cf_wb20250502.txt`).
* art. 470 (2): for motorcycles, cars, buses and other motor vehicles up to 12 t the tax is each group of 200 cmc or fraction of it times the row's amount: cars up to 1.600 cmc 8 lei, 1.601-2.000 cmc 18, 2.001-2.600 cmc 72, 2.601-3.000 cmc 144, above 3.000 cmc 290; motorcycles up to 1.600 cmc 8, above 9
* art. 470 (3): hybrids require the local council decision, with at least 50 % reduction in 2025. The 2025 route is unpriced without that decision; historical table declarations are retained for earlier keys.
* art. 469 (1) n): electrically driven motor vehicles are not taxed (hydrogen fuel alone does not establish electric propulsion; that classification is unpriced)
* art. 491 (1): every amount in lei is indexed yearly by the local council for the previous year's inflation; art. 489: the council may add quotas: neither is applied (the statute's amounts are booked)

* **6000 not levied (cited, gap pass, grade B)**: European Commission TEDB, RO: list of the taxes in force on 1.7.2025 (types other direct and other indirect; taxIds 497, 801, 806, 884, 3301, 494, 1301) read against the OECD Revenue Statistics Interpretative Guide (Revenue Statistics 2021 edition, Internet Archive 2022-12-15, `tools/in_gap/oecd_interpretative_guide_wb20221215.pdf`) § 85 (6000: taxes on bases other than those of headings 1000-5000): none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: taxes on buildings and land 4100; tax on means of transport 5200; non-residents' income tax 1100 / 1200; environmental stamp 5200 (§ 83); judicial stamp fee: a court fee, non-tax (§ 14); tax on domestic crude oil and gas production 5128 (TEDB searches for the situation on 1.7.2025 (held as `tools/in_gap/tedb/search_*`))
-/

namespace RoGlobal.Other
open TaxKernel TaxKernel.Global

/-- guards: the amount of the first tax of `ts` that computes vehicle `v` in 2025 (-1: none computes it) -/
def p11amt (ts : List VehicleTax) (v : Vehicle) : Int :=
  match ts.find? (·.computes 2025 v) with
  | some t => t.amount 2025 v
  | none => -1

/- Art.471(1), both year versions: "datorat pentru întregul an fiscal" for the owner at the previous31December. No months-held proration on the ordinary annual route. Source URLs, hashes and conditions: global/owners/RO/VEHICLE_ANNUAL_REVIEW.md. -/
/-- Codul fiscal art. 470 alin. (2): lei for each group of 200 cmc or fraction of it, at the rate of the vehicle's row -/
def p11roCcm (r : Int) : QtyTable := QtyTable.perUnit r 200 (step := 200)
def p11roRow (k : String) (fs : List VehicleFuel) (lo hi r bp : Int) (st : String) : VehicleTax :=
  { name := "Impozitul pe mijloacele de transport", kinds := [k], fuels := fs, «when» := [(.engineCcm, lo, hi)],   parts := [(.engineCcm, p11roCcm r)], multiplierBp := bp, proRata := false, level := .local, statute := st }
def p11roIce : List VehicleFuel := [.petrol, .diesel, .lpg, .cng, .other]
def p11roHyb : List VehicleFuel := [.hybrid, .pluginHybrid]
def p11roCars (fs : List VehicleFuel) (bp : Int) (sfx : String) : List VehicleTax :=
  [p11roRow "car" fs (-1) 1600 8 bp s!"Codul fiscal art. 470 alin. (2) pct. I.1: autoturisme până la 1.600 cmc, 8 lei/200 cmc{sfx}",  p11roRow "car" fs 1600 2000 18 bp s!"Codul fiscal art. 470 alin. (2) pct. I.3: autoturisme 1.601-2.000 cmc, 18 lei/200 cmc{sfx}",  p11roRow "car" fs 2000 2600 72 bp s!"Codul fiscal art. 470 alin. (2) pct. I.4: autoturisme 2.001-2.600 cmc, 72 lei/200 cmc{sfx}",  p11roRow "car" fs 2600 3000 144 bp s!"Codul fiscal art. 470 alin. (2) pct. I.5: autoturisme 2.601-3.000 cmc, 144 lei/200 cmc{sfx}",  p11roRow "car" fs 3000 VehicleTax.noBound 290 bp s!"Codul fiscal art. 470 alin. (2) pct. I.6: autoturisme peste 3.000 cmc, 290 lei/200 cmc{sfx}"]
def p11roVeh : List VehicleTax :=
  [{ name := "Impozitul pe mijloacele de transport", kinds := ["car", "motorcycle"], fuels := [.electric], level := .local,    statute := "Codul fiscal art. 469 alin. (1) lit. n): autovehiculele acționate electric are not taxed" }]
  ++ p11roCars p11roIce 10000 ""
  ++ p11roCars p11roHyb 5000 "; art. 470 alin. (3): hibride, reduced by 50 % (the statutory minimum reduction)"
  ++ [p11roRow "motorcycle" (p11roIce ++ p11roHyb) (-1) 1600 8 10000 "Codul fiscal art. 470 alin. (2) pct. I.1: motociclete până la 1.600 cmc, 8 lei/200 cmc",     p11roRow "motorcycle" (p11roIce ++ p11roHyb) 1600 VehicleTax.noBound 9 10000 "Codul fiscal art. 470 alin. (2) pct. I.2: motociclete peste 1.600 cmc, 9 lei/200 cmc"]

/- Article469(1)(n),2025: "autovehiculele acționate electric".
The2025 electric scope includes buses/coaches/minibuses; no indexed amount is used.
Both-year source/conditions: owners/RO/VEHICLE_BUS_REVIEW.md. -/
def electricBuses25 : List VehicleTax :=
  [{ name := "Impozitul pe mijloacele de transport", kinds := ["bus", "coach", "minibus"],
     fuels := [.electric], proRata := false, level := .local,
     statute := "Codul fiscal469(1)(n),2025:autovehiculele acționate electric" }]

def annualVehicleTaxes (g : CanonGlobal) : List VehicleTax :=
  if g.year == 2025 then p11roVeh ++ electricBuses25 else p11roVeh

/- Codul fiscal art.471(1), both official year editions: full-year liability
requires ownership and Romanian registration at the previous 31 December.
The dated facts below do not substitute current registration or first registration.
Source quotations and remaining exceptions: owners/RO/VEHICLE_PRIOR_SCOPE_REVIEW.md. -/
def annualVehicleInput (g : CanonGlobal) (i : Nat) : Lean.Json :=
  let inputs := (g.assets.zipIdx.filterMap fun (a, k) =>
    if a.kind == .vehicle then some (assetJson g k) else none)
    ++ (if g.entity == .company then (TaxKernel.K.«vehicles».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList else [])
  (inputs[i]?).getD Lean.Json.null

/- HCGMB356/20.12.2024 arts.1/4, annex1 section3.1.I, in force2025;
HCGMB514/23.12.2025 arts.1/4, same annex, in force2026.
Published indexed amounts, original quotes, hashes and scope:
owners/RO/BUCHAREST_VEHICLE_REVIEW.md. Selection is an explicit tax-situs fact. -/
def vehicleBucharest (g : CanonGlobal) (i : Nat) : Bool :=
  (g.year == 2025 || g.year == 2026) &&
    ["București", "Bucureşti", "Bucuresti", "Bucharest"].contains
      (TaxKernel.K.«roVehicleTaxMunicipality».str (annualVehicleInput g i))

def vehicleHasCouncilInput (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.vehicles.zipIdx.any fun (_, i) =>
    match (annualVehicleInput g i).getObjVal? TaxKernel.K.«roVehicleTaxMunicipality».name with
    | .ok _ => true
    | .error _ => false

def vehicleCouncilScope (g : CanonGlobal) (i : Nat) : Except String Unit := do
  if g.year != 2025 && g.year != 2026 then return ()
  let j := annualVehicleInput g i
  match j.getObjVal? TaxKernel.K.«roVehicleTaxMunicipality».name with
  | .error _ => return ()
  | .ok _ =>
    if !vehicleBucharest g i then
      throw "roVehicleTaxMunicipality requires a supported municipal decision; only explicit Bucharest is read"
  match j.getObjVal? TaxKernel.K.«roVehicleRegistrationType».name with
  | .error _ => pure ()
  | .ok (.str "national") => pure ()
  | .ok _ => throw "municipal route covers nationally registered vehicles (annex3.1.I); other registration classifications are not computed"
  match j.getObjVal? TaxKernel.K.«roOwnershipSharePct».name with
  | .error _ => pure ()
  | .ok (.num n) =>
    if n.exponent != 0 || numToInt n != 100 then
      throw "municipal route requires full ownership; share allocation is not computed"
  | .ok _ => throw "roOwnershipSharePct must be a numeric full-ownership fact"
  match g.vehicles[i]? with
  | none => throw "vehicle index missing"
  | some v =>
    if v.kind == "tractor" then
      if v.fuel == .other then throw "tractor propulsion classification is not established"
      if TaxKernel.K.«roVehicleRegistrationType».str j != "national" then
        throw "tractor requires explicit roVehicleRegistrationType=national; local registration regime is not computed"
      match j.getObjVal? TaxKernel.K.«roAgriculturalUse».name with
      | .ok (.bool false) => pure ()
      | _ => throw "tractor requires explicit roAgriculturalUse=false; agricultural-use relief and evidence are not computed"
    if v.fuel != .electric then
      if v.engineCcm <= 0 then throw "municipal capacity tariff requires positive engineCcm"
      if v.kind == "car" && v.engineCcm == 3001 then
        throw "Bucharest annex row6 says peste3.001cm3; exact3001cc classification is not resolved"

def bucharestVehicleRows25 : List (List String × Int × Int × Int) :=
  [(["car"], 0, 1600, 10), (["car"], 1600, 2000, 28),
   (["car"], 2000, 2600, 107), (["car"], 2600, 3000, 215),
   (["car"], 3001, VehicleTax.noBound, 434),
   (["motorcycle", "tricycle", "quadricycle"], 0, 1600, 10),
   (["motorcycle", "tricycle", "quadricycle"], 1600, VehicleTax.noBound, 11),
   (["bus", "coach", "minibus"], 0, VehicleTax.noBound, 35),
   (["tractor"], 0, VehicleTax.noBound, 28)]

def bucharestVehicles25 : List VehicleTax :=
  [{ name := "Impozitul pe mijloacele de transport",
     kinds := ["car", "motorcycle", "tricycle", "quadricycle", "bus", "coach", "minibus", "tractor"],
     fuels := [.electric], proRata := false, level := .local,
     statute := "Codul fiscal469(1)(n),2025: autovehiculele acționate electric; București" }]
  ++ bucharestVehicleRows25.flatMap fun (ks, lo, hi, r) =>
    [(p11roIce, 10000), (p11roHyb, 500)].map fun (fs, bp) =>
      { p11roRow "" fs lo hi r bp s!"HCGMB356/20.12.2024 art.1, annex1 section3.1.I: {r}lei/200cm3; art.4 hybrids reduced95%, in force2025, București" with kinds := ks }

/- HCGMB514/23.12.2025 annex1 section3.1.I row9, in force2026:
"Tractoare înmatriculate", "30 lei/200cm3 sau fracțiune din aceasta".
No column7 tractor amount exists for art.4 low-CO2 hybrid relief; that case
is unpriced. Scope and both-year original evidence: BUCHAREST_TRACTOR_REVIEW.md. -/
def bucharestTractors26 : List VehicleTax :=
  [p11roRow "tractor" p11roIce 0 VehicleTax.noBound 30 10000
     "HCGMB514/23.12.2025 art.1, annex1 section3.1.I row9: tractoare înmatriculate,30lei/200cm3, in force2026, București",
   { p11roRow "tractor" p11roHyb 0 VehicleTax.noBound 30 10000
       "HCGMB514/23.12.2025 art.1, annex1 section3.1.I row9: hybrid tractor CO2>50g/km,30lei/200cm3, in force2026, București" with
     «when» := [(.engineCcm, 0, VehicleTax.noBound), (.co2GKm, 50, VehicleTax.noBound)] },
   { name := "Impozitul pe mijloacele de transport", kinds := ["tractor"], fuels := [.electric],
     fixed := 40, proRata := false, level := .local,
     statute := "Codul fiscal470(3^1),2026:autovehicule acționate electric,40lei/an; București" }]

def vehicleCouncilTaxes (ts : List VehicleTax) (g : CanonGlobal) (i : Nat) : List VehicleTax :=
  if !vehicleBucharest g i then ts else
  if g.year == 2025 then bucharestVehicles25 else
  let low := (ts.filter fun t => t.fuels.contains .hybrid).map fun t =>
    { t with
      «when» := t.«when».map fun (a, lo, hi) => if a == .co2GKm then (a, -1, 50) else (a, lo, hi)
      multiplierBp := 7000
      statute := t.statute ++ "; HCGMB514/23.12.2025 art.4: hybrids CO2<=50g/km, column7 reduced30%, in force2026, București" }
  (ts.map fun t => { t with statute := t.statute ++ "; HCGMB514/23.12.2025 art.1, annex1 section3.1.I, București" }) ++ low ++ bucharestTractors26


def vehiclePriorFact (j : Lean.Json) (key : String) : Except String Bool :=
  match j.getObjVal? key with
  | .error _ => .ok true
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{key} must be a boolean dated fact"

def vehicleAnnualScope (g : CanonGlobal) (i : Nat) : Except String Bool := do
  vehicleCouncilScope g i
  let j := annualVehicleInput g i
  if g.year == 2025 || g.year == 2026 then
    for key in ["roPublicInstitution", "roPublicPassengerTransport", "roHistoricVehicle", "roVehicleStockForSale", "roVehicleSpecialRelief"] do
      match j.getObjVal? key with
      | .error _ => pure ()
      | .ok (.bool false) => pure ()
      | .ok (.bool true) => throw s!"{key}: special exemption/relief conditions and evidence are not computed by the ordinary route"
      | .ok _ => throw s!"{key} must be a boolean scope fact"
  if TaxKernel.K.«roFinancialLeasing».bool j then
    throw "financial leasing: taxpayer and contract-year conditions are not computed"
  if g.year == 2026 && (TaxKernel.K.«roSameYearAcquisitionRegistrationSale».bool j ||
      TaxKernel.K.«roReregisteredAfterPriorYearRequestedDeregistration».bool j) then
    throw "2026 art.471(1^1)/(4^1) event/history exception: applicability and event dates are not computed"
  let owned ← vehiclePriorFact j "roOwnedPreviousDec31"
  let registered ← vehiclePriorFact j "roRegisteredPreviousDec31"
  return owned && registered

def vehicleAnnualEligible (g : CanonGlobal) (i : Nat) : Bool :=
  match vehicleAnnualScope g i with
  | .ok b => b
  | .error _ => false

/- HG1/2016 TitleIX point11(n), both current year keys: preserve bani until
rounding the single-vehicle principal;50bani rounds up. Points111–114 confirm
vehicle application. Sources/limits: owners/RO/VEHICLE_ROUNDING_REVIEW.md. -/
def vehicleAnnualBani (t : VehicleTax) (year : Nat) (v : Vehicle) : Int :=
  let basic := t.fixed * 100 + isum (t.parts.map fun (a, tb) =>
    let q := tb.counted ((v.attr? year a).getD 0)
    tb.band q * 100 + QtyTable.marginalNum tb.steps q * 100 / tb.den)
  basic * t.ageBp year v * t.multiplierBp / 100000000

def vehicleFractional (t : VehicleTax) (g : CanonGlobal) (v : Vehicle) : Bool :=
  (g.year == 2025 || g.year == 2026) && vehicleAnnualBani t g.year v % 100 != 0

def vehicleRoundedCharge (t : VehicleTax) (g : CanonGlobal) (v : Vehicle) (k : Nat) : Charge :=
  let c := t.toChargeIn g v k
  if !vehicleFractional t g v then c else
  let amount := (vehicleAnnualBani t g.year v + 50) / 100
  { c with gross := amount, due := amount, statute := c.statute ++ "; HG1/2016 TitleIX point11(n): single-vehicle principal,50bani rounded up" }

/- Code470(3),2025: "minimum50%, conform hotărârii consiliului local".
The minimum reduction does not establish the council-specific liability.
Both-year source/version/conditions: owners/RO/HYBRID_DECISION_REVIEW.md. -/
def vehicleHybridDecisionMissing (g : CanonGlobal) (v : Vehicle) (i : Nat) : Bool :=
  g.year == 2025 && !vehicleBucharest g i && (v.fuel == .hybrid || v.fuel == .pluginHybrid)

def vehicleHybridDecisionNotes (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.filterMap fun (v, i) =>
    if vehicleAnnualEligible g i && vehicleHybridDecisionMissing g v i then
      some s!"5200 ordinary vehicle {i + 1}:2025 hybrid council decision is required; the minimum50% reduction does not establish the exact principal (not computed; grade C)"
    else none

def annualVehicleCharges (ts : List VehicleTax) (g : CanonGlobal) : List Charge :=
  g.vehicles.zipIdx.flatMap fun (v, k) =>
    if !vehicleAnnualEligible g k || vehicleHybridDecisionMissing g v k then [] else
    (((vehicleCouncilTaxes ts g k).filter (·.computesIn g v)).take 1).filterMap fun t =>
      if vehicleFractional t g v && g.vehicles.length != 1 then none
      else some (vehicleRoundedCharge t g v k)

def vehicleRoundingNotes (ts : List VehicleTax) (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.filterMap fun (v, i) =>
    if !vehicleAnnualEligible g i || g.vehicles.length == 1 then none else
    match (vehicleCouncilTaxes ts g i).find? (·.computesIn g v) with
    | some t => if vehicleFractional t g v then
        some s!"5200 ordinary vehicle {i + 1}: fractional multi-vehicle principal aggregation is not computed (not computed; grade C)"
      else none
    | none => none

def vehicleAnnualScopeNotes (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.filterMap fun (_, i) =>
    match vehicleAnnualScope g i with
    | .ok _ => none
    | .error why => some s!"5200 ordinary annual vehicle {i + 1}: {why} (not computed)"

def vehicleOrdinaryScopeNotes (g : CanonGlobal) : List String :=
  if (g.year == 2025 || g.year == 2026) && !g.vehicles.isEmpty then
    ["5200 ordinary scope: missing/false roPublicInstitution, roPublicPassengerTransport, roHistoricVehicle, roVehicleStockForSale and roVehicleSpecialRelief retain the no-special-relief assumption. True or malformed facts are unpriced pending the complete article469 conditions/evidence; no exemption is inferred from the flag alone."]
  else []

/- Code469(1)(n),2025: "autovehiculele acționate electric".
Hydrogen fuel alone does not establish that classification; no exemption is inferred.
Both-year official copies and remaining classification gap: owners/RO/VEHICLE_COVERAGE_REVIEW.md. -/
def vehiclePropulsionNotes (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.filterMap fun (v, i) =>
    if vehicleAnnualEligible g i && v.fuel == .hydrogen then
      some s!"5200 vehicle {i + 1}: hydrogen fuel alone does not establish electric propulsion; statutory propulsion classification is not supplied (not computed; grade C)"
    else none

def tractorCouncilNotes (g : CanonGlobal) : List String :=
  if g.vehicles.zipIdx.any (fun (v, i) => v.kind == "tractor" && vehicleBucharest g i) then
    ["5200 Bucharest tractors: roVehicleRegistrationType=national and roAgriculturalUse=false are required explicit facts. Agricultural relief, local registration and2026hybrids at/below50gCO2/km or withoutCO2 remain unpriced; no column7 tractor amount is inferred. Ordinary2025/2026 tariffs are the respective published municipal28/30lei per started200cc, before payment adjustments."]
  else []

def vehicleCouncilNotes (ts : List VehicleTax) (g : CanonGlobal) : List String :=
  if !vehicleHasCouncilInput g then [] else
  tractorCouncilNotes g ++
  ["5200 municipal route: roVehicleTaxMunicipality is the tax domicile/seat/place-of-business, not physical situs. Bucharest HCGMB356/2024 for2025 and514/2025 for2026 supply ordinary principal rates and hybrid relief. National road registration and full ownership are assumed unless contrary facts are stated. Advance-payment bonuses, late charges, individual additional assessments, special sector relief and other registration classes are not computed."] ++
  (g.vehicles.zipIdx.filterMap fun (v, i) =>
    if !vehicleAnnualEligible g i || (vehicleCouncilTaxes ts g i).any (·.computesIn g v) then none else
    some s!"5200 municipal vehicle {i + 1}: no supported tariff with the supplied type, propulsion, capacity and pollution/CO2 facts (not computed; grade C)")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5200 Impozitul pe mijloacele de transport (pass 11)", covers := [.useOfGoods],
     run := fun args g prev =>
       annualVehicleCharges (annualVehicleTaxes g) g }]

def absent : List Absent :=
  [{ oecd := .other, why := "none of the taxes the TEDB lists for 2025 is levied on a base outside headings 1000-5000: taxes on buildings and land 4100; tax on means of transport 5200; non-residents' income tax 1100 / 1200; environmental stamp 5200 (§ 83); judicial stamp fee: a court fee, non-tax (§ 14); tax on domestic crude oil and gas production 5128" }]

def notes : List String := ["RO 5200 Impozitul pe mijloacele de transport pass 11: legislatie.just.ro via the Internet Archive, 2025-05-02 (`ro/law/cf_wb20250502.txt`; unchanged in the 2025-11-25 capture) (grade A)", "RO 6000 gap pass: not levied (cited, B)"]

set_option linter.unusedVariables false in
def baseUnsupported (args : List String) (g : CanonGlobal) : List String :=
  vehicleRoundingNotes (annualVehicleTaxes g) g ++
  vehicleHybridDecisionNotes g ++
  vehiclePropulsionNotes g ++
  vehicleOrdinaryScopeNotes g ++
  vehicleAnnualScopeNotes g ++
  (if !(vehicleTaxUnknown "Impozitul pe mijloacele de transport" (annualVehicleTaxes g) g).isEmpty then ["5200 Impozitul pe mijloacele de transport: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if !(vehicleTaxUnmatched "Impozitul pe mijloacele de transport" (annualVehicleTaxes g) g).isEmpty then ["5200 Impozitul pe mijloacele de transport: a vehicle no rule reaches: buses, lorries (art. 470 (2) I.7-I.9, (5)-(7) by axles and mass), trailers, other kinds (grade C)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 impozitul pe mijloacele de transport: the statute's amounts of art. 470 (2) are booked without the Bucharest council's 2025 indexation (art. 491) and additional quotas (art. 489) (grade C for the local part)"] else [])
  ++ (if !g.vehicles.isEmpty then ["5200 ordinary annual vehicle tax: roOwnedPreviousDec31 and roRegisteredPreviousDec31 state ownership and Romanian registration on the previous 31 December. Both are assumed true when absent. Current registrationCountry, physical country, firstRegYear and monthsHeld do not replace those dated facts. A false dated fact removes only the ordinary prior-year charge. Financial leasing and explicitly flagged 2026 art.471(1^1)/(4^1) exceptions are not computed; other relief and municipal-rate limitations remain."] else [])

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  if !vehicleHasCouncilInput g then baseUnsupported args g else
  vehicleRoundingNotes (annualVehicleTaxes g) g ++ vehicleHybridDecisionNotes g ++
  vehiclePropulsionNotes g ++ vehicleOrdinaryScopeNotes g ++ vehicleAnnualScopeNotes g ++
  vehicleCouncilNotes (annualVehicleTaxes g) g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p11amt p11roVeh { kind := "car", fuel := .petrol, engineCcm := 1598, firstRegYear := 2019 } == 64
#guard p11amt p11roVeh { kind := "car", fuel := .diesel, engineCcm := 1968, firstRegYear := 2019 } == 180
#guard p11amt p11roVeh { kind := "car", fuel := .petrol, engineCcm := 1600, firstRegYear := 2019 } == 64
#guard p11amt p11roVeh { kind := "car", fuel := .petrol, engineCcm := 1601, firstRegYear := 2019 } == 162
#guard p11amt p11roVeh { kind := "car", fuel := .petrol, engineCcm := 2001, firstRegYear := 2019 } == 792
#guard p11amt p11roVeh { kind := "car", fuel := .diesel, engineCcm := 3000, firstRegYear := 2019 } == 2160
#guard p11amt p11roVeh { kind := "car", fuel := .petrol, engineCcm := 3001, firstRegYear := 2019 } == 4640
#guard p11amt p11roVeh { kind := "car", fuel := .hybrid, engineCcm := 1798, firstRegYear := 2019 } == 81
#guard p11amt p11roVeh { kind := "car", fuel := .electric, firstRegYear := 2023 } == 0
#guard p11amt p11roVeh { kind := "motorcycle", fuel := .petrol, engineCcm := 1800, firstRegYear := 2020 } == 81
#guard p11amt p11roVeh { kind := "truck", fuel := .diesel, engineCcm := 7000, firstRegYear := 2020 } == -1

end RoGlobal.Other
