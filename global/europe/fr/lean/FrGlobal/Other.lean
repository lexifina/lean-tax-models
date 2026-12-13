import FrGlobal.Pit
import FrGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# FR 2025: Other family not reached (grade C)

* 5200 Taxes on use of goods (motor vehicle taxes) (the country's motor-vehicle tax act): tried not read in the P7 pass; would unlock: the vehicle tax act and the 2025 rates (no vehicle field in the canonical entity: an asset of kind vehicle with an annual value would carry it)
* 6000 Other taxes recorded by the registry (CVAE (CGI art. 1586 ter, being phased out); CFE (CGI art. 1447); taxe d'habitation on second homes): tried the registry's row (background, not a read text); not modelled; would unlock: the statutes named in the registry row

* **5200 triage (pass 7)**: blocked: the canonical input has no vehicle attributes (CO2, engine kW / cm3, mass, fuel, first registration); kernel request filed (R1 Europe pass 7); national vs municipal frame to be recorded with the act

* **6000 triage (pass 7)**: model (high revenue): CFE (CGI art. 1447) and CVAE (art. 1586 ter, being phased out); taxe d'habitation on second homes


## 5200 Taxe sur les émissions de CO2 des véhicules de tourisme (malus) (pass 10, kernel 2.4.0, grade B)
Source: Barème from Service Public (DILA), page F35947 "Taxe sur les émissions de CO2 des véhicules de tourisme (malus CO2)", table for 1 March - 31 December 2025, WLTP (Légifrance answers 403 and the Internet Archive holds no capture of L. 421-62 in its 2025 wording); L. 421-58 to L. 421-67 read in `fr/law/cibs_wb/LEGISCTA000044599051.html` and `LEGISCTA000044599077.html`.
* L. 421-59: the tax is a tariff per vehicle set by its CO2 emissions in the barème of the year of first registration (WLTP: L. 421-62)
* barème 2025 (from 1 March 2025): below 113 g/km 0 EUR; 113 g/km 50; 130 g/km 540; 150 g/km 3 119; 170 g/km 14 325; 192 g/km 67 467; above 192 g/km 70 000 (every gram in the table)
* L. 421-67: a vehicle whose energy source is exclusively electricity, hydrogen or both is exempt
* L. 421-60: 10 % less per started period of twelve months since first registration (used vehicles first registered abroad); L. 421-61 bis cap at 50 % of the price including taxes; L. 421-68 E85 abatements; family abatements: not applied (listed)
* January and February 2025 used the 2024 barème (threshold 118 g/km, `cibs_wb/LEGISCTA000044599051.html`): not split


## 5200 Taxe fixe sur les certificats d'immatriculation (pass 10, kernel 2.4.0, grade A)
Source: CIBS L. 421-37 to L. 421-40, Légifrance via the Internet Archive (`fr/law/cibs_wb/LEGISCTA000044598993.html`).
* L. 421-38: "Le montant de la taxe est égal à 11 €"; L. 421-39, 421-40: exempt certificates (address update, corrections, storm replacements)
* booked once for each vehicle registered in the year; a change of holder of a used vehicle is not in the input


## year-in-force re-cite (pass 12, FT reviewer 6 Y-12)
* malus CO2: the 2025 barème applies from 1 March 2025; January and February 2025 registrations fall under the 2024 barème (declared, not split; grade B kept)


## 5200 malus: first registrations before 1 March 2025 (pass 14, kernel 2.6.0)
Source: CIBS art. L. 421-62, Légifrance section LEGISCTA000044599051 as captured by the Internet Archive (version en vigueur au 15 juillet 2024, `fr/law/cibs_wb/LEGISCTA000044599051.html`).
* L. 421-62 (modified by loi n° 2023-1322 du 29 décembre 2023, art. 97) gives the WLTP barème for the years from 2024: 0 below 117 g/km, 50 euros at 118 g/km, rising by the gram to 55 023 euros at 193 g/km, 60 000 euros above (the text lists no line for 117 g/km itself; it is read with the 0 band)
* the next change is the 2025 finance law's barème, applied to first registrations from 1 March 2025 (pass 10); so a car first registered in January or February 2025 pays the 2024 barème, and a 2025 car whose month is not given is grade C
* Hand check (case fr-veh-feb): petrol car of 150 g/km first registered in February 2025: 2 205 euros (+ taxe fixe 11); case fr-veh-apr (April): 3 119 euros (+ 11)
-/

namespace FrGlobal.Other
open TaxKernel TaxKernel.Global

/-- CIBS L. 421-62, barème WLTP for vehicles first registered from 1 March to 31 December 2025 (euros): below 113 g/km 0,
113 g/km 50, …, 192 g/km 67 467, above 192 g/km 70 000 -/
def p10frMalus : QtyTable := QtyTable.ofCeilings [(112, 0), (113, 50), (114, 75), (115, 100), (116, 125), (117, 150), (118, 170), (119, 190), (120, 210), (121, 230), (122, 240), (123, 260), (124, 280), (125, 310), (126, 330), (127, 360), (128, 400), (129, 450), (130, 540), (131, 650), (132, 740), (133, 818), (134, 898), (135, 983), (136, 1074), (137, 1172), (138, 1276), (139, 1386), (140, 1504), (141, 1629), (142, 1761), (143, 1901), (144, 2049), (145, 2205), (146, 2370), (147, 2544), (148, 2726), (149, 2918), (150, 3119), (151, 3331), (152, 3552), (153, 3784), (154, 4026), (155, 4279), (156, 4543), (157, 4818), (158, 5105), (159, 5404), (160, 5715), (161, 6126), (162, 6637), (163, 7248), (164, 7959), (165, 8770), (166, 9681), (167, 10692), (168, 11803), (169, 13014), (170, 14325), (171, 15736), (172, 17247), (173, 18858), (174, 20569), (175, 22380), (176, 24291), (177, 26302), (178, 28413), (179, 30624), (180, 32935), (181, 35346), (182, 37857), (183, 40468), (184, 43179), (185, 45990), (186, 48901), (187, 51912), (188, 55023), (189, 58134), (190, 61245), (191, 64356), (192, 67467)] 70000
/-- CIBS L. 421-62 as modified by loi n° 2023-1322 art. 97, barème WLTP "pour les années à compter de 2024": below 117 g/km 0, 118 g/km 50, …, 193 g/km 55 023, above 193 g/km 60 000 (euros); in force for first registrations up to 28 February 2025 -/
def p14frMalus24 : QtyTable := QtyTable.ofCeilings [(117, 0), (118, 50), (119, 75), (120, 100), (121, 125), (122, 150), (123, 170), (124, 190), (125, 210), (126, 230), (127, 240), (128, 260), (129, 280), (130, 310), (131, 330), (132, 360), (133, 400), (134, 450), (135, 540), (136, 650), (137, 740), (138, 818), (139, 898), (140, 983), (141, 1074), (142, 1172), (143, 1276), (144, 1386), (145, 1504), (146, 1629), (147, 1761), (148, 1901), (149, 2049), (150, 2205), (151, 2370), (152, 2544), (153, 2726), (154, 2918), (155, 3119), (156, 3331), (157, 3552), (158, 3784), (159, 4026), (160, 4279), (161, 4543), (162, 4818), (163, 5105), (164, 5404), (165, 5715), (166, 6126), (167, 6537), (168, 7248), (169, 7959), (170, 8770), (171, 9681), (172, 10692), (173, 11803), (174, 13014), (175, 14325), (176, 15736), (177, 17247), (178, 18858), (179, 20569), (180, 22380), (181, 24291), (182, 26302), (183, 28413), (184, 30624), (185, 32935), (186, 35346), (187, 37857), (188, 40468), (189, 43179), (190, 45990), (191, 48901), (192, 51912), (193, 55023)] 60000
def p10frVeh : List VehicleTax :=
  [{ name := "Taxe sur les émissions de CO2 des véhicules de tourisme (malus)", kinds := [.car], occasion := .registration,    fuels := [.electric, .hydrogen], statute := "CIBS L. 421-67: a vehicle whose energy source is exclusively electricity, hydrogen or both is exempt" },  { name := "Taxe sur les émissions de CO2 des véhicules de tourisme (malus)", kinds := [.car], occasion := .registration,    regFrom := 2025, regTo := 2025, regFromDate := some (TaxKernel.Global.CalDay.ymd 2025 3 1), parts := [(.co2GKm, p10frMalus)],    statute := "CIBS L. 421-59 1°, L. 421-62: barème WLTP of the year of first registration (2025, from 1 March 2025)" }, { name := "Taxe sur les émissions de CO2 des véhicules de tourisme (malus)", kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025, regToDate := some (TaxKernel.Global.CalDay.ymd 2025 2 28), parts := [(.co2GKm, p14frMalus24)], statute := "CIBS L. 421-59 1°, L. 421-62 (loi n° 2023-1322 art. 97): barème WLTP for first registrations from 1 January to 28 February 2025" }]
/-- CIBS L. 421-38: taxe fixe on the issue of a registration certificate, 11 € -/
def p10frFixe : List VehicleTax :=
  [{ name := "Taxe fixe sur les certificats d'immatriculation", occasion := .registration, fixed := 11,    statute := "CIBS L. 421-30 1°, L. 421-38: 11 €" }]

/-- 2025 fix (builder 5, research reviewer I c2025/fr.json entry 8): taxe sur la masse en ordre de marche des véhicules
de tourisme (malus au poids), CIBS L. 421-71 ff., due on the first registration in France (L. 421-30 4° b).
L. 421-72: the sum over each fraction of the mass in running order (kg, rounded to the unit) of the fraction times its
marginal rate; L. 421-75 barème "pour les années 2024 et 2025" (loi 2023-1322 art. 97; identical in the loi 2025-127
wording from 1.3.2025): up to 1 599 kg 0, 1 600-1 799 10 €, 1 800-1 899 15, 1 900-1 999 20, 2 000-2 099 25, from
2 100 30 €. Read literally, the fraction "de 1 600 à 1 799" holds kilograms 1 600 to 1 799, so a car of 1 600 kg pays
10 € (steps from 1 599: units in (from, next]). Electric, hydrogen and hybrid cars: L. 421-78 (exempt) and L. 421-79-1
(100 kg abatement) in the loi 2023-1322 wording (Légifrance capture 17.7.2024), applied to first registrations up to
28.2.2025 only; from 1.3.2025 their wording (loi 2025-127) was not read (grade C). Plug-in hybrids: exempt to 28.2.2025
when the electric range exceeds 50 km (L. 421-79), not given (grade C). Kernel: VehicleTax on massKg (2.4.0). -/
def masseName : String := "Taxe sur la masse en ordre de marche des véhicules de tourisme (malus au poids)"
def masseBareme25 : QtyTable := { steps := [(1599, 1000), (1799, 1500), (1899, 2000), (1999, 2500), (2099, 3000)], den := 100 }
/-- the same barème on the mass less the 100 kg abatement of L. 421-79-1 -/
def masseBareme25h : QtyTable := { steps := [(1699, 1000), (1899, 1500), (1999, 2000), (2099, 2500), (2199, 3000)], den := 100 }
def masse25 : List VehicleTax :=
  [{ name := masseName, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025,
     fuels := [.petrol, .diesel, .lpg, .cng, .other], parts := [(.massKg, masseBareme25)],
     statute := "CIBS L. 421-72, L. 421-75: barème pour les années 2024 et 2025 (0 to 1 599 kg; 10 / 15 / 20 / 25 / 30 € per kg from 1 600 / 1 800 / 1 900 / 2 000 / 2 100 kg)" },
   { name := masseName, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025,
     fuels := [.electric, .hydrogen], «when» := [(.firstRegMonth, 0, 12)],
     statute := "CIBS L421-78, version2022-01-01 to2026-03-01 (LEGIARTI000044603109): exclusively electric/hydrogen vehicles exempt throughout2025" },
   { name := masseName, kinds := [.car], occasion := .registration, regFrom := 2025, regTo := 2025,
     fuels := [.hybrid], «when» := [(.firstRegMonth, 0, 2)], parts := [(.massKg, masseBareme25h)],
     statute := "CIBS L. 421-75, L. 421-79-1 (loi 2023-1322 art. 99 wording, to 28.2.2025): mass less 100 kg" }]

/-- CIBS L421-74, unchanged from2022-01-01 through2026:
"ne pas excéder un seuil égal à la différence" between the relevant maximum
CO2 tariff and the CO2 charge. L421-62: "Supérieures à193 |60000" for January-
February2025; "Supérieures à192 |70000" for March-December2025.
Official DILA LEGIARTI000044603121; source dates/hashes in owner MASS_CAP_SOURCES.md.
Only the existing ordinary new2025 WLTP calculations are combined here;
used imports, special relief and unassessed CO2 calculations remain outside. -/
def capReady25 (g : CanonGlobal) (v : Vehicle) : Bool :=
  g.year == 2025 && v.firstRegYear == 2025 && 1 ≤ v.firstRegMonth &&
    v.firstRegMonth ≤ 12 && p10frVeh.any (fun t => t.computesIn g v)

def cappedMasseCharges25 (g : CanonGlobal) : List Charge :=
  g.vehicles.zipIdx.flatMap fun (v, k) =>
    let ms := (masse25.filter (fun t => t.computesIn g v)).take 1
    ms.map fun t =>
      let c := t.toChargeIn g v k
      if !capReady25 g v then c else
      match (p10frVeh.filter (fun ct => ct.computesIn g v)).head? with
      | none => c
      | some ct =>
        let maximum := if v.firstRegMonth ≤ 2 then 60000 else 70000
        let limit := max 0 (maximum - (ct.toChargeIn g v k).due)
        if c.due > limit then
          { c with gross := limit, due := limit, statute := c.statute ++ "; CIBS L421-74: mass tax limited to the applicable maximum CO2 tariff less this vehicle's CO2 tax" }
        else c

def masseF : Family :=
  { name := "5200 Taxe sur la masse en ordre de marche (malus au poids)", covers := [.useOfGoods],
    run := fun _ g _ => cappedMasseCharges25 g }

/-- notes of the mass tax for the rules `vs`: attributes missing, cars no rule reaches (`missed`), the L. 421-74 limit
(`room v`: the CO2 tax's top tariff less the car's CO2 tax), the L. 421-77 abatement for 8 seats (`seats`), and the
personal reliefs not applied -/
def masseNotes (vs : List VehicleTax) (missed seats : String) (room : Vehicle → Int) (g : CanonGlobal) : List String :=
  let cars := g.vehicles.filter (fun v => v.newReg && v.kind == .car)
  let due := fun (v : Vehicle) => (vs.filter (·.selects g.year v)).head?.map (fun t => t.amount g.year v)
  (if !(vehicleTaxUnknown masseName vs g).isEmpty then ["5200 Taxe sur la masse en ordre de marche: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if cars.any (fun v => !(vs.any (·.selects g.year v))) then [missed] else [])
  ++ (if cars.any (fun v => 0 ≤ v.co2GKm && 0 ≤ v.massKg && (due v).any (fun a => a > room v)) then ["5200 Taxe sur la masse en ordre de marche: the limit of L. 421-74 (CO2 tax top tariff less the car's CO2 tax) is not applied (grade C)"] else [])
  ++ (if cars.any (fun v => 8 ≤ v.seats) then [seats] else [])
  ++ (if cars.any (fun v => 0 ≤ v.massKg && (due v).any (fun a => 0 < a)) then ["5200 Taxe sur la masse en ordre de marche: personal reliefs (L. 421-76 wheelchair access, L. 421-80 disability, L. 421-81 three children) not applied (grade C)"] else [])

def masseUnsupported (g : CanonGlobal) : List String :=
  (masseNotes masse25
    "5200 Taxe sur la masse en ordre de marche: a car no rule reaches: non-rechargeable hybrid cars first registered from 1.3.2025 (the read L421-79-1 100 kg allowance is not yet computed for this period), plug-in hybrids (read L421-79 from1January2025: 200 kg within15% for homologated electric city range above50km, not given), cars first registered before 2025 (décote L. 421-73) (grade C)"
    "5200 Taxe sur la masse en ordre de marche: the 500 kg abatement of L. 421-77 (8 seats or more, held by a legal person) is not applied (grade C)"
    (fun v => if 1 ≤ v.firstRegMonth && v.firstRegMonth ≤ 2 then 60000 - p14frMalus24.amount v.co2GKm else 70000 - p10frMalus.amount v.co2GKm) g).filter (fun note =>
      !(note.startsWith "5200 Taxe sur la masse en ordre de marche: the limit of L. 421-74") ||
      g.vehicles.any (fun v => v.newReg && v.kind == .car && !capReady25 g v))

set_option linter.unusedVariables false in
/-- CGI art. 1586 quater I (france-law HEAD; NOTA: loi 2025-127 art. 62 VI A, "impositions dues au titre de 2026 et de
2027"), the rate in hundredths of a percent: "a) ... chiffre d'affaires est inférieur à 500 000 €, le taux est nul ;
b) ... entre 500 000 € et 3 000 000 € : 0,094 % × (montant du chiffre d'affaires-500 000 €)/2 500 000 € ; c) ... entre
3 000 000 € et 10 000 000 € : 0,094 % + 0,169 % × (montant du chiffre d'affaires-3 000 000 €)/7 000 000 € ; d) ... entre
10 000 000 € et 50 000 000 € : 0,263 % + 0,019 % × (montant du chiffre d'affaires-10 000 000 €)/40 000 000 € ; e) ...
supérieur à 50 000 000 €, à 0,28 %. Les taux mentionnés aux b, c et d sont exprimés en pourcentages et arrondis au
centième le plus proche." -/
def cvaeRateBp26 (ca : Int) : Int :=
  if ca < 500000 then 0
  else if ca ≤ 3000000 then divR .halfUp (94 * (ca - 500000)) 25000000
  else if ca ≤ 10000000 then divR .halfUp (94 * 7000000 + 169 * (ca - 3000000)) 70000000
  else if ca ≤ 50000000 then divR .halfUp (263 * 40000000 + 19 * (ca - 10000000)) 400000000
  else 28
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cvaeRateBp26 499999 = 0 ∧ cvaeRateBp26 3000000 = 9 ∧ cvaeRateBp26 10000000 = 26 ∧ cvaeRateBp26 50000000 = 28 ∧ cvaeRateBp26 60000000 = 28

/-- Cotisation sur la valeur ajoutée des entreprises, 2026 and 2027 (BL-FR-06). CGI art. 1586 ter I: due by
enterprises "dont le chiffre d'affaires est supérieur à 152 500 €"; II: "égale à une fraction de la valeur ajoutée
produite par l'entreprise". Art. 1586 sexies I 7: the value added "ne peut excéder" 80 % of turnover (turnover up to
7,6 million €) or 85 %. Art. 1586 quater II: "Les entreprises dont le chiffre d'affaires est inférieur à 2 000 000 €
bénéficient d'un dégrèvement de 188 €". Art. 1586 septies: not due "lorsque son montant annuel n'excède pas 63 euros".
The value added is the input `company.valueAdded` (art. 1586 sexies I 4; it cannot be derived from profit): without it
nothing is charged. The group turnover rule (I bis), the taxe additionnelle (art. 1600) and the art. 1647 B sexies cap
are not applied. -/
def cvaeDue26 (ca va : Int) : Int :=
  if va ≤ 0 || ca ≤ 152500 then 0 else
  let vaCap := min va (divR .down (ca * (if ca ≤ 7600000 then 80 else 85)) 100)
  let due := divR .halfUp (vaCap * cvaeRateBp26 ca) 10000 - (if ca < 2000000 then 188 else 0)
  if due ≤ 63 then 0 else due
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cvaeDue26 20000000 8000000 = 21600 ∧ cvaeDue26 400000 300000 = 0 ∧ cvaeDue26 1900000 1500000 = 562

set_option linter.unusedVariables false in
def cvaeF : Family :=
  { name := "6000 Cotisation sur la valeur ajoutée des entreprises (CVAE)", covers := [.other],
    run := fun args g prev =>
      if g.entity != .company || g.year < 2026 || g.year > 2027 then [] else
      let va := TaxKernel.K.«valueAdded».int (g.raw.getObjValD TaxKernel.K.«company».name)
      let due := cvaeDue26 g.company.turnover va
      if due ≤ 0 then [] else
        [flatCharge .other "Cotisation sur la valeur ajoutée des entreprises (CVAE)" due (base := va)
          (statute := "CGI art. 1586 ter, 1586 quater I and II (rates for 2026 and 2027, loi 2025-127 art. 62), 1586 sexies I 7, 1586 septies; value added as given (company.valueAdded)")] }

/-- BL-FR-04: taxe sur certains services numériques (CIBS art. L. 453-45 to L. 453-82), as the 2026 notice of the
tax administration states it (impots.gouv.fr, notice 3517-S-NOT-SD n° 51306#18, ligne 93): "une taxe sur certains
services fournis par les grandes entreprises du secteur numérique (intermédiation numérique et service de publicité
ciblée), sous réserve de l'atteinte de seuils appréciés au niveau mondial (750 M€) et national (25 M€). La taxe est
calculée en appliquant un taux de 3 % sur le montant des sommes perçues en contrepartie de ces services numériques,
dans la mesure où ces sommes sont rattachables à la France." Inputs: `company.digitalServicesRevenueFrance` (the sums
attributable to France) and `company.digitalServicesRevenueWorld`; both thresholds must be exceeded (the thresholds
are those of the previous calendar year and of the group: the amounts given are taken as such). Checked on the code
itself (DILA LEGI archive of 8 Nov 2026): CIBS art. L. 453-65 "excède 750 millions d'euros", L. 453-66
"excède 25 millions d'euros", L. 453-70 "2° Le taux de 3 %". -/
def tsnDue (fr world : Int) : Int :=
  if world > 750000000 && fr > 25000000 then divR .halfUp (fr * 300) 10000 else 0
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tsnDue 100000000 2000000000 = 3000000 ∧ tsnDue 25000000 2000000000 = 0 ∧ tsnDue 100000000 750000000 = 0

set_option linter.unusedVariables false in
def tsnF : Family :=
  { name := "5120 Taxe sur certains services numériques (TSN)", covers := [.goodsOther],
    run := fun args g prev =>
      if g.entity != .company || g.year < 2026 then [] else
      let co := g.raw.getObjValD TaxKernel.K.«company».name
      let fr := TaxKernel.K.«digitalServicesRevenueFrance».int co
      let due := tsnDue fr (TaxKernel.K.«digitalServicesRevenueWorld».int co)
      if due ≤ 0 then [] else
        [flatCharge .goodsOther "Taxe sur certains services numériques (TSN)" due (base := fr)
          (statute := "CIBS art. L. 453-65 (worldwide threshold 750 M€), L. 453-66 (national threshold 25 M€), L. 453-70 (3 % of the sums received for the taxable services, weighted by the national footprint); read in the DILA LEGI archive of 8 Nov 2026, versions in force since 1 January 2024")] }

/-- BL-FR-06 (CFE half): CGI art. 1447 I (france-law HEAD): "La cotisation foncière des entreprises est due chaque
année par les personnes physiques ou morales ... qui exercent à titre habituel une activité professionnelle non
salariée"; art. 1467: it "a pour base la valeur locative des biens passibles d'une taxe foncière situés en France ...
dont le redevable a disposé pour les besoins de son activité professionnelle". The rate is voted by the commune or
its grouping, so it is an input: `company.cfeRentalValue` (the base) and `company.cfeRateBp` (the local rate in basis
points). The minimum contribution of art. 1647 D (a base the municipal council sets within a band) and the
management fees are not applied; without both inputs nothing is charged. -/
def cfeDue (base rateBp : Int) : Int := if base ≤ 0 || rateBp ≤ 0 then 0 else divR .halfUp (base * rateBp) 10000
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cfeDue 200000 2600 = 52000 ∧ cfeDue 200000 0 = 0

set_option linter.unusedVariables false in
def cfeF : Family :=
  { name := "4100 Cotisation foncière des entreprises (CFE)", covers := [.propertyRecurrent],
    run := fun args g prev =>
      if g.entity != .company || g.year < 2026 then [] else
      let co := g.raw.getObjValD TaxKernel.K.«company».name
      let base := TaxKernel.K.«cfeRentalValue».int co
      let due := cfeDue base (TaxKernel.K.«cfeRateBp».int co)
      if due ≤ 0 then [] else
        [flatCharge .propertyRecurrent "Cotisation foncière des entreprises (CFE)" due (base := base) (level := .local)
          (statute := "CGI art. 1447, 1467: rental value of the premises at the rate voted locally (company.cfeRentalValue, company.cfeRateBp); art. 1647 D minimum not applied")] }

/-! ## BL-FR-07: contributions of the self-employed outside the micro regime (artisan, commerçant), 2026

Urssaf, "Taux de cotisations - Artisan, commerçant et profession libérale non réglementée" (urssaf.fr, read 2 Dec
2026; barème of décret n° 2024-688 with the single base of LFSS 2024 art. 18; Pass 48 060 €): maladie-maternité 0 %
below 20 % of the Pass, "taux progressif" 0-1,50 % (20-40 %), 1,50-4 % (40-60 %), 4-6,50 % (60-110 %), 6,50-7,70 %
(110-200 %), 7,70-8,50 % (200-300 %), "part des revenus supérieure" to 300 %: 6,50 %; indemnités journalières 0,50 %
within 5 Pass (minimum base 40 % of the Pass); retraite de base 17,87 % within 1 Pass (minimum base 5 409 €) and
0,72 % above; retraite complémentaire 8,10 % within 1 Pass, 9,10 % from 1 to 4 Pass; invalidité-décès 1,30 % within
1 Pass (minimum base 5 527 €); allocations familiales 0 % below 110 % of the Pass, progressive 0-3,10 % to 140 %,
3,10 % above; CSG-CRDS 9,70 %; formation professionnelle 0,25 % of the Pass (commerçant). A progressive rate is read
as rising in a straight line between the ends of its band and applying to the whole income. The base is the
professional income before contributions less the 26 % allowance (CSS art. L. 136-3 as rewritten by LFSS 2024
art. 18; its floor of 1,76 % and ceiling of 130 % of the Pass are taken from that article, not re-read today).
`selfEmployment` is the taxable profit, i.e. after the deductible contributions (all but 2,9 points of CSG-CRDS),
so the income before contributions is solved from it. Not applied: ACRE, the professions libérales réglementées,
the conjoint collaborateur, the overseas rates. -/
def tiPass26 : Int := 48060
/-- a rate (millionths) rising in a straight line from r0 at a0 to r1 at a1, applied to the whole of `a` -/
def tiProg (r0 r1 a0 a1 a : Int) : Int := divR .halfUp (a * (r0 + divR .down ((r1 - r0) * (a - a0)) (a1 - a0))) 1000000
def tiMaladie (a : Int) : Int :=
  if a < 9612 then 0 else if a < 19224 then tiProg 0 15000 9612 19224 a
  else if a < 28836 then tiProg 15000 40000 19224 28836 a else if a < 52866 then tiProg 40000 65000 28836 52866 a
  else if a < 96120 then tiProg 65000 77000 52866 96120 a else if a ≤ 144180 then tiProg 77000 85000 96120 144180 a
  else divR .halfUp (144180 * 850) 10000 + divR .halfUp ((a - 144180) * 650) 10000
def tiFamille (a : Int) : Int :=
  if a < 52866 then 0 else if a < 67284 then tiProg 0 31000 52866 67284 a else divR .halfUp (a * 310) 10000
/-- (contributions other than CSG-CRDS, CSG-CRDS) on the base `a` -/
def tiOn (a : Int) : Int × Int :=
  let p := tiPass26
  (tiMaladie a + divR .halfUp (min (max a 19224) (5 * p) * 50) 10000
    + divR .halfUp (min (max a 5409) p * 1787) 10000 + divR .halfUp (pos (a - p) * 72) 10000
    + divR .halfUp (min a p * 810) 10000 + divR .halfUp (pos (min a (4 * p) - p) * 910) 10000
    + divR .halfUp (min (max a 5527) p * 130) 10000 + tiFamille a + divR .halfUp (p * 25) 10000,
   divR .halfUp (a * 970) 10000)
def tiBase (r : Int) : Int := pos r - min (max (divR .halfUp (pos r * 26) 100) (divR .halfUp (tiPass26 * 176) 10000)) (divR .down (tiPass26 * 130) 100)
/-- from the taxable profit `p` to the base: income before contributions r = p + contributions - 2,9 % of the base -/
def tiSolve (p : Int) : Int :=
  let r := (List.range 60).foldl (fun r _ => let a := pos (tiBase r); let (c, s) := tiOn a; p + c + s - divR .halfUp (a * 290) 10000) p
  pos (tiBase r)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tiMaladie 9611 = 0 ∧ tiMaladie 52866 = 3436 ∧ tiFamille 67284 = 2086 ∧ (tiOn 48060).2 = 4662

/-! ## Professions libérales réglementées, 2026 (2 Dec 2026)

`adults[].frLiberalFund` names the pension section: cipav, carmf (doctors; `frDoctorSector` 2 for secteur 2),
carpimko (auxiliaires médicaux), carcdsf (dental surgeons), cnbf (lawyers). Sources read 2 Dec 2026, Pass 48 060 €:
* Urssaf, «Taux de cotisations - Profession libérale réglementée hors Cipav» and «... relevant de la Cipav»:
  maladie-maternité on the same progressive scale as above (0 % below 20 % of the Pass ... 8,50 % at 300 %, 6,50 %
  above); indemnités journalières 0,30 % within 3 Pass (minimum base 19 224 €); allocations familiales 0 % below
  110 % of the Pass, progressive to 3,10 % at 140 %; CSG-CRDS 9,70 %; formation professionnelle 0,25 % of the Pass;
  retraite de base CnavPL 8,73 % within 1 Pass + 1,87 % within 5 Pass (minimum base 5 409 €). Cipav: retraite
  complémentaire 11 % within 1 Pass + 21 % from 1 to 4 Pass; invalidité-décès 0,50 % within 1,85 Pass (minimum base
  17 782 €); maxima 8 690, 35 565 and 445 €.
* Urssaf, «Taux de cotisations - Praticien et auxiliaire médical»: on conventioned income the scale is 0-8,50 % and
  the health insurance takes over 0-8,40 %: the practitioner's share is read as 0,10 % of the income (never above
  the scale); Curps 0,50 % within 240 € (doctors). The take-over of family allowances for secteur 1 doctors (100 %,
  75 % or 60 % by band) and the 3,25 % on fee overruns are not applied.
* CARMF, «Taux 2026»: régime complémentaire 11,80 % within 168 210 € (3,5 Pass); invalidité-décès 626 € below
  1 Pass, 434 € + 0,40 % of income from 1 to 3 Pass, 1 010 € above; ASV 1 917 € + 1,3333 % (secteur 1) or 5 751 € +
  4,00 % (secteur 2) of income within 5 Pass.
* CARPIMKO, «Mes cotisations s'adaptent à mes revenus» (2026): régime complémentaire 8,70 % of the base between
  0,5 and 3 Pass (2 091 € to 12 544 €); invalidité-décès 1 022 €; ASV flat 224 € (member's part; the proportional
  part of 0,40 % is shared with the health insurance in a split the page does not give: not applied).
* CARCDSF, «Montant des cotisations» (2026, dental surgeons): régime complémentaire 3 210,60 € + 11,35 % of income
  between 31 239 € and 240 300 €; PCV 1 663,60 € + 0,725 % within 240 300 €; invalidité-décès and indemnité
  journalière 1 235 €.
* CNBF, «Barème des cotisations et prestations pour l'année 2026»: retraite de base flat 1 988 € (sixth year and
  later; lower in the first five years: not an input) + 3,20 % within 297 549 €; contribution équivalente aux
  droits de plaidoirie 13 € per 574 € of income within 297 549 € (pleading fees actually paid are not an input);
  retraite complémentaire class 1: 7 % to 42 507 €, 10,40 % to 85 014 €, 12,20 % to 127 521 €, 14 % to 170 028 €,
  15,80 % to 212 535 €; invalidité-décès 170 €. Lawyers are outside the 0,30 % daily-allowance scheme.
The funds' own income years (N-1, N-2) and adjustments are not followed: every scheme is put on the year's base. -/
def plBaseCnavpl (a : Int) : Int :=
  divR .halfUp (min (max a 5409) tiPass26 * 873) 10000 + divR .halfUp (min (max a 5409) (5 * tiPass26) * 187) 10000
/-- marginal bands (from, to, rate in ten-thousandths) -/
def plBands (bs : List (Int × Int × Int)) (a : Int) : Int :=
  bs.foldl (fun acc (b : Int × Int × Int) => acc + divR .halfUp (pos (min a b.2.1 - b.1) * b.2.2) 10000) 0
/-- the pension section's own schemes: base, complémentaire, invalidité-décès, ASV / PCV -/
def plFund (fund : String) (sector2 : Bool) (a : Int) : Int :=
  let p := tiPass26
  if fund == "cipav" then
    plBaseCnavpl a + plBands [(0, p, 1100), (p, 4 * p, 2100)] a + divR .halfUp (min (max a 17782) 88911 * 50) 10000
  else if fund == "carmf" then
    plBaseCnavpl a + divR .halfUp (min a 168210 * 1180) 10000
      + (if a < 48060 then 626 else if a ≤ 144179 then 434 + divR .halfUp (a * 40) 10000 else 1010)
      + (if sector2 then 5751 + divR .halfUp (min a 240300 * 400) 10000 else 1917 + divR .halfUp (min a 240300 * 13333) 1000000)
  else if fund == "carpimko" then
    plBaseCnavpl a + divR .halfUp (min (max a 24030) 144180 * 870) 10000 + 1022 + 224
  else if fund == "carcdsf" then
    plBaseCnavpl a + 3211 + divR .halfUp (pos (min a 240300 - 31239) * 1135) 10000
      + 1664 + divR .halfUp (min a 240300 * 725) 100000 + 1235
  else if fund == "cnbf" then
    1988 + divR .halfUp (min a 297549 * 320) 10000 + divR .down (13 * min a 297549) 574
      + plBands [(0, 42507, 700), (42507, 85014, 1040), (85014, 127521, 1220), (127521, 170028, 1400), (170028, 212535, 1580)] a + 170
  else 0
def plFunds : List String := ["cipav", "carmf", "carpimko", "carcdsf", "cnbf"]
/-- (contributions other than CSG-CRDS, CSG-CRDS) on the base `a` -/
def plOn (fund : String) (sector2 : Bool) (a : Int) : Int × Int :=
  let p := tiPass26
  let conventioned := (fund == "carmf" && !sector2) || fund == "carpimko" || fund == "carcdsf"
  let maladie := if conventioned then min (tiMaladie a) (divR .halfUp (a * 10) 10000) else tiMaladie a
  let ij := if fund == "cnbf" then 0 else divR .halfUp (min (max a 19224) (3 * p) * 30) 10000
  let curps := if fund == "carmf" then min 240 (divR .halfUp (a * 50) 10000) else 0
  (maladie + ij + tiFamille a + divR .halfUp (p * 25) 10000 + curps + plFund fund sector2 a,
   divR .halfUp (a * 970) 10000)
def plSolve (fund : String) (sector2 : Bool) (p : Int) : Int :=
  let r := (List.range 60).foldl (fun r _ => let a := pos (tiBase r); let (c, s) := plOn fund sector2 a; p + c + s - divR .halfUp (a * 290) 10000) p
  pos (tiBase r)
def plStatute : String :=
  "CSS art. L. 131-6, L. 136-3, L. 621-1 s., L. 642-1, L. 644-1, L. 645-1, L. 652-6 s.: barèmes 2026 published by the Urssaf (professions libérales réglementées; praticiens et auxiliaires médicaux) and by the section named in frLiberalFund (Cipav, CARMF, CARPIMKO, CARCDSF, CNBF), Pass 48 060 €; every scheme on the year's base"
def plRelabel (reg : Bool) (fund : String) (cs : List Charge) : List Charge :=
  if !reg then cs else cs.map fun c =>
    if c.oecd == .sscSelf then { c with tax := s!"Cotisations sociales des professions libérales réglementées ({fund})", statute := plStatute } else c
-- Urssaf maxima for the Cipav: 8 690 + 35 565 + 445; CARMF example for an income of 80 000: 9 440 and 754
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard plFund "cipav" false 300000 = 8690 + 35565 + 445
#guard divR .halfUp (min 80000 168210 * 1180) 10000 = 9440 ∧ 434 + divR .halfUp (80000 * 40) 10000 = 754
#guard plBands [(0, 42507, 700), (42507, 85014, 1040)] 50000 = 2975 + 779

/-- Cotisation subsidiaire maladie (2 Dec 2026). CSS art. L. 380-2: persons under art. L. 160-1 owe a yearly
contribution when «leurs revenus tirés ... d'activités professionnelles exercées en France sont inférieurs à un
seuil fixé par décret» and they «n'ont perçu ni pension de retraite ou d'invalidité, ni rente, ni aucun montant
d'allocation de chômage»; it is assessed on «revenus fonciers, de capitaux mobiliers, des plus-values de cession à
titre onéreux de biens ou de droits de toute nature» and non-professional business income. Art. D. 380-1 I (décret
n° 2019-349): «Montant de la cotisation = 6,5 % × (A-0,5 × PASS) × [1-R/ (0,2 × PASS)]», A within eight times the
Pass, R the professional income. Computed for a household of one adult without a pension (the conditions on the
spouse or partner and the sharing of a couple's income are not modelled: nothing is charged on a two-adult line). -/
def pumaDue (capital work : Int) : Int :=
  let seuil := divR .down (tiPass26 * 20) 100
  if work ≥ seuil then 0 else
  divR .halfUp (65 * pos (min capital (8 * tiPass26) - tiPass26 / 2) * (seuil - pos work)) (1000 * seuil)
def pumaCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || g.year < 2026 then [] else
  let c := g.household
  match c.adults with
  | [a] =>
    let capital := pos c.interest + pos c.dividends + pos c.capitalGains + pos c.rentalIncome
    let due := if a.pension > 0 then 0 else pumaDue capital (pos a.wages + pos a.selfEmployment)
    if due ≤ 0 then [] else
      [flatCharge .sscSelf "Cotisation subsidiaire maladie (PUMa)" due (level := .social) (base := min capital (8 * tiPass26))
        (statute := "CSS art. L. 380-2, D. 380-1 I: 6,5 % × (A - 0,5 Pass) × [1 - R / (0,2 Pass)], A within 8 Pass (Pass 48 060 €)")]
  | _ => []
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pumaDue 400000 0 = 23429 ∧ pumaDue 400000 9612 = 0 ∧ pumaDue 24030 0 = 0 ∧ pumaDue 100000 4806 = 2469

set_option linter.unusedVariables false in
def tiF : Family :=
  { name := "2300 cotisations des travailleurs indépendants (régime réel)", covers := [.sscSelf],
    run := fun args g prev =>
      if g.entity == .company || g.year < 2026 || TaxKernel.K.«frMicroEligible».bool g.raw then [] else
      (g.household.adults.zipIdx.map fun (a, i) =>
        let raw := (TaxKernel.K.«adults».arr g.household.raw)[i]?.getD Lean.Json.null
        -- an adult who declares the regime (simplifiedRegime true: micro-social; false: the real-regime rules of
        -- HouseholdConcepts, L. 136-3 / D. 136-5) or frIndependentRealProfit is assessed there, never twice
        if a.selfEmployment ≤ 0 || TaxKernel.K.«simplifiedRegime».bool raw
            || FrGlobal.HouseholdConcepts.frRealActivityProfit raw > 0 then [] else
        -- CSS art. R. 613-17: for an affiliation shorter than the year the Pass is reduced pro rata; every band of the
        -- barème is a share of the Pass, so the contributions are those of the annualised income, times days / 365
        -- (the minimum bases are scaled with it; D. 633-2 keeps the pension minimum whole from 90 days: not applied)
        let d := TaxKernel.K.«frAffiliationDays».int raw
        let part := 0 < d && d < 365
        let fund := (TaxKernel.K.«frLiberalFund».str raw).toLower
        let reg := plFunds.contains fund
        let sector2 := TaxKernel.K.«frDoctorSector».int raw == 2
        let b0 := (if reg then plSolve fund sector2 else tiSolve) (if part then divR .halfUp (a.selfEmployment * 365) d else a.selfEmployment)
        let (c0, s0) := if reg then plOn fund sector2 b0 else tiOn b0
        let b := if part then divR .halfUp (b0 * d) 365 else b0
        let c := if part then divR .halfUp (c0 * d) 365 else c0
        let s := if part then divR .halfUp (s0 * d) 365 else s0
        plRelabel reg fund [flatCharge .sscSelf "Cotisations sociales des travailleurs indépendants (artisan, commerçant)" c (event := s!"adult {i + 1}") (level := .social) (base := b)
           (statute := "CSS art. L. 131-6, L. 136-3 (LFSS 2024 art. 18), barème du décret n° 2024-688 as published by the Urssaf for 2026 (Pass 48 060 €): maladie, indemnités journalières, retraite de base et complémentaire, invalidité-décès, allocations familiales, formation; base = income before contributions less 26 %"),
         flatCharge .pit "CSG-CRDS des travailleurs indépendants" s (event := s!"adult {i + 1}") (base := b)
           (statute := "CSS art. L. 136-3: CSG-CRDS 9,70 % on the same base (Urssaf 2026)")]).flatten ++ pumaCharges g }

def families : List Family :=
  [{ name := "5200 Taxe sur les émissions de CO2 des véhicules de tourisme (malus) (pass 10)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleTaxCharges p10frVeh g (firstOnly := true) },
   { name := "5200 Taxe fixe sur les certificats d'immatriculation (pass 10)", covers := [.useOfGoods],
     run := fun args g prev =>
       vehicleTaxCharges p10frFixe g (firstOnly := true) },
   masseF, cvaeF, tsnF, cfeF, tiF]

def absent : List Absent :=
  []

def notes : List String := ["FR 5200 Taxe sur les émissions de CO2 des véhicules de tourisme (malus) pass 10: barème from 1 March 2025 (service-public.gouv.fr, vérifié le 21 février 2026); L. 421-59, L. 421-67 Légifrance via the Internet Archive (2024-02-23) (grade B)", "FR 5200 Taxe fixe sur les certificats d'immatriculation pass 10: Légifrance via the Internet Archive (2025-01-24) (grade A)", "FR year-in-force re-cite (pass 12): malus CO2: the 2025 barème applies from 1 March 2025; January and February 2025 registrations fall under the 2024 barème (declared, not split; grade B kept)", "FR 5200 malus split at 1 March 2025 (kernel 2.6.0 regToDate / regFromDate): barème 2024 (loi 2023-1322 art. 97, Légifrance version of 15 July 2024) to 28 February, barème 2025 from 1 March (pass 14)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if true then ["6000 Other taxes recorded by the registry: not modelled (grade C: the registry's row (background, not a read text); not modelled)"] else [])
  ++ (if !(vehicleTaxUnknown "Taxe sur les émissions de CO2 des véhicules de tourisme (malus)" p10frVeh g).isEmpty then ["5200 Taxe sur les émissions de CO2 des véhicules de tourisme (malus): a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && !(p10frVeh.any (·.selects g.year v))) then ["5200 Taxe sur les émissions de CO2 des véhicules de tourisme (malus): a vehicle no rule reaches: vehicles first registered before 2025 and registered in France in 2025 (used imports: earlier barèmes, L. 421-60 décote), NEDC and non-EU-approved vehicles (L. 421-63, 421-64), vehicles other than cars (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && 0 ≤ v.value && 2 * p10frMalus.amount v.co2GKm > v.value) then ["5200 malus: the cap at 50 % of the price including taxes (L. 421-61 bis) is not applied (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && v.firstRegYear == 2025) then ["5200 malus: a car first registered in 2025 without its month is not charged (grade C: the barème changed on 1 March 2025); family, disability and E85 abatements (L. 421-65 ff., L. 421-68) are not applied"] else [])
  ++ (if !(vehicleTaxUnknown "Taxe fixe sur les certificats d'immatriculation" p10frFixe g).isEmpty then ["5200 Taxe fixe sur les certificats d'immatriculation: a vehicle lacks an attribute the rate needs (grade C)"] else [])
  ++ (if g.vehicles.any (fun v => v.newReg && !(p10frFixe.any (·.selects g.year v))) then ["5200 Taxe fixe sur les certificats d'immatriculation: a vehicle no rule reaches: none (every vehicle registered in the year) (grade C)"] else [])

  ++ masseUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p10frMalus.amount 112 == 0
#guard p10frMalus.amount 113 == 50
#guard p10frMalus.amount 130 == 540
#guard p10frMalus.amount 192 == 67467
#guard p10frMalus.amount 193 == 70000
#guard p10frMalus.amount 0 == 0
#guard (p10frVeh.filter (·.selects 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2022, newReg := true })).isEmpty
#guard (p10frFixe.head!).amount 2025 { kind := "car", firstRegYear := 2025 } == 11
#guard p14frMalus24.amount 117 == 0
#guard p14frMalus24.amount 118 == 50
#guard p14frMalus24.amount 150 == 2205
#guard p14frMalus24.amount 193 == 55023
#guard p14frMalus24.amount 194 == 60000
#guard (p10frVeh[1]!).amount 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2025, firstRegMonth := 4, newReg := true } == 3119
#guard (p10frVeh[2]!).amount 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2025, firstRegMonth := 2, newReg := true } == 2205
#guard (p10frVeh.filter (·.selects 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2025, firstRegMonth := 2, newReg := true })).length == 1
#guard (p10frVeh.filter (·.selects 2025 { kind := "car", co2GKm := 150, fuel := .petrol, firstRegYear := 2025, firstRegMonth := 3, newReg := true })).length == 1

-- 2025 fix guards (builder 5): taxe sur la masse (L. 421-75 barème 2024-2025)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard masseBareme25.amount 1599 == 0
#guard masseBareme25.amount 1600 == 10
#guard masseBareme25.amount 1800 == 2015
#guard masseBareme25.amount 2000 == 5525
#guard masseBareme25.amount 2100 == 8030
#guard masseBareme25h.amount 1699 == 0 && masseBareme25h.amount 1900 == 2015
#guard (masse25[0]!).amount 2025 { kind := "car", massKg := 1800, fuel := .diesel, firstRegYear := 2025, newReg := true } == 2015
#guard (masse25.filter (·.selects 2025 { kind := "car", massKg := 1800, fuel := .electric, firstRegYear := 2025, firstRegMonth := 2, newReg := true })).length == 1
#guard (masse25.filter (·.selects 2025 { kind := "car", massKg := 1800, fuel := .electric, firstRegYear := 2025, firstRegMonth := 3, newReg := true })).length == 1
#guard (masse25.filter (·.selects 2025 { kind := "car", massKg := 1800, fuel := .petrol, firstRegYear := 2024, newReg := true })).length == 0

end FrGlobal.Other

-- B1 statute tests: begin (expected tariffs are the printed barème, not the model output)
-- provenance: statute (CIBS art. L. 421-62, « Barème CO2, méthode dite WLTP, pour la période du 1er mars 2025 au 31 décembre 2025 »: « Inférieures à 113 » 0 €, then each gram from 113 to 192, « Supérieures à 192 » 70000 €; LEGIARTI000051214838, law/legi/cibs_L421-62_LEGIARTI000051214838.txt, quoted)
#guard ((List.range 82).map fun i => FrGlobal.Other.p10frMalus.amount (((112 + i : Nat)) : Int)) == [0, 50, 75, 100, 125, 150, 170, 190, 210, 230, 240, 260, 280, 310, 330, 360, 400, 450, 540, 650, 740, 818, 898, 983, 1074, 1172, 1276, 1386, 1504, 1629, 1761, 1901, 2049, 2205, 2370, 2544, 2726, 2918, 3119, 3331, 3552, 3784, 4026, 4279, 4543, 4818, 5105, 5404, 5715, 6126, 6637, 7248, 7959, 8770, 9681, 10692, 11803, 13014, 14325, 15736, 17247, 18858, 20569, 22380, 24291, 26302, 28413, 30624, 32935, 35346, 37857, 40468, 43179, 45990, 48901, 51912, 55023, 58134, 61245, 64356, 67467, 70000]
#guard FrGlobal.Other.p10frMalus.amount 0 == 0 && FrGlobal.Other.p10frMalus.amount 252 == 70000
-- provenance: statute (CIBS art. L. 421-62, « Barème CO2, méthode dite WLTP, pour la période du 1er janvier 2024 au 28 février 2025 »: « Inférieures à 118 » 0 €, then each gram from 118 to 193, « Supérieures à 193 » 60000 €; LEGIARTI000051214838, law/legi/cibs_L421-62_LEGIARTI000051214838.txt, quoted)
#guard ((List.range 78).map fun i => FrGlobal.Other.p14frMalus24.amount (((117 + i : Nat)) : Int)) == [0, 50, 75, 100, 125, 150, 170, 190, 210, 230, 240, 260, 280, 310, 330, 360, 400, 450, 540, 650, 740, 818, 898, 983, 1074, 1172, 1276, 1386, 1504, 1629, 1761, 1901, 2049, 2205, 2370, 2544, 2726, 2918, 3119, 3331, 3552, 3784, 4026, 4279, 4543, 4818, 5105, 5404, 5715, 6126, 6537, 7248, 7959, 8770, 9681, 10692, 11803, 13014, 14325, 15736, 17247, 18858, 20569, 22380, 24291, 26302, 28413, 30624, 32935, 35346, 37857, 40468, 43179, 45990, 48901, 51912, 55023, 60000]
#guard FrGlobal.Other.p14frMalus24.amount 0 == 0 && FrGlobal.Other.p14frMalus24.amount 253 == 60000
-- B1 statute tests: end

-- O2DOtherPins: exact-value tests (hand arithmetic from the rates quoted in the docstrings above; PASS 2026 48 060 €).
-- provenance: statute (CGI art. 1586 ter II b: 0,094 % × (CA - 500 000)/2 500 000, « arrondis au centième »; CA 1 750 000: 0,047 % -> 0,05 % = 5 bp)
#guard FrGlobal.Other.cvaeRateBp26 1750000 == 5
-- provenance: statute (CGI art. 1586 ter II c: 0,094 % + 0,169 % × 3 500 000/7 000 000 = 0,1785 % -> 0,18 %; CA 9 000 000: 0,094 + 0,169 × 6/7 = 0,2389 % -> 0,24 %)
#guard FrGlobal.Other.cvaeRateBp26 6500000 == 18
#guard FrGlobal.Other.cvaeRateBp26 9000000 == 24
-- provenance: statute (CGI art. 1586 ter II d: 0,263 % + 0,019 % × 20 000 000/40 000 000 = 0,2725 % -> 0,27 %)
#guard FrGlobal.Other.cvaeRateBp26 30000000 == 27
-- provenance: statute (CGI 1586 sexies I 7: VA capped at 80 % of CA 6 500 000 = 5 200 000; × 0,18 % = 9 360 €; CA ≥ 2 000 000: no 188 € dégrèvement)
#guard FrGlobal.Other.cvaeDue26 6500000 6000000 == 9360
-- provenance: statute (CGI 1586 sexies I 7: CA 9 000 000 > 7,6 M: VA cap 85 % = 7 650 000; × 0,24 % = 18 360 €)
#guard FrGlobal.Other.cvaeDue26 9000000 8000000 == 18360
-- provenance: statute (CGI 1586 ter: CA 2 500 000: rate 0,0752 % -> 0,08 %; VA cap 80 % = 2 000 000 × 0,08 % = 1 600 €; 1586 quater II dégrèvement only below 2 000 000)
#guard FrGlobal.Other.cvaeDue26 2500000 2200000 == 1600
-- provenance: statute (CGI 1586 quater II and 1586 septies: CA 1 000 000: rate 0,0188 % -> 0,02 %; 400 000 × 0,02 % = 80 - 188 < 63 -> 0; CA 1 900 000: rate 0,05264 % -> 0,05 %; cap 1 520 000 × 0,05 % = 760 - 188 = 572)
#guard FrGlobal.Other.cvaeDue26 1000000 400000 == 0
#guard FrGlobal.Other.cvaeDue26 1900000 1600000 == 572
-- provenance: statute (CSS D. 621-2 scale as quoted above, rate in millionths floored then applied: 15 000 €: 15 000 × 5 388/9 612 = 8 416 -> 126,24 -> 126; 40 000 €: 40 000 + 25 000 × 11 164/24 030 = 51 614 -> 2 064,56 -> 2 065; 120 000 €: 77 000 + 8 000 × 23 880/48 060 = 80 975 -> 9 717; 200 000 €: 144 180 × 8,5 % = 12 255 + 55 820 × 6,5 % = 3 628 -> 15 883)
#guard FrGlobal.Other.tiMaladie 15000 == 126
#guard FrGlobal.Other.tiMaladie 40000 == 2065
#guard FrGlobal.Other.tiMaladie 120000 == 9717
#guard FrGlobal.Other.tiMaladie 200000 == 15883
-- provenance: statute (CSS D. 613-1: 60 000 €: 31 000 × 7 134/14 418 = 15 338 millionths -> 920; from 140 % PASS 3,10 %: 80 000 € -> 2 480)
#guard FrGlobal.Other.tiFamille 60000 == 920
#guard FrGlobal.Other.tiFamille 80000 == 2480
-- provenance: statute (Urssaf 2026 artisans/commerçants rates as quoted: 40 000 €: maladie 2 065 + IJ 0,50 % 200 + retraite base 17,87 % 7 148 + compl. 8,10 % 3 240 + invalidité 1,30 % 520 + famille 0 + CFP 0,25 % PASS 120 = 13 293; CSG-CRDS 9,70 % = 3 880)
#guard FrGlobal.Other.tiOn 40000 == (13293, 3880)
-- provenance: statute (same, 200 000 €: maladie 15 883 + IJ 0,50 % of 5 PASS cap 200 000 = 1 000 + 17,87 % of PASS 8 588 + 0,72 % of 151 940 = 1 094 + 8,10 % of PASS 3 893 + 9,10 % of 144 180 = 13 120 + 1,30 % of PASS 625 + famille 3,10 % 6 200 + CFP 120 = 50 523; CSG-CRDS 19 400)
#guard FrGlobal.Other.tiOn 200000 == (50523, 19400)
-- provenance: statute (CnavPL 8,73 % within 1 PASS + 1,87 % within 5 PASS, minimum base 5 409 €: 100 000 €: 4 195,64 -> 4 196 + 1 870 = 6 066; 10 000 €: 873 + 187 = 1 060)
#guard FrGlobal.Other.plBaseCnavpl 100000 == 6066
#guard FrGlobal.Other.plBaseCnavpl 10000 == 1060
-- provenance: statute (Cipav 2026, 100 000 €: CnavPL 6 066 + 11 % × 48 060 = 5 287 + 21 % × 51 940 = 10 907 + invalidité 0,50 % × 88 911 = 445 -> 22 705)
#guard FrGlobal.Other.plFund "cipav" false 100000 == 22705
-- provenance: statute (CARMF 2026, 100 000 €: CnavPL 6 066 + 11,80 % 11 800 + ID 434 + 0,40 % 400 + ASV secteur 1 1 917 + 1,3333 % 1 333 = 21 950; secteur 2 ASV 5 751 + 4 % 4 000 -> 28 451)
#guard FrGlobal.Other.plFund "carmf" false 100000 == 21950
#guard FrGlobal.Other.plFund "carmf" true 100000 == 28451
-- provenance: statute (CARPIMKO 2026, 100 000 €: CnavPL 6 066 + 8,70 % 8 700 + ID 1 022 + ASV 224 = 16 012)
#guard FrGlobal.Other.plFund "carpimko" false 100000 == 16012
-- provenance: statute (CARCDSF 2026, 100 000 €: CnavPL 6 066 + 3 211 + 11,35 % × 68 761 = 7 804 + PCV 1 664 + 0,725 % 725 + 1 235 = 20 705)
#guard FrGlobal.Other.plFund "carcdsf" false 100000 == 20705
-- provenance: statute (CNBF 2026, 100 000 €: 1 988 + 3,20 % 3 200 + 13 × 100 000/574 = 2 264 + class 1: 7 % × 42 507 = 2 975 + 10,40 % × 42 507 = 4 421 + 12,20 % × 14 986 = 1 828 + ID 170 = 16 846)
#guard FrGlobal.Other.plFund "cnbf" false 100000 == 16846
