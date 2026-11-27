import R4Common
import TaxKernel.Global2

/-! # SN 2025: Other (P3-P7; generated from specs/pkgs/sn.json)

Contribution économique locale (all communes of Senegal, CGI art. 339): the premises charge is separate from the value-added charge. `snCelPreviousYearTurnover` is statutory turnover for the preceding exercise; `snCelPreviousYearValueAdded` is that exercise's art. 336 value added. Unqualified current amounts do not establish either prior base. `snCelVaRegime` defaults to an ordinary taxable business; `simplified` is the régime du réel simplifié, `exempt` includes decentralised financial systems. Other regimes, including telecoms and jointly exploited hydrocarbons, require a separate assessment. `snCelLiableOnJanuary1` and `snCelFormationYear` state arts. 335 and 338 eligibility. `snCelReducedMinimum` means the principal activity qualifies under arrêté n° 011492, arts. 2–3.

Taxe spéciale sur les voitures particulières des personnes morales (annual, by fiscal horsepower; companies only) (CGI 2025 (CGI annoté, janvier 2025), art. 550-554 (l. 13683-13800). Liability: the company or public establishment that held, used or maintained the car (art. 552)): art. 551: 'véhicule d'une puissance fiscale inférieure ou égale à 4 CV : 50.000 FCFA par an ; comprise entre 5 et 11 CV : 100.000 FCFA par an ; supérieure à 11 CV : 200.000 FCFA par an'. Worked case (hand): a company with cars of 4, 9 and 12 CV -> 50 000 + 100 000 + 200 000 = 350 000. Households' cars are outside this tax (nil tariff here).

Droit de timbre on the registration certificate (carte grise) of a motor vehicle (2 000 F per fiscal horsepower) (CGI 2025 (CGI annoté, janvier 2025), art. 524 (Loi n° 2015-06 du 23 mars 2015), l. 13227-13235: 'Sont soumis à un droit de timbre de 2 000 francs : par cheval vapeur, les récépissés de déclaration de mise en circulation de véhicules automobiles ...'; public transport vehicles 1 000 F per CV): Worked case (hand): a car of 8 CV registered in 2025 -> 8 x 2 000 = 16 000 F; a car registered in 2019: nothing in 2025. Senegal has no annual vignette on private cars in the CGI 2025 (full-text search: 'vignette' occurs only for the patente); the 10 % taxe sur les véhicules de tourisme of 13 CV and more (art. 439-440) is an indirect tax on the supply or import (excise side), not modelled here. -/

namespace SnGlobal
open TaxKernel TaxKernel.Global

private def celName := "Contribution économique locale (CEL: rental value of premises + value added; replaced the patente in 2019)"

private def celAmount? (company : Lean.Json) (key : String) : Option Int :=
  match company.getObjVal? key with
  | .ok (.num number) => some (numToInt number)
  | _ => none

private def celTurnover (company : Lean.Json) : Option Int :=
  (celAmount? company "snCelPreviousYearTurnover").filter (fun amount => decide (0 ≤ amount))

private def celValueAdded (company : Lean.Json) : Option Int :=
  celAmount? company "snCelPreviousYearValueAdded"

private def celRegime (company : Lean.Json) : String :=
  if !boolField company "snCelLiableOnJanuary1" true || boolField company "snCelFormationYear" then "exempt"
  else strField company "snCelVaRegime" "ordinary"

def cel : Family :=
  { name := "5200 " ++ celName, covers := [.useOfGoods], run := fun _ input _ =>
      if input.entity != .company then [] else
      let company := R4.companyJson input
      let regime := celRegime company
      -- CGI arts. 335–338: « exercice précédent »; cap « 70 % »; minimum « 0,15% » or « 0,075% ».
      let turnover := if regime == "ordinary" || regime == "simplified" then (celTurnover company).getD 0 else 0
      let valueAdded := if regime == "ordinary" then (celValueAdded company).getD 0 else 0
      let minimumRate := if boolField company "snCelReducedMinimum" then 750 else 1500
      let licence : R4.Licence := { rentPpm := 150000, ownedPpm := 200000, vaPpm := 10000, vaCapPpm := 700000, vaMinPpm := minimumRate }
      ((licence.parts turnover (intField company "premisesRentalValue") (boolField company "premisesOwned") valueAdded).filter
        (·.2.2 != 0)).map fun (event, base, amount) =>
          flatCharge .useOfGoods celName amount (event := event) (base := base) (level := .local)
            (statute := "CGI arts. 329–330 (premises); 335–338 (preceding exercise, value-added cap and minimum); arrêté n° 011492 du 24 mai 2018, arts. 2–3") }

def celNotes (input : CanonGlobal) : List String :=
  if input.entity != .company then [] else
  let company := R4.companyJson input
  let regime := celRegime company
  if regime == "exempt" then []
  else if !(regime == "ordinary" || regime == "simplified") then
    ["5200 CEL (CGI art. 337): special sector contribution not assessed by the ordinary value-added rule."]
  else match celTurnover company with
    | none => ["5200 CEL (CGI arts. 335–337): preceding-exercise statutory turnover not given; value-added charge not assessed. Premises are assessed separately."]
    | some turnover => if turnover > 0 && regime == "ordinary" && (celValueAdded company).isNone then
        ["5200 CEL (CGI arts. 336–337): preceding-exercise statutory value added not given; only the turnover minimum is included."] else []

def celT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 3000000000, profit := 360000000, payroll := 240000000 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 60000000, \"premisesOwned\": false, \"snCelPreviousYearTurnover\": 3000000000, \"snCelPreviousYearValueAdded\": 600000000}}").toOption.getD Lean.Json.null }
#guard ((cel.run [] celT0 []).map (·.due)) == [9000000, 6000000]
def celT1 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 12000000000, profit := -180000000, payroll := 900000000 }, raw := (Lean.Json.parse "{\"company\": {\"premisesRentalValue\": 240000000, \"premisesOwned\": true, \"snCelPreviousYearTurnover\": 12000000000, \"snCelPreviousYearValueAdded\": 720000000}}").toOption.getD Lean.Json.null }
#guard ((cel.run [] celT1 []).map (·.due)) == [48000000, 18000000]
def celT2 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 1000000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"snCelPreviousYearTurnover\": 1000000000, \"snCelPreviousYearValueAdded\": 900000000}}").toOption.getD Lean.Json.null }
#guard ((cel.run [] celT2 []).map (·.due)) == [7000000]

def tsvpm : Family :=
  R4.vehicleFamily "Taxe spéciale sur les voitures particulières des personnes morales (annual, by fiscal horsepower; companies only)" { bands := [], top := 0 } (some { bands := [(4, 50000), (11, 100000)], top := 200000 }) "CGI 2025 (CGI annoté, janvier 2025), art. 550-554 (l. 13683-13800). Liability: the company or public establishment that held, used or maintained the car (art. 552)"

def tsvpmT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, raw := (Lean.Json.parse "{\"company\": {\"vehicles\": [{\"fiscalHp\": 4}, {\"fiscalHp\": 9}, {\"fiscalHp\": 12}]}}").toOption.getD Lean.Json.null }
#guard ((tsvpm.run [] tsvpmT0 []).map (·.due)) == [50000, 100000, 200000]
def tsvpmT1 : CanonGlobal := { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\": [{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 9}]}").toOption.getD Lean.Json.null }
#guard ((tsvpm.run [] tsvpmT1 []).map (·.due)) == [0]


def timbreCarteGriseTaxes : List VehicleTax := [{ name := "Droit de timbre sur le récépissé de mise en circulation (carte grise)", occasion := .registration, kinds := ["car"], parts := [(.fiscalHp, QtyTable.perUnit 2000 1)], statute := "CGI art. 524 (Loi 2015-06): 2 000 F per cheval vapeur on the récépissé de déclaration de mise en circulation" }]

def timbreCarteGrise : Family :=
  vehicleTaxFamily "Droit de timbre on the registration certificate (carte grise) of a motor vehicle (2 000 F per fiscal horsepower)" timbreCarteGriseTaxes

def timbreCarteGriseT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t0\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t0\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 6000000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 12000000, \"fiscalHp\": 8, \"fuel\": \"petrol\", \"registeredThisYear\": true}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((timbreCarteGrise.run [] timbreCarteGriseT0 []).map (·.due)) == [16000]
def timbreCarteGriseT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"t1\", \"schema\": \"global/2.0\", \"household\": {\"id\": \"t1\", \"year\": 2025, \"adults\": [{\"age\": 40, \"wages\": 6000000}]}, \"assets\": [{\"kind\": \"vehicle\", \"value\": 6000000, \"fiscalHp\": 8, \"fuel\": \"petrol\", \"firstRegYear\": 2019, \"registeredThisYear\": false}]}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
#guard ((timbreCarteGrise.run [] timbreCarteGriseT1 []).map (·.due)) == []

def otherNotes (g : CanonGlobal) : List String :=
  celNotes g ++ vehicleTaxUnknown "Droit de timbre on the registration certificate (carte grise) of a motor vehicle (2 000 F per fiscal horsepower)" timbreCarteGriseTaxes g

end SnGlobal
