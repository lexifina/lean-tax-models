import R4Common
import MlGlobal.MineProfit

/-! # ML 2025: Other (P3-P7; generated from specs/pkgs/ml.json)

Contribution des patentes (traders, tableau A exceptional class, Bamako: fixed duty by turnover + 10 % of rental value) (CGI art. 144 and 144-A tableau A (L.F. 2014, L.F. 2015, L.F.R. 2017; DGI online consolidation of 2017, later finance laws not held)): art. 144-A tableau A, exceptional class, trader with turnover excluding tax of at least 1 bn: 1 000 000 F (1st zone, district of Bamako); 600 M to 1 bn: 800 000 F; 300 to 600 M: 600 000 F; art. 144: proportional duty 10 % of the rental value, never below a quarter of the fixed duty.

Taxe sur les véhicules automobiles (vignette, cars by fiscal horsepower) (CGI art. 166, 170 1) (L.F. 2013; DGI consolidation of 2017, later finance laws not held)): art. 170: automobiles 2-6 CV 7 000 F, 7-9 CV 13 000, 10-14 CV 32 000, 15-19 CV 50 000, from 20 CV 75 000. -/

namespace MlGlobal
open TaxKernel TaxKernel.Global

def patenteSchedule : R4.Licence := { tiers := [{ ceil := 599999999, ppm := 0, floor := 600000, cap := (600000), add := (0) }, { ceil := 999999999, ppm := 0, floor := 800000, cap := (800000), add := (0) }], top := { ceil := 0, ppm := 0, floor := 1000000, cap := (1000000), add := (0) }, fromTurnover := (300000000), rentPpm := (100000), propMinDen := (4) }

def patenteScope (input : CanonGlobal) : Option String :=
  if input.entity != .company || input.company.turnover <= 0 then none else
  let firm := R4.companyJson input
  let sector := (strField firm "sector").trimAscii.toString.toLower
  let locations := (["municipality", "city", "region"].map (fun key =>
    (strField firm key).trimAscii.toString.toLower)).filter (· != "")
  let ordinaryTrader := ["retail", "retailer", "wholesale", "wholesaler", "semi-wholesale", "semi-wholesaler"].contains sector
  let bamako := !locations.isEmpty && locations.all (fun place => ["bamako", "district de bamako", "district of bamako"].contains place)
  if input.company.turnover < patenteSchedule.fromTurnover then
    if ordinaryTrader && bamako then some "CGI art. 144-A: lower professional licence classes are not computed" else none
  else if !ordinaryTrader || !bamako then
    some "CGI art. 144-A: ordinary trader schedule for the District of Bamako does not determine this establishment's licence; occupation and place are required"
  else none

def patente : Family :=
  let reference := R4.licenceFamily .useOfGoods "Contribution des patentes (traders, tableau A exceptional class, Bamako: fixed duty by turnover + 10 % of rental value)" patenteSchedule "CGI art. 144 and 144-A tableau A (L.F. 2014, L.F. 2015, L.F.R. 2017; DGI online consolidation of 2017, later finance laws not held)"
  { reference with run := fun args input pit =>
      if (patenteScope input).isSome then [] else reference.run args input pit }

def patenteT0 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 3000000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"sector\": \"retail\", \"municipality\": \"Bamako\", \"premisesRentalValue\": 60000000, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
#guard ((patente.run [] patenteT0 []).map (·.due)) == [1000000, 6000000]
def patenteT1 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 400000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"sector\": \"retail\", \"municipality\": \"Bamako\", \"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
#guard ((patente.run [] patenteT1 []).map (·.due)) == [600000, 150000]
def patenteT2 : CanonGlobal := { id := "c", entity := .company, household := { id := "c" }, company := { turnover := 200000000, profit := 0, payroll := 0 }, raw := (Lean.Json.parse "{\"company\": {\"sector\": \"retail\", \"municipality\": \"Bamako\", \"premisesRentalValue\": 0, \"premisesOwned\": false}}").toOption.getD Lean.Json.null }
#guard ((patente.run [] patenteT2 []).map (·.due)) == []

def vignetteRows (input : CanonGlobal) : List Lean.Json :=
  if input.entity == .company then R4.arrOf (R4.companyJson input) "vehicles" else
    (R4.arrOf input.raw "assets").filter (fun row => strField row "kind" == "vehicle")

def miningVehicleExempt (input : CanonGlobal) (row : Lean.Json) : Except String Bool := do
  let some equipment := propVal row "miningEquipment" | return false
  let weight := strField equipment "kind"
  let use := strField equipment "use"
  if weight == "ordinary" || ["mixed", "unrelated"].contains use then return false
  let reasonHead := "Code minier arts. 53(f), 138(f), 218: "
  if input.entity != .company then throw (reasonHead ++ "title holding and vehicle use not established for this owner")
  let some permit := propVal (R4.companyJson input) "miningPermit" | throw (reasonHead ++ "vehicle owner's mining title not specified")
  let title := strField permit "kind"
  if title == "none" then return false
  if weight != "heavy" then throw (reasonHead ++ "heavy equipment classification not established")
  let vehicle := strField row "vehicleKind" (strField row "kind")
  if !["truck", "heavyEquipment"].contains vehicle then throw (reasonHead ++ "claimed heavy equipment class not supported")
  let some first := (propVal permit "heldFrom").bind MineProfit.dayKey? | throw (reasonHead ++ "invalid or missing holding start")
  let some last := (propVal permit "heldThrough").bind MineProfit.dayKey? | throw (reasonHead ++ "invalid or missing holding end")
  if first > last then throw (reasonHead ++ "reversed title holding dates")
  let year := ((propVal input.raw "year").bind fun value => value.getNat?.toOption).getD input.year
  let start := year * 10000 + 101
  let finish := year * 10000 + 1231
  if last < start || first > finish then return false
  if strField permit "governingCode" != "2023-040" || first < 20230901 then throw (reasonHead ++ "applicable title regime not established")
  if first > start || last < finish then throw (reasonHead ++ "partial-year title holding not computed")
  if !["research", "largeMine", "smallMine", "industrialQuarry"].contains title then throw (reasonHead ++ "title class not supported")
  if ["exclusiveProspecting", "exclusiveResearch", "exclusiveProspectingAndResearch"].contains use then return title == "research"
  if use == "exclusiveExtraction" then return title != "research"
  throw (reasonHead ++ "exclusive use on the stated title not established")

def vignetteScope (kind : String) (horsepower : Int) : Option String :=
  if !["car", "van", "bus", "truck"].contains kind then
    some "CGI art. 170: the automobile horsepower tariff does not determine the charge for this vehicle class"
  else if horsepower < 2 then
    some "CGI art. 170 (1): no automobile tariff determined without fiscal horsepower of at least 2 CV"
  else none

def vignetteAssessment (input : CanonGlobal) (row : Lean.Json) : Except String (Option Int) := do
  if ← miningVehicleExempt input row then return none
  let kind := strField row "vehicleKind" (if input.entity == .company then strField row "kind" "car" else "car")
  let horsepower := intField row "fiscalHp" (-1)
  if let some reason := vignetteScope kind horsepower then throw reason
  return some horsepower

def vignetteCharges (input : CanonGlobal) : List Charge :=
  let rates : R4.VehTariff := { bands := [(6, 7000), (9, 13000), (14, 32000), (19, 50000)], top := 75000 }
  (vignetteRows input).zipIdx.filterMap fun (row, index) =>
    match vignetteAssessment input row with
    | .ok (some horsepower) => some (flatCharge .useOfGoods "Taxe sur les véhicules automobiles (vignette, cars by fiscal horsepower)" (rates.amount horsepower) (event := s!"vehicle {index + 1} ({horsepower} CV)")
        (level := .central) (bearer := .entity) (statute := "CGI art. 166, 170 1) (L.F. 2013; DGI consolidation of 2017, later finance laws not held)") (base := horsepower))
    | _ => none

def vignetteNotes (input : CanonGlobal) : List String :=
  ((vignetteRows input).filterMap fun row => match vignetteAssessment input row with
    | .error reason => some reason
    | .ok _ => none).eraseDups

def tva : Family :=
  { name := "5200 " ++ "Taxe sur les véhicules automobiles (vignette, cars by fiscal horsepower)", covers := [.useOfGoods], run := fun _ input _ => vignetteCharges input }

def tvaT0 : CanonGlobal := { id := "h", household := { id := "h" }, raw := (Lean.Json.parse "{\"assets\": [{\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 9}, {\"kind\": \"vehicle\", \"value\": 1, \"fiscalHp\": 12}]}").toOption.getD Lean.Json.null }
#guard ((tva.run [] tvaT0 []).map (·.due)) == [13000, 32000]

def otherNotes (g : CanonGlobal) : List String :=
  (patenteScope g).toList ++
  vignetteNotes g

end MlGlobal
