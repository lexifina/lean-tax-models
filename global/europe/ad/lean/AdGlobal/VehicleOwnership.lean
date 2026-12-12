import AdGlobal.PensionSocial
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National vehicle ownership tax,2025/2026. Llei5April1994 arts1-6, art5 replaced
by Llei18/2019DF6. Cars/vans: "Fins a120 ...24,00", "De121 a160 ...48,00",
"De161 a200 ...96,00", "Més de200 ...192,00" euros by registered CO2 g/km.
Only absent CO2 permits registered fiscal horsepower. Exact original table, version
dates, hashes and conditions: owners/AD/VEHICLE_REVIEW.md. No engine-derived horsepower.
Full-year registered ownership only; first acquisitions/partial periods remain explicit.
Rates stored in cents, converted once per vehicle to the whole-euro interface. -/
namespace AdGlobal.VehicleOwnership
open Lean TaxKernel TaxKernel.Global

def status (j : Json) : String := TaxKernel.K.«adVehicleStatus».str j "ordinary"
def excluded (j : Json) : Bool :=
  ["outsideRegister", "museum", "collectionPlate", "disabledOwnerDriver", "diplomatic"].contains (status j)

def fullYear (g : CanonGlobal) (v : Vehicle) (j : Json) : Bool :=
  !v.newReg && v.firstRegYear <= g.year && TaxKernel.K.«months».int j 12 == 12 &&
  (v.heldFrom == "" || v.heldFrom == s!"{g.year}-01-01") &&
  (v.heldTo == "" || v.heldTo == s!"{g.year}-12-31")

/-- Compare exact JSON horsepower to statutory bounds; do not round12.1 down to12. -/
def hpCents (j : Json) (van : Bool) : Option Int :=
  match j.getObjVal? TaxKernel.K.«fiscalHp».name with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa <= 0 then none else
    if van then some (if n.mantissa < 10*d then 3650 else if n.mantissa <= 20*d then 6350
      else if n.mantissa <= 25*d then 9750 else 12550)
    else some (if n.mantissa < 8*d then 5200 else if n.mantissa <= 12*d then 7500
      else if n.mantissa <= 16*d then 10100 else 16950)
  | _ => none

def carVanCents (v : Vehicle) (j : Json) : Option Int :=
  if !(v.kind == "car" || v.kind == "van") then none else
  match j.getObjVal? TaxKernel.K.«co2GKm».name with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa < 0 then hpCents j (v.kind == "van") else
    if n.mantissa % d != 0 then none else
    let x := n.mantissa / d
    some (if x <= 120 then 2400 else if x <= 160 then 4800 else if x <= 200 then 9600 else 19200)
  | .error _ => hpCents j (v.kind == "van")
  | _ => none

/-- National article5, Llei18/2019DF6, both2025/2026. Exact raw attributes,
not rounded canonical approximations. Source/conditions: VEHICLE_CLASSES_REVIEW.md. -/
def positiveAttribute (j : Json) (key : String) : Option (Int × Int) :=
  match j.getObjVal? key with
  | .ok (.num n) => if n.mantissa > 0 then some (n.mantissa, (10 : Int) ^ n.exponent) else none
  | _ => none

def emissionClass (j : Json) : Option Int :=
  match j.getObjVal? TaxKernel.K.«euroClass».name with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa >= 0 && n.mantissa % d == 0 then some (n.mantissa / d) else none
  | .ok (.str s) =>
    let k := (((s.toLower.replace "euro" "").replace " " "").replace "-" "").replace "_" ""
    if ["0", "1", "2", "3", "4", "5", "6", "7", "5a", "5b", "6b", "6c", "6dtemp", "6d", "6discfcm", "6e", "6ebis", "6ebisfcm"].contains k
    then some (euroClassOf s) else none
  | _ => none

def agriculturalTrailer (v : Vehicle) (j : Json) : Bool :=
  v.kind == "trailer" && status j == "agriculturalTrailer"

def knownClass (v : Vehicle) : Bool :=
  ["car", "van", "truck", "bus", "motorcycle", "moped", "snowmobile", "tractor", "trailer", "special"].contains v.kind

def additionalCents (v : Vehicle) (j : Json) : Option Int :=
  if v.kind == "truck" || v.kind == "bus" then
    -- "Motor euro6 i posteriors, o de mobilitat electrica, o de pila de combustible":24.
    -- Hydrogen combustion alone does not establish a fuel cell.
    if v.fuel == .electric || TaxKernel.K.«fuel».str j == "fuelCell" then some 2400 else
    (emissionClass j).map fun x => if x >= 6 then 2400 else if x == 5 then 4800 else if x == 4 then 9600 else 19200
  else if v.kind == "snowmobile" then some 7500
  else if v.kind == "tractor" then
    (positiveAttribute j "fiscalHp").map fun (n,d) => if n <= 16*d then 1650 else 1900
  else if v.kind == "trailer" then
    (positiveAttribute j "massKg").map fun (n,d) => if n <= 750*d then 1200 else if n <= 3500*d then 2800 else 7400
  else if v.kind == "special" then hpCents j true
  else if v.kind == "motorcycle" || v.kind == "moped" then
    if v.fuel == .electric then some 1550 else
    let key := match j.getObjVal? TaxKernel.K.«engineCcm».name with | .error _ => "engineCc" | _ => "engineCcm"
    (positiveAttribute j key).bind fun (n,d) =>
      -- Original table overlaps exactly80/250cc; leave these values unresolved.
      if n == 80*d || n == 250*d then none else
      some (if n < 80*d then 1550 else if n < 250*d then 1900 else if n <= 500*d then 3500 else 5400)
  else none

def rateCents (v : Vehicle) (j : Json) : Option Int :=
  if v.kind == "car" || v.kind == "van" then carVanCents v j else additionalCents v j

def charges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  (vehicleRecords g).filterMap fun (v,j,_) =>
    if excluded j || agriculturalTrailer v j || status j != "ordinary" || !fullYear g v j then none else
    (rateCents v j).map fun cents =>
      charge .useOfGoods "Taxa sobre la tinença de vehicles" 1 id (fun _ => divR .halfUp cents 100)
        (event := v.source) (statute := if v.kind == "car" || v.kind == "van" then s!"Llei5abril1994arts1/4/5; Llei18/2019DF6; national{g.year}, full-year car/van, annual tariff{cents}EURcents"
          else s!"Llei5abril1994arts1-6; Llei18/2019DF6; national{g.year}, full-year registered{v.kind}, annual tariff{cents}EURcents; VEHICLE_CLASSES_REVIEW")

def unsupported (g : CanonGlobal) : List String :=
  (vehicleRecords g).flatMap fun (v,j,_) =>
    if excluded j || agriculturalTrailer v j then [] else
    if status j != "ordinary" then [s!"5200 vehicle ownership: {v.source}: unknown declared status; no charge"] else
    if !fullYear g v j then [s!"5200 vehicle ownership: {v.source}: first acquisition or partial ownership period under art6 is not computed"] else
    if !knownClass v then [s!"5200 vehicle ownership: {v.source}: vehicle class {v.kind} is not computed"] else
    if (rateCents v j).isNone then
      if v.kind == "car" || v.kind == "van" then [s!"5200 vehicle ownership: {v.source}: registered integral CO2 or, if absent, positive fiscal horsepower required; no charge"]
      else [s!"5200 vehicle ownership: {v.source}: registered emission class, engine capacity, fiscal horsepower or authorised maximum mass missing/malformed; non-electric motorcycle exact80/250cc tariff overlaps unresolved; no charge"] else []

def family : Family :=
  { name := "5200 annual registered vehicle ownership", covers := [.useOfGoods], run := fun _ g _ => charges g }

def oldNote : String := "5200 Taxes on use of goods (motor vehicle taxes): not modelled (grade C: not read in the P7 pass)"
def model (m : GlobalModel) : GlobalModel :=
  let extended := { m with families := m.families ++ [family] }
  { extended with unsupported := fun args g => (m.unsupported args g).filter (· != oldNote) ++ unsupported g }
def dated (d : DatedModel) : DatedModel := { base := model d.base, years := d.years.map model }
end AdGlobal.VehicleOwnership
