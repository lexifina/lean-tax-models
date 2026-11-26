import AdGlobal.PensionSocial

/-! National vehicle ownership tax,2025/2026. Llei5April1994 arts1-6, art5 replaced
by Llei18/2019DF6. Cars/vans: "Fins a120 ...24,00", "De121 a160 ...48,00",
"De161 a200 ...96,00", "Més de200 ...192,00" euros by registered CO2 g/km.
Only absent CO2 permits registered fiscal horsepower. Exact original table, version
dates, hashes and conditions: owners/AD/VEHICLE_REVIEW.md. No engine-derived horsepower.
Full-year registered ownership only; first acquisitions/partial periods remain explicit.
Rates stored in cents, converted once per vehicle to the whole-euro interface. -/
namespace AdGlobal.VehicleOwnership
open Lean TaxKernel TaxKernel.Global

def status (j : Json) : String := strField j "adVehicleStatus" "ordinary"
def excluded (j : Json) : Bool :=
  ["outsideRegister", "museum", "collectionPlate", "disabledOwnerDriver", "diplomatic"].contains (status j)

def fullYear (g : CanonGlobal) (v : Vehicle) (j : Json) : Bool :=
  !v.newReg && v.firstRegYear <= g.year && intField j "months" 12 == 12 &&
  (v.heldFrom == "" || v.heldFrom == s!"{g.year}-01-01") &&
  (v.heldTo == "" || v.heldTo == s!"{g.year}-12-31")

/-- Compare exact JSON horsepower to statutory bounds; do not round12.1 down to12. -/
def hpCents (j : Json) (van : Bool) : Option Int :=
  match j.getObjVal? "fiscalHp" with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa <= 0 then none else
    if van then some (if n.mantissa < 10*d then 3650 else if n.mantissa <= 20*d then 6350
      else if n.mantissa <= 25*d then 9750 else 12550)
    else some (if n.mantissa < 8*d then 5200 else if n.mantissa <= 12*d then 7500
      else if n.mantissa <= 16*d then 10100 else 16950)
  | _ => none

def rateCents (v : Vehicle) (j : Json) : Option Int :=
  if !(v.kind == "car" || v.kind == "van") then none else
  match j.getObjVal? "co2GKm" with
  | .ok (.num n) =>
    let d : Int := (10 : Int) ^ n.exponent
    if n.mantissa < 0 then hpCents j (v.kind == "van") else
    if n.mantissa % d != 0 then none else
    let x := n.mantissa / d
    some (if x <= 120 then 2400 else if x <= 160 then 4800 else if x <= 200 then 9600 else 19200)
  | .error _ => hpCents j (v.kind == "van")
  | _ => none

def charges (g : CanonGlobal) : List Charge :=
  if !(g.year == 2025 || g.year == 2026) then [] else
  (vehicleRecords g).filterMap fun (v,j,_) =>
    if excluded j || status j != "ordinary" || !fullYear g v j then none else
    (rateCents v j).map fun cents =>
      charge .useOfGoods "Taxa sobre la tinença de vehicles" 1 id (fun _ => divR .halfUp cents 100)
        (event := v.source) (statute := s!"Llei5abril1994arts1/4/5; Llei18/2019DF6; national{g.year}, full-year car/van, annual tariff{cents}EURcents")

def unsupported (g : CanonGlobal) : List String :=
  (vehicleRecords g).flatMap fun (v,j,_) =>
    if excluded j then [] else
    if status j != "ordinary" then [s!"5200 vehicle ownership: {v.source}: unknown declared status; no charge"] else
    if !fullYear g v j then [s!"5200 vehicle ownership: {v.source}: first acquisition or partial ownership period under art6 is not computed"] else
    if !(v.kind == "car" || v.kind == "van") then [s!"5200 vehicle ownership: {v.source}: vehicle class {v.kind} is not computed"] else
    if (rateCents v j).isNone then [s!"5200 vehicle ownership: {v.source}: registered integral CO2 or, if absent, positive fiscal horsepower required; no charge"] else []

def family : Family :=
  { name := "5200 annual car and van ownership", covers := [.useOfGoods], run := fun _ g _ => charges g }

def oldNote : String := "5200 Taxes on use of goods (motor vehicle taxes): not modelled (incomplete: not read)"
def model (m : GlobalModel) : GlobalModel :=
  let extended := { m with families := m.families ++ [family] }
  { extended with unsupported := fun args g => (m.unsupported args g).filter (· != oldNote) ++ unsupported g }
def dated (d : DatedModel) : DatedModel := { base := model d.base, years := d.years.map model }
end AdGlobal.VehicleOwnership
