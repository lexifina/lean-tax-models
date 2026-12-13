import BiGlobal.ExciseValues

/-!
Burundi national annual environmental levy on household vehicles, calendar2026.
Held official laws, hashes, French quotations and conditions: owners/BI/VEHICLE_LAW.md.
Loi1/09du31December2025 arts109/252; Loi1/10du30June2026 arts114/277.
Handwritten country extension. Uses the existing vehicle facts, with no new selector.
-/
namespace BiGlobal.VehicleAnnual
open TaxKernel TaxKernel.Global

def supportedKind (v : Vehicle) : Bool :=
  ([.car, .motorcycle, .tricycle, .quadricycle] : List TaxKernel.Global.VehicleKind).contains v.kind

def fullYear (g : CanonGlobal) (v : Vehicle) : Bool :=
  v.months == 12 && !v.newReg && (v.firstRegYear == 0 || v.firstRegYear < g.year) &&
    match v.heldSpan g.year with
    | .ok (a, b) => a == 0 && b == (daysInYear g.year : Int) - 1
    | .error _ => false

def annualDue (g : CanonGlobal) (v : Vehicle) : Option Int :=
  if g.year != 2026 || g.entity != .household || !supportedKind v || v.seats > 12 then none else
  -- « ... ainsi que les véhicules électriques ne sont pas concernés ... ».
  if v.fuel == .electric then some 0 else
  if !(v.fuel == .petrol || v.fuel == .diesel) || !fullYear g v then none else
  if v.kind == .motorcycle then
    -- « les motocyclettes : dix mille francs ... (10 000 BIF) ».
    some 10000
  else if v.kind == .tricycle || v.kind == .quadricycle then
    -- « les tricycles et ... quadricycles à moteurs : vingt mille ... (20 000 BIF) ».
    some 20000
  else if v.massKg <= 0 then none else
    -- « d'un poids ... inférieur ou égal à1400kg ... (50 000 BIF) »;
    -- « de1401kg à2500kg ... (100 000 BIF) »; « de2501kg à3500kg ... (500 000 BIF) »;
    -- « de3501kg à9000kg ... (1 000 000 BIF) »; « de9001kg et plus ... (1 500 000 BIF) ».
    some (if v.massKg <= 1400 then 50000 else if v.massKg <= 2500 then 100000
      else if v.massKg <= 3500 then 500000 else if v.massKg <= 9000 then 1000000 else 1500000)

/-- Whole-number vehicle attributes must not be rounded or defaulted into another class. -/
def integerAtLeast (minimum : Int) (j : Lean.Json) : Bool :=
  match j with
  | .num n =>
    let den : Int := (10 : Int) ^ n.exponent
    n.mantissa % den == 0 && n.mantissa >= minimum * den
  | _ => false

/-- Check only facts used by the supported class; electric exemption needs no holding period. -/
def rawFactsSupported (v : Vehicle) (j : Lean.Json) : Bool :=
  let field := ExciseValues.optionalFactType j
  field "vehicleKind" (fun x => match x with | .str _ => true | _ => false) &&
    field "fuel" (fun x => match x with | .str _ => true | _ => false) &&
    field "seats" (integerAtLeast (-1)) &&
    (v.fuel == .electric ||
      (field "registeredThisYear" (fun x => match x with | .bool _ => true | _ => false) &&
       field "months" (fun x => match x with
         | .num n => n.mantissa == 12 * (10 : Int) ^ n.exponent
         | _ => false) &&
       field "firstRegYear" (integerAtLeast 0) &&
       field "heldFrom" (fun x => match x with | .str _ => true | _ => false) &&
       field "heldTo" (fun x => match x with | .str _ => true | _ => false) &&
       (v.kind != .car || field "massKg" (integerAtLeast 0))))

def validatedDue (g : CanonGlobal) (v : Vehicle) (j : Lean.Json) : Option Int :=
  if rawFactsSupported v j then annualDue g v else none

def statute : String :=
  "Loi1/09du31December2025 arts109/252, effective1January2026; Loi1/10du30June2026 arts114/277, effective1July2026: same annual environmental levy and electric exemption; household vehicles held the full year; owners/BI/VEHICLE_LAW.md"

def family : Family :=
  { name := "5200 Redevance annuelle environnementale des véhicules", covers := [.useOfGoods],
    run := fun _ g _ => (vehicleRecords g).zipIdx |>.flatMap fun ((v, j, _), k) =>
      match validatedDue g v j with
      | none => []
      | some due => [charge .useOfGoods "Redevance annuelle environnementale des véhicules" 1 id (fun _ => due)
          (event := s!"vehicle {k + 1} ({v.source})") (statute := statute)] }

def notes (g : CanonGlobal) : List String :=
  (vehicleRecords g).flatMap fun (v, j, _) =>
    if (validatedDue g v j).isSome then [] else
      [if g.year != 2026 then
        s!"Vehicle annual environmental levy: {v.source}: {g.year} historical rule not established; not computed"
       else
        s!"Vehicle annual environmental levy: {v.source}: owner class, vehicle class/fuel/weight, public-transport status or acquisition/proration period outside the supported full-year household scope; not computed"]

def model2025 : GlobalModel :=
  { ExciseValues.model2025 with
    unsupported := fun a g => ExciseValues.model2025.unsupported a g ++ notes g }

def model2026 : GlobalModel :=
  let m := ExciseValues.model2025.forYear ExciseValues.plan2026
  { m with
    families := m.families ++ [family],
    unsupported := fun a g => m.unsupported a g ++ notes g }

def dated : DatedModel := { base := model2025, years := [model2026] }

/- LF 2026/2027 art. 114: « Les tricycles et les quadricycles à moteurs : vingt mille francs burundais (20 000 BIF) »;
a car of 1 234 kg with 12 seats: 50 000; more than twelve seats: « appliquée forfaitairement à tous les véhicules de transport
en commun de plus de douze (12) places » (flat 100 000, not modelled: none); part year: « calculée suivant le prorata »
(not modelled: none). -/
-- provenance: statute (law/lf2026_27_ocr.txt art. 114)
#guard annualDue { (default : CanonGlobal) with year := 2026 } { (default : Vehicle) with kind := .tricycle, fuel := .petrol, months := 12 } == some 20000
#guard annualDue { (default : CanonGlobal) with year := 2026 } { (default : Vehicle) with kind := .car, fuel := .petrol, months := 12, massKg := 1234, seats := 12 } == some 50000
#guard annualDue { (default : CanonGlobal) with year := 2026 } { (default : Vehicle) with kind := .car, fuel := .petrol, months := 12, massKg := 1234, seats := 13 } == none
#guard annualDue { (default : CanonGlobal) with year := 2026 } { (default : Vehicle) with kind := .car, fuel := .petrol, months := 11, massKg := 1234 } == none

end BiGlobal.VehicleAnnual
