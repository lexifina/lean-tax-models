import TaxKernel.Global2.MultiYear
import TaxKernel.Global2.Vehicle
import BdTax.Basic
import TaxKernel.Keys

/-!
# Bangladesh: annual assessed environmental motor-car surcharge

FO2025 s136(5), Schedule2 Part3 (Gazette2June2025 pp5960–5961), and
FA2026 s160(5), Schedule2 Part3 (Gazette30June2026 pp20430–20431).
FA2026 covers AY2026–27 through2030–31, including both income-year keys.
Official URLs, held hashes, original text and condition mapping:
global/owners/BD/ENVIRONMENTAL_SURCHARGE_READING.md.
Uses declared own-name vehicle assets per individual. Registration collections,
prior payments/arrears and changes during the period are not calculated here.
-/

namespace BdGlobal.Environment
open TaxKernel TaxKernel.Global Lean

def title : String := "Environmental motor-car surcharge (annual assessment)"

/-- Part3 provisoছ: "বাস, মিনিবাস, কোস্টার, প্রাইম মুভার, ট্রাক, লরি,
ট্যাংক লরি, পিকআপ ভ্যান, হিউম্যান হলার, অটোরিকশা ও মোটর সাইকেল ব্যতীত".
Unknown vehicle classes are not treated as passenger cars. -/
def included? (j : Json) : Option Bool :=
  let kind := match j.getObjVal? TaxKernel.K.«vehicleKind».name with
    | .error _ => some "car"
    | .ok (.str s) => some s
    | _ => none
  match kind with
  | none => none
  | some k =>
    if ["bus", "minibus", "coaster", "primeMover", "truck", "lorry", "tankLorry",
        "pickup", "pickupVan", "humanHauler", "autorickshaw", "autoRickshaw", "motorcycle"].contains k
    then some false
    else if ["car", "suv", "jeep", "taxi", "sedan", "hatchback", "stationWagon", "limousine"].contains k
    then some true else none

def owner? (j : Json) : Option Nat :=
  match j.getObjVal? TaxKernel.K.«person».name with
  | .error _ => some 0
  | .ok p => BdTax.surchargeCarCount? p

def vehicles (g : CanonGlobal) : List Json :=
  g.assets.zipIdx.filterMap fun (a, i) =>
    if a.kind == .vehicle then some (assetJson g i) else none

/-- Exact decimal engine capacity. Missing, nonpositive and nonnumeric values
do not stand for a car in the smallest band. -/
def capacity? (j : Json) : Option JsonNumber :=
  let value := match j.getObjVal? TaxKernel.K.«engineCcm».name with
    | .ok v => v
    | .error _ => j.getObjValD TaxKernel.K.«engineCc».name
  match value with
  | .num n => if n.mantissa > 0 then some n else none
  | _ => none

/-- Part3 table, both keys; squarely inclusive upper endpoints:
"১৫০০ সিসি পর্যন্ত ... ২৫,০০০";
"১৫০০ ... ২০০০ সিসির অধিক নহে ... ৫০,০০০";
"২০০০ ... ২৫০০ সিসির অধিক নহে ... ৭৫,০০০";
"২৫০০ ... ৩০০০ সিসির অধিক নহে ... ১,৫০,০০০";
"৩০০০ ... ৩৫০০ সিসির অধিক নহে ... ২,০০,০০০";
"৩৫০০ সিসির অধিক ... ৩,৫০,০০০". -/
def tariff (cc : JsonNumber) : Int :=
  let d : Int := 10 ^ cc.exponent
  if cc.mantissa <= 1500 * d then 25000
  else if cc.mantissa <= 2000 * d then 50000
  else if cc.mantissa <= 2500 * d then 75000
  else if cc.mantissa <= 3000 * d then 150000
  else if cc.mantissa <= 3500 * d then 200000 else 350000

/-- The tariff is annual. No months/12 rule or registration cash balance is inferred. -/
def stablePeriod (g : CanonGlobal) (j : Json) : Bool :=
  let full := match j.getObjVal? TaxKernel.K.«months».name with
    | .error _ => true
    | .ok v => BdTax.surchargeCarCount? v == some 12
  let noNew := match j.getObjVal? TaxKernel.K.«registeredThisYear».name with
    | .error _ => true
    | .ok (.bool b) => !b
    | _ => false
  let prior := match j.getObjVal? TaxKernel.K.«firstRegYear».name with
    | .error _ => true
    | .ok v => match BdTax.surchargeCarCount? v with
      | some y => y == 0 || y < g.year
      | none => false
  full && noNew && prior &&
    ["heldFrom", "heldTo", "firstRegDate"].all (fun k => match j.getObjVal? k with
      | .error _ => true
      | .ok (.str s) => s.isEmpty
      | _ => false)

def declaredCars (g : CanonGlobal) (p : Nat) : Nat :=
  BdTax.surchargeCars g.household p

def assessed (g : CanonGlobal) (p : Nat) : Except String Int := do
  let vs := (vehicles g).filter (fun j => owner? j == some p)
  if vs.any (fun j => (included? j).isNone) then
    throw "vehicle class unresolved; individual assessment not computed"
  let cars := vs.filter (fun j => included? j == some true)
  if declaredCars g p > max cars.length 1 then
    throw "declared car count exceeds described qualifying vehicles; individual assessment not computed"
  if cars.any (fun j => !stablePeriod g j) then
    throw "registration date or ownership-period changes require separate assessment; not computed"
  if cars.length <= 1 then return 0
  let rates ← cars.mapM fun j => match capacity? j with
    | some cc => pure (tariff cc)
    | none => throw "positive cubic capacity required for every qualifying car; individual assessment not computed"
  -- Provisoক: "সর্বনিম্ন হারে ... উক্ত গাড়ি ব্যতীত অন্যান্য গাড়ির বিপরীতে".
  match rates with
  | [] => return 0
  | first :: rest => return sumInts rates - rest.foldl min first

def validOwners (g : CanonGlobal) : Bool :=
  (vehicles g).all fun j => match owner? j with
    | some p => p < g.household.adults.length
    | none => false

def statute : String :=
  "FO2025 s136(5)/Schedule2 Part3; FA2026 s160(5)/Schedule2 Part3, AY2026-27 through2030-31: individual motor-car capacity bands, exclude one lowest-charge car; annual assessed amount, no credit against other taxes"

def charges (g : CanonGlobal) : List Charge :=
  if g.companyOnly || !validOwners g then [] else
  (List.range g.household.adults.length).filterMap fun p =>
    match assessed g p with
    | .ok amount => if amount == 0 then none else
        some (flatCharge .useOfGoods title amount (event := s!"year; individual {p + 1}") (statute := statute))
    | .error _ => none

def family : Family :=
  { name := "5200 individual environmental motor-car surcharge", covers := [.useOfGoods],
    run := fun _ g _ => charges g }

def unsupported (g : CanonGlobal) : List String :=
  let scope := if (vehicles g).isEmpty && !(g.companyOnly && !g.vehicles.isEmpty) then [] else
    ["5200 environmental assessment uses individual own-name vehicle holdings; registration/fitness collections, payments, arrears and other vehicle levies not modelled"]
  if g.companyOnly then scope else
  if !validOwners g then scope ++ ["5200 vehicle owner must identify an adult in this household; environmental assessment not computed"] else
  scope ++ (List.range g.household.adults.length).filterMap fun p =>
    match assessed g p with
    | .ok _ => none
    | .error why => some s!"5200 environmental surcharge, individual {p + 1}: {why}"

/-- Country-owned integration above MF; generated MF remains reproducible. -/
def extend (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family],
    unsupported := fun args g => m.unsupported args g ++ unsupported g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := extend d.base, years := d.years.map extend }

end BdGlobal.Environment
