import UsGlobal.Pit

/-!
# North Carolina additional registration fees for electric and plug-in hybrid vehicles, 2026 (N.C. Gen. Stat.
§ 20-87(13), (13a))

Official text read: N.C. Division of Motor Vehicles, "Vehicle Title & Registration Fees" (ncdot.gov/dmv/title-registration/
vehicle/Pages/fees.aspx, read 4 Dec 2026): "Electric vehicles $214.50 (in addition to vehicle
registration fee) This fee amount is effective Jan. 1, 2024."; "Plug-in hybrid vehicles $107.25 (in addition to vehicle
registration fee) This fee amount is effective Jan. 1, 2024." (the amounts adjusted under the four-yearly inflation reset;
the next reset is after 2026).

Input (household or line): `ncEvRegistration` {`electricVehicles`, `plugInHybrids`} (vehicles registered or renewed in
the year), or household `electricVehicle` / `plugInHybrid` true with usState "NC" (one vehicle).
-/
namespace UsGlobal.NorthCarolinaEvFee
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok .null => false
  | .ok _ => true
  | .error _ => false

def charges (g : CanonGlobal) : List Charge :=
  if g.year != 2026 then [] else
  let h := g.household.raw
  let (ev, phev) : Int × Int :=
    if has h "ncEvRegistration" then
      let o := h.getObjValD "ncEvRegistration"
      (pos (intField o "electricVehicles"), pos (intField o "plugInHybrids"))
    else if strField h "usState" == "NC" then
      ((if boolField h "electricVehicle" false then 1 else 0), (if boolField h "plugInHybrid" false then 1 else 0))
    else (0, 0)
  if ev + phev == 0 then [] else
  let cents := ev * 21450 + phev * 10725
  [charge .other "North Carolina electric and plug-in hybrid vehicle registration fees" (ev + phev) id
    (fun _ => divR .halfUp cents 100) (level := .state)
    (statute := s!"N.C. Gen. Stat. § 20-87(13), (13a); NCDMV fee schedule (effective 1 January 2024, in force in 2026): {ev} electric x $214.50 + {phev} plug-in hybrid x $107.25, in addition to the registration fee")]

def family : Family :=
  { name := "1332 North Carolina EV and plug-in hybrid registration fees (us1)",
    covers := [],
    run := fun _ g _ => charges g }

def families : List Family := [family]

end UsGlobal.NorthCarolinaEvFee
