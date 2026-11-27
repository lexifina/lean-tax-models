import TwGlobal.Pit
import TaxKernel.Global2

/-!
# Taiwan 2025: other taxes and cited absences (P7)

Generated from the R3 registry for every P3-P7 heading that no other family file models, cites or
lists: a cited absence where the registry records the tax as not levied, a C entry (not modelled) where it is levied.
-/

namespace TwGlobal.Other
open TaxKernel TaxKernel.Global

def pOt9privateCar : VehicleTax :=
  { name := "使用牌照稅", kinds := ["car"],
    fuels := [.petrol, .diesel, .hybrid, .pluginHybrid, .lpg, .cng, .other],
    parts := [(.engineCcm, QtyTable.ofCeilings
      [(500, 1620), (600, 2160), (1200, 4320), (1800, 7120), (2400, 11230),
       (3000, 15210), (4200, 28220), (5400, 46170), (6600, 69690), (7800, 117000)] 151200)],
    -- Article6 Annex1: "小客車（每車乘人座位九人以下者）".
    -- This class guard does not adjudicate private use, exemptions or taxable periods.
    when := [(.seats, 0, 9)],
    level := .local,
    proRataDays := true,
    statute := "使用牌照稅法 arts.1/3/6 annex1/9; MOJ2026-01-28/history: ordinary self-use annual schedule and at-most-nine-seat class unchanged for2025/2026; municipality/county(city) collection. Full private-use/exemption/period assessment remains an input limitation. cover/Y26D/sources/tw_vehicle_scope_read.json" }

/-- Vehicle Licence Tax Act arts.1/3/6 annex1/9/13/16, same ordinary annual scope in 2025/2026.
The company fact establishes private public-road use, no exemption/status transition,
ordinary plates, complete annual liability and no earlier owner's full-period payment.
Annex1: 「自用」「每車乘人座位九人以下者」. Other company cases need separate facts.
Generated -/
def companyVehicleScope (g : CanonGlobal) : Bool :=
  let confirmed := match g.raw.getObjVal? "company" with
    | .ok co => boolField co "twPrivatePassengerVehiclesFullYearTaxable" false
    | .error _ => false
  confirmed && g.vehicles.all (fun v =>
    v.kind == "car" && pOt9privateCar.fuels.contains v.fuel && v.fuel != .other &&
    decide (0 < v.engineCcm && 0 < v.seats && v.seats ≤ 9) &&
    v.region != "" && v.months == 12 && !v.newReg &&
    (v.heldFrom == "" || v.heldFrom == s!"{g.year}-01-01") &&
    (v.heldTo == "" || v.heldTo == s!"{g.year}-12-31"))

def companyPrivateCar : VehicleTax :=
  { pOt9privateCar with
    level := .local
    statute := "使用牌照稅法 arts.1/3/6 annex1/9/13/16; MOJ current2026-01-28 and history: ordinary self-use passenger-car annual table unchanged for2025/2026. Explicit company full-year ordinary liability; public-road private use, no exemption/status transition, no temporary/test plate or prior-owner full-period payment. National uniform schedule collected by the declared Taiwan municipality/county(city). owners/TW/VEHICLE_COMPANY_REVIEW.md; https://law.moj.gov.tw/LawClass/LawAll.aspx?pcode=G0340095" }

def companyVehicleNotes (g : CanonGlobal) : List String :=
  if g.entity == .company && !g.vehicles.isEmpty && !companyVehicleScope g then
    ["Company vehicle licence tax: ordinary private passenger-car use and this company's full-year liability must be established, with positive engine capacity, one to nine seats, collection place and a complete annual period. Commercial, electric, exempt, temporary-plate, previously paid and partial-year cases need separate assessment."]
  else []

def families : List Family :=
  [{ name := "5200 使用牌照稅 (private passenger cars)", covers := [.useOfGoods],
     run := fun _args g _prev => if g.entity == .company then
       if companyVehicleScope g then vehicleTaxCharges [companyPrivateCar] g (firstOnly := true) else []
       else vehicleTaxCharges [pOt9privateCar] g (firstOnly := true) }]


def absent : List Absent :=
  []

def notes : List String := ["TW P7: 0 cited absences, 0 levied taxes not modelled"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  companyVehicleNotes g ++
    (if g.entity == .company then [] else
      vehicleTaxUnknown "TW private passenger-car scope" [pOt9privateCar] g ++
      vehicleTaxUnmatched "TW private passenger-car scope" [pOt9privateCar] g)

#guard absent.length == 0

end TwGlobal.Other
