import TaxKernel.Global2

/-!
Fiji vehicle-charge reporting, both 2025 and 2026.
Land Transport Act 1998 s52; Fees and Penalties Regulations 2000 regs2-3,
Schedule1PartA; Accident Compensation (Levies) Regulations 2017 reg3/Schedule.
Original English: "upon the registration or renewal of registration".
Official URLs, versions, hashes and conditions: owners/FJ/VEHICLE_REVIEW.md
and ACCIDENT_REVIEW.md. No tariff or exemption is computed by this module.
The existing vehicle reader retains original asset/company indices.
-/
namespace FjGlobal.VehicleScope
open TaxKernel TaxKernel.Global

def scope (g : CanonGlobal) : List String :=
  g.vehicles.map fun v =>
    "5200 vehicle " ++ v.source ++ ": registration and renewal charges not computed; " ++
    "Authority class, levy period, exemptions and VAT treatment are not modelled " ++
    "(Land Transport Act1998 s52; Fees and Penalties Regulations2000 regs2-3, Schedule1PartA; " ++
    "Accident Compensation (Levies) Regulations2017 reg3/Schedule; 2025 and 2026)"

def wrap (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ scope g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }

end FjGlobal.VehicleScope
