import TaxKernel.Global2.MultiYear

/-! Report pension income that the generic input cannot classify by scheme and accrual period. -/
namespace SgGlobal.PensionDisclosure
open TaxKernel TaxKernel.Global

def extra (g : CanonGlobal) : List String :=
  if g.household.adults.any (fun a => a.pension != 0) then
    -- ITA10(1)(e),13(1)(j),(ja),(x),43(1)(b)(ii); heldSSO1-14Nov2024
    -- SHA2566551e0c0ef0d4c33ae4053693fa5b33d0088195dd3894d94c8062d262c017c98.
    ["Pension income is assessed by default; CPF, qualified pre-1993 fund portions and resident government exemptions require their facts"]
  else []

def wrap (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ extra g }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end SgGlobal.PensionDisclosure
