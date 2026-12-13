import TaxKernel.Global2.MultiYear

/-! Service withholding scope is not distinguished by the existing input. The official
Income Tax (Amendment) Act 2020-10 s. 14, Second Schedule item 4 distinguishes
management or administrative service contract fees; 2026 legal currency is unread.
This layer only discloses the limitation and does not set a rate. -/
namespace BbGlobal.ServiceDisclosure
open TaxKernel TaxKernel.Global

def extra (g : CanonGlobal) : List String :=
  if g.entity == .company && g.company.paymentsAbroad.any (fun p => p.kind == .services) then
    ["Payments abroad: management, administrative and technical service categories are not distinguished; the 2026 rule is unverified"]
  else []

def wrap (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ extra g }

def dated (d : DatedModel) : DatedModel :=
  { d with years := d.years.map fun m => if (toString m.year) == "2026" then wrap m else m }

end BbGlobal.ServiceDisclosure
