import TaxKernel.Global2.MultiYear
import TaxKernel.Global2.Basket

/-! Report the tobacco tariff commencement hour when only a day is supplied. -/
namespace SgGlobal.TobaccoBoundaryDisclosure
open Lean TaxKernel TaxKernel.Global

def affected (g : CanonGlobal) : Bool :=
  let js := (arrField g.raw "consumption").toList
  (consumptionX g).zipIdx.any fun ((s, x), i) =>
    let j := js.getD i Json.null
    let tag := strField j "exciseGood"
    x.date == "2026-02-12" &&
      (s.good == .cigarettes || s.good == .tobaccoOther ||
       tag == "cigarettes" || tag == "tobaccoOther")

def wrap (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
      m.unsupported args g ++
      (if m.year == "2026" && affected g then
        ["Tobacco duty on 12 February 2026: rate changes at 5 p.m.; taxable event time is not represented"]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end SgGlobal.TobaccoBoundaryDisclosure
