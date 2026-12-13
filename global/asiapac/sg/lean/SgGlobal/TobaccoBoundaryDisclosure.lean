import TaxKernel.Global2.MultiYear
import TaxKernel.Global2.Basket
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Report the tobacco tariff commencement hour when only a day is supplied. -/
namespace SgGlobal.TobaccoBoundaryDisclosure
open Lean TaxKernel TaxKernel.Global

def affected (g : CanonGlobal) : Bool :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.any fun ((s, x), i) =>
    let j := js.getD i Json.null
    let tag := TaxKernel.K.«exciseGood».str j
    x.date == (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2026 2 12)) &&
      (s.good == .cigarettes || s.good == .tobaccoOther ||
       tag == "cigarettes" || tag == "tobaccoOther")

def wrap (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
      m.unsupported args g ++
      (if m.year == 2026 && affected g then
        ["Tobacco duty on 12 February 2026: rate changes at 5 p.m.; taxable event time is not represented"]
       else []) }

def dated (d : DatedModel) : DatedModel :=
  { base := wrap d.base, years := d.years.map wrap }

end SgGlobal.TobaccoBoundaryDisclosure
