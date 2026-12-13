import KgTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace KgGlobal
open TaxKernel TaxKernel.Global Lean

/-- Book an incomplete employee subtotal only for the adults actually computed.
An uncomputed under-16 class is reported at the global level by Social.unsupported;
no aggregate zero is booked when that class supplies all positive wages. -/
def pitCharges (j : Json) : List Charge :=
  let detail := (j.getObjVal? TaxKernel.K.«detail».name).toOption.getD Json.null
  if !(TaxKernel.K.«employeeSocialIncomplete».bool detail) then legacyCharges j else
    let adults := (TaxKernel.K.«employeeSocialComputedAdults».arr detail).toList.filterMap
      fun v => v.getStr?.toOption
    (legacyCharges j).flatMap fun ch =>
      if ch.oecd != .sscEmployee then [ch] else
      if adults.isEmpty then [] else
        [{ ch with tax := "employeeSocial (computed adults only)",
                   event := String.intercalate ", " adults }]

/-- The 1.x model with explicit booking of incomplete employee-contribution subtotals. -/
def base : GlobalModel := { GlobalModel.ofCountry KgTax.country with pitCharges := pitCharges }

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end KgGlobal
