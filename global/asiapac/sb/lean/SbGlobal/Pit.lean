import SbTax.Legacy
import TaxKernel.Global

namespace SbGlobal
open TaxKernel TaxKernel.Global Lean

private def leasePitCharges (result : Json) : List Charge :=
  let detail := (result.getObjVal? "detail").toOption.getD Json.null
  let withheld := jInt detail "sbFinalResidentLeaseTax"
  let nonresidentWithheld := jInt detail "sbFinalNonresidentLeaseTax"
  let credit := jInt detail "sbResidentLeaseCredit"
  let unapplied := jInt detail "sbResidentLeaseCreditUnapplied"
  if withheld == 0 && nonresidentWithheld == 0 && credit == 0 && unapplied == 0 then legacyCharges result else
    let grossTax := if credit + unapplied > 0 then jInt detail "sbOrdinaryTaxBeforeLeaseCredit"
      else jInt detail "sbOrdinaryIncomeTax"
    let ordinary := result.setObjVal! "incomeTax" (toJson grossTax)
    let annual := (legacyCharges ordinary).map fun line =>
      if line.tax != "incomeTax" || credit + unapplied == 0 then line else
        let statute := line.statute ++ "; Income Tax Act (Cap. 123) ss. 38G(2), 40: non-final resident lease credit"
        { line with credit, due := line.due - credit, statute }
    annual ++ (if withheld == 0 then [] else
      [charge .pit "Final resident withholding on lease of property" (jInt detail "sbFinalResidentLeaseGross") id
        (fun _ => withheld) (event := "final resident lease") (bearer := .entity)
        (statute := "Income Tax Act (Cap. 123) s. 40A(1)(d)(iii), (3); s. 37(2)(d), Seventh Schedule (iv)")]) ++
    (if nonresidentWithheld == 0 then [] else
      [charge .pit "Final nonresident withholding on lease of property" (jInt detail "sbFinalNonresidentLeaseGross") id
        (fun _ => nonresidentWithheld) (event := "final nonresident lease") (bearer := .entity)
        (statute := "Income Tax Act (Cap. 123) ss. 38(1), (3)(j), 40A(1)(e), (3); Sixth Schedule (xv); L.N. 15 and 16 of 2018")])

def base : GlobalModel :=
  { GlobalModel.ofCountry SbTax.country with
    route := fun entity =>
      if entity.entity != .company then entity.household else
        let raw := ["sbResidentLeaseReceived", "sbNonresidentLeaseReceived"].foldl (fun raw field =>
          if (raw.getObjVal? field).toOption.isSome then raw.setObjVal! field Json.null else raw) entity.household.raw
        { entity.household with raw := raw },
    pitCharges := leasePitCharges }

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (base.pit args c)

end SbGlobal
