import ESTax.Legacy
import TaxKernel.Global
import TaxKernel.Global.LineGuard

/-! # Spain: the 1.x `main` is custom (it prints its own line), so the PIT is `GlobalModel.ofLine` with the exe's own
per-line function (finding K2.0-1; DE pilot pattern). -/

namespace EsGlobal
open TaxKernel TaxKernel.Global Lean

/-- Ordinary residential relief on a single positive net rental amount. The confirmation covers permanent housing,
timely and accurate self-assessment, LAU art. 17.6 compliance, continued eligibility and no competing or special
reduction. The post-transition branch additionally reads the facts of the same landlord's new lease. -/
def ordinaryResidentialRentPct (input : Json) : Option Int := do
  let year := natField input "year" 2025
  if !(year == 2025 || year == 2026) || !boolField input "rentalArticle23OrdinaryConditionsConfirmed" then none else
  let signedOn := strField input "rentalLeaseSignedOn"
  let signed ← dateKey? signedOn
  if !validDate signedOn || signed < 20230526 || signed / 10000 > year then none else
  if signed < 20261201 then some 50 else -- LIRPF art. 23.2(d), in its 2025 wording, and DT 38.2.
  let initial ← ESTax.optionalCentsField input "rentalInitialMonthlyRent"
  let previous ← ESTax.optionalCentsField input "rentalPreviousIndexedMonthlyRent"
  if boolField input "rentalSameLandlordConfirmed" && boolField input "rentalLandlordNotLargeHolder" &&
      previous > 0 && initial <= previous && 100 * initial >= 95 * previous then
    some 50 -- LIRPF art. 23.2(a)(2.º); a decrease of more than 5% belongs to art. 23.2(a)(1.º).
  else none

def withResidentialRent (input : Json) : Json :=
  if (input.getObjVal? "rentalReductionPct").isOk then input else
  if ESTax.centsField input "rentalIncome" <= 0 then input else
  match ordinaryResidentialRentPct input with
  | some pct => input.setObjVal! "rentalReductionPct" (toJson pct)
  | none => input

/-- The 1.x exe's output line for one input line (its loop's body without the final `compress`). -/
def pitLine (args : List String) (j : Json) : Json :=
  let force := if args.contains "--separate" then some ESTax.Filing.separate
    else if args.contains "--joint" then some ESTax.Filing.joint else none
  match parseCanon (withResidentialRent j) with
  | .error e => Json.mkObj [("error", Json.str e)]
  | .ok c =>
    let f := match force with
      | some f => some f
      | none => match c.str? "filing" with
        | some "joint" => some ESTax.Filing.joint
        | some "separate" => some ESTax.Filing.separate
        | _ => none
    ESTax.compute f c

def base : GlobalModel := GlobalModel.ofLine "ES" "Spain" "EUR" "2025" pitLine

/-- The 1.x income tax of a household (for stacking). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (pitLine args c.raw)

end EsGlobal
