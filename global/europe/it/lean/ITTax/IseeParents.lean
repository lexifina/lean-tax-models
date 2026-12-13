import TaxKernel
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace ITTax.IseeParents
open Lean TaxKernel

/-- DPCM 159/2013, allegato 1(b)–(c), G.U. 24-01-2014: «0,2 ... elevata a 0,3 ... età inferiore a tre anni»;
«per almeno sei mesi nell'anno di riferimento»; alternatively «esclusivamente da genitore solo non lavoratore e da
figli minorenni». For (c) a nonresident parent who acknowledged the children counts unless art. 7(1)(a)–(e) applies. -/
def scaleIncrease (family : HouseholdLine) (comparison : Bool) : Int :=
  if !family.children.any (fun child => child.age < 18) then 0 else
    let adults := TaxKernel.K.«adults».arr family.raw
    let working := !family.adults.isEmpty && family.adults.zipIdx.all fun (adult, idx) =>
      match ((adults.toList.getD idx Json.null).getObjValAs? Int "itIseeReferenceWorkMonths").toOption with
      | some months => 6 ≤ months && months ≤ 12
      | none => adult.wages + adult.selfEmployment > 0
    let onlyMinors := family.children.all fun child => child.age < 18
    let comparisonSole := comparison && 2022 ≤ family.year && family.year ≤ 2025 && !family.married &&
      family.adults.all (fun adult => adult.wages == 0 && adult.selfEmployment == 0)
    let sole := family.adults.length == 1 && onlyMinors &&
      (family.raw.getObjValAs? Bool "itIseeAnnex1cSoleNonworkingParent").toOption.getD comparisonSole
    if working || sole then (if family.children.any (fun child => child.age < 3) then 30 else 20) else 0

def notes (family : HouseholdLine) : List String :=
  if family.children.any (fun child => child.age < 18) then
    ["ISEE, DPCM 159/2013 annex 1(b,c): adult itIseeReferenceWorkMonths (0-12) specifies employment/business months in the income reference year. Without that input the steady full-year positive earned-income assumption applies. Household itIseeAnnex1cSoleNonworkingParent confirms sole nonworking status including the nonresident-parent test and article 7 exceptions; all children must be minors for that alternative. The 2022-25 JRC comparison uses a one-parent nonworking household proxy when this fact is absent. The increases are alternatives, not cumulative."]
  else []

end ITTax.IseeParents
