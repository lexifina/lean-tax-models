import TaxKernel

namespace LuTax.PropertyDependence
open TaxKernel

/-- CSS arts. 376(2), 378(1) and (4), in force in 2025 and 2026. Apply the annual EUR 24.79
limit to the combined positive net categories, before rounding the payable contribution to cents. -/
def dueC (rate capitalC rentalC : Int) : Int :=
  let numerator := rate * (pos capitalC + pos rentalC)
  if numerator ≤ 2479 * BP then 0 else (numerator + BP / 2) / BP

/-- LIR art. 2(1) and CSS arts. 1(1)(1), 1(1)(8), 352 and 378(3): the resident model
treats ordinary wages and statutory pensions as Luxembourg insured. `luDependenceCovered` can
state a different coverage status, and `luPropertyTaxResident: false` excludes a nonresident.
For one adult, `capitalC` uses the ordinary qualifying-dividend assessment (LIR arts. 107(1)(3)
and 115 nos. 15 and 15a); `rentalIncome` is net (art. 10 no. 7). The ordinary assessment model
does not establish a property basis for separately taxed interest or miscellaneous gains.
Under CSS art. 378(1) and (4), a miscellaneous gain of unknown tax treatment does not erase
a contribution independently payable on the known positive net categories. CSS art. 378(1), (3) and (4)
apply to each separately assessed covered resident. `luEqualQualifyingDividends` establishes equal ownership
and dividend qualification for the two-adult dividend-only calculation. For collective assessment,
`luSoleQualifyingDividendOwner` establishes one recipient; LIR arts. 107(4) and 115 no. 15 retain
one expense allowance but double the capital-income exemption. Coverage of the owner is stated explicitly. -/
def amountC (household : HouseholdLine) (rate capitalC : Int)
    (equalSplitCapitalC soleOwnerCapitalC : Option Int) : Option Int :=
  if (household.year != 2025 && household.year != 2026) ||
      (household.rentalIncome == 0 && household.dividends == 0 &&
        household.interest == 0 && household.capitalGains == 0) ||
      household.bool? "luPropertyTaxResident" == some false ||
      household.bool? "luDependenceCovered" == some false then some 0
  else
    match household.adults with
    | [adult] =>
      let covered := (household.bool? "luDependenceCovered").getD (adult.wages > 0 || adult.pension > 0 || adult.selfEmployment != 0) -- CSS art. 1(1) 4): own-account workers insured; art. 352, 378(3)
      -- 2026-11-30: CSS art. 378(1), (4): the contribution is on the positive net categories (`dueC` takes each
      -- category's positive part); a negative household interest (a loss in the capital category) cannot remove the
      -- contribution on net rents. 2026 key.
      if covered && (household.interest == 0 || (household.year == 2026 && household.interest < 0)) then
        let knownDue := dueC rate capitalC (household.rentalIncome * 100)
        if household.capitalGains == 0 || knownDue > 0 then some knownDue else none
      else none
    | [first, second] =>
      let covered := (household.bool? "luDependenceCovered").getD
        ((first.wages > 0 || first.pension > 0 || first.selfEmployment != 0) && (second.wages > 0 || second.pension > 0 || second.selfEmployment != 0))
      let equalOwner := household.bool? "luEqualQualifyingDividends" == some true
      let soleOwner := household.bool? "luSoleQualifyingDividendOwner" == some true
      if household.rentalIncome != 0 || household.interest != 0 || household.capitalGains != 0 then none
      else if soleOwner && !equalOwner && household.bool? "luDependenceCovered" == some true then
        soleOwnerCapitalC.map fun owner => dueC rate owner 0
      else if equalOwner && !soleOwner && covered then
        equalSplitCapitalC.map fun each => 2 * dueC rate each 0
      -- 2 Dec 2026: CSS art. 378(1), (3): the contribution is due on the net capital income
      -- as assessed for income tax by every person within art. 352, which takes in the co-insured spouse (CSS art. 7).
      -- A collectively assessed couple with one insured spouse and no ownership flag owes it on the couple's assessed
      -- capital income (`capitalC`, LIR arts. 107, 115 nos. 15, 15a): the owner changes only the 25 EUR expense allowance.
      else if !equalOwner && !soleOwner && soleOwnerCapitalC.isSome && household.bool? "luDependenceCovered" != some false &&
          (first.wages > 0 || first.pension > 0 || first.selfEmployment != 0 || second.wages > 0 || second.pension > 0 || second.selfEmployment != 0) then
        some (dueC rate capitalC 0)
      else none
    | _ => none

def notes (household : HouseholdLine) (amount : Option Int) : List String :=
  if amount.isNone then
    ["property-income dependence contribution (CSS art. 378): coverage or positive net categories not established"]
  else if household.capitalGains != 0 && amount.getD 0 > 0 then
    ["property-income dependence contribution (CSS art. 378): reported for assessed categories only; miscellaneous gains not assessed"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dueC 140 0 177000 == 0
#guard dueC 140 0 177200 == 2481
#guard dueC 140 100000 100000 == 2800
#guard dueC 140 (-100000) 973000 == 13622

end LuTax.PropertyDependence
