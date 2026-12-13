import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NoGlobal.LabourMarketAllowance
open TaxKernel Lean

private def awardedAmount (dayRate childRate : Int) (raw : Json) : Int :=
  let award := raw.getObjValD TaxKernel.K.«noLabourMarketAllowance».name
  let days := (award.getObjValAs? Nat "fullRateDays").toOption.getD 0
  if !TaxKernel.K.«verifiedFullRateAward».bool award || days == 0 || days > 365 then 0 else
    let childDays := (award.getObjValAs? (Array Nat) "fullRateChildDays").toOption.getD #[]
    let childTotal : Nat := if childDays.all (· <= days) then childDays.foldl (· + ·) 0 else 0
    dayRate * Int.ofNat days + childRate * Int.ofNat childTotal

def amount (c : HouseholdLine) : Int :=
  let sumAwards := fun dayRate childRate =>
    (TaxKernel.K.«adults».arr c.raw).foldl (fun total raw => total + awardedAmount dayRate childRate raw) 0
  match c.year with
  | 2025 => sumAwards 298 55
  | 2026 => sumAwards 312 56
  | _ => 0

end NoGlobal.LabourMarketAllowance
