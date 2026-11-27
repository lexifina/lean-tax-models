import TaxKernel.Global

namespace NoGlobal.LabourMarketAllowance
open TaxKernel Lean

private def awardedAmount (dayRate childRate : Int) (raw : Json) : Int :=
  let award := raw.getObjValD "noLabourMarketAllowance"
  let days := (award.getObjValAs? Nat "fullRateDays").toOption.getD 0
  if !boolField award "verifiedFullRateAward" || days == 0 || days > 365 then 0 else
    let childDays := (award.getObjValAs? (Array Nat) "fullRateChildDays").toOption.getD #[]
    let childTotal : Nat := if childDays.all (· <= days) then childDays.foldl (· + ·) 0 else 0
    dayRate * Int.ofNat days + childRate * Int.ofNat childTotal

def amount (c : Canon) : Int :=
  let sumAwards := fun dayRate childRate =>
    (arrField c.raw "adults").foldl (fun total raw => total + awardedAmount dayRate childRate raw) 0
  match c.year with
  | 2025 => sumAwards 298 55
  | 2026 => sumAwards 312 56
  | _ => 0

end NoGlobal.LabourMarketAllowance
