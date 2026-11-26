import AmTax.Basic

/-! # Armenia 2026: income tax, funded-pension social payment and stamp duty

150 rates unchanged for 2026 (the new
7.1, 8.1, 9.1 on crypto-assets are not inputs; the other changes are in force from 2027); Law on Funded Pensions art. 6
identical in the versions in force 2025-07-01 and 2026-11-22 (armenia-law @ d95ceaba718b); minimum wage
75 000 unchanged (no amending law after HO-501-N). The only 2026 difference: art. 5 (1) (1) covers those born on
1 January 1974 or later, which at the end of 2026 is age 52 or less (2025: 51). The stamp duty (HO-245-N art. 12) was not
re-read for 2026: the 2025 amounts are kept and flagged. -/

namespace AmGlobal.Y2026.Pit
open TaxKernel

/-- art. 5 (1) (1): born 1 January 1974 or later; at the end of 2026 that is age 52 or less. -/
def participant (age : Nat) : Bool := age ≤ 52

def out26 (c : Canon) : Out :=
  let rows := c.adults.map fun a =>
    let m := divR .halfUp (pos a.wages) 12
    let socW := if participant a.age then 12 * AmTax.socWage.tax Rule.unitHalfUp m else 0
    let socS := if participant a.age then AmTax.socSelf.tax Rule.unitHalfUp (pos a.selfEmployment) else 0
    let stamp := 12 * AmTax.stampMonth m + AmTax.stampSelf (pos a.selfEmployment)
    (AmTax.taxOn (pos a.wages + pos a.selfEmployment), socW + socS, stamp)
  let earnTax := sumInts (rows.map (·.1))
  let soc := sumInts (rows.map (·.2.1))
  let stamp := sumInts (rows.map (·.2.2))
  let rent := pos c.rentalIncome
  let rentTax := AmTax.pct AmTax.rentRate rent + AmTax.pct AmTax.rentRate (pos (rent - AmTax.rentExtraFrom))
  let intTax := AmTax.pct AmTax.depositRate (pos c.interest)
  let divTax := AmTax.pct AmTax.divRate (pos c.dividends)
  let cgTax := AmTax.pct AmTax.propRate (pos c.capitalGains)
  Out.make c "AM" "AMD" (earnTax + rentTax + intTax + divTax + cgTax)
    (surtaxes := [("stampDuty", stamp)]) (employeeSocial := soc)
    (detail := [Out.d "taxableIncome" (sumInts (c.adults.map fun a => pos a.wages + pos a.selfEmployment)),
      Out.d "earningsTax" earnTax, Out.d "socialPayment" soc, Out.d "stampDuty" stamp,
      Out.d "interestTax" intTax, Out.d "dividendTax" divTax, Out.d "rentTax" rentTax, Out.d "propertyGainTax" cgTax,
      Out.dStr "note" "2026: 20 % (TC art. 150(1)); funded-pension social payment HO-244-N art. 6 for those born 1974+ (age 52 or less at the end of 2026); stamp duty HO-245-N art. 12 (2025 amounts, not re-read for 2026)"])
    (unsupported := (if c.adults.any (fun a => a.age == 52 || a.age == 53) then ["social payment: ages 52-53 straddle the 1 January 1974 birth date (HO-244-N art. 5(1)); age 52 treated as born 1974"] else []) ++
      ["voluntary social payment of those born before 1974 (art. 5(1)(2)) not modelled",
       "wages assumed paid evenly over 12 months (social payment and stamp duty are monthly)",
       "turnover-tax and micro-enterprise regimes for entrepreneurs not modelled (general regime, 20 %)",
       "interest assumed bank-deposit interest (art. 150(5.1), 10 %)",
       "art. 6(7) combined cap across salary and entrepreneurial income not modelled",
       "2026: stamp duty (HO-245-N art. 12) not re-read; the 2025 amounts are kept"])

def k26 : Country :=
  { AmTax.country with
    name := "Armenia 2026 (income tax + social payment + stamp duty)", year := "2026",
    compute := out26, computeWith := fun _ c => out26 c }

def evidence : String :=
  "Tax Code art. 150 unchanged for 2026 (armenia-law, 2025-07-01 vs 2026-11-22); Law on Funded Pensions art. 6 identical (@ d95ceaba718b), minimum wage 75 000 unchanged (pit; errata 2026-11-22); art. 5 (1) (1) born 1974+ = age 52 or less at the end of 2026; stamp duty HO-245-N art. 12 not re-read (2025 amounts)"

/- Nothing changed: 400 000 a month, age 35: tax 960 000, social 240 000 in both years. -/
def h35 : Canon := { id := "a", adults := [{ age := 35, wages := 4800000 }] }
#guard (k26.computeWith [] h35).incomeTax = 960000 ∧ (k26.computeWith [] h35).employeeSocial = 240000
#guard (k26.computeWith [] h35).employeeSocial = (AmTax.country.computeWith [] h35).employeeSocial
/- Year boundary: age 52 pays in 2026 (born 1974), not in the 2025 model; age 53 pays in neither. -/
def h52 : Canon := { id := "a", adults := [{ age := 52, wages := 4800000 }] }
def h53 : Canon := { id := "a", adults := [{ age := 53, wages := 4800000 }] }
#guard (k26.computeWith [] h52).employeeSocial = 240000 ∧ (AmTax.country.computeWith [] h52).employeeSocial = 0
#guard (k26.computeWith [] h53).employeeSocial = 0
#guard (k26.computeWith [] h52).incomeTax = (AmTax.country.computeWith [] h52).incomeTax

end AmGlobal.Y2026.Pit
