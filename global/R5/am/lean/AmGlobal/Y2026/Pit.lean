import AmTax.Basic

/-! # Armenia 2026: income tax, funded-pension social payment and stamp duty

Sources read:
* pit and errata 2026-11-22: Tax Code art. 150 rates unchanged for 2026 (the new 7.1, 8.1, 9.1
  on crypto-assets are not inputs; the other changes are in force from 2027); Law on Funded Pensions (`ՀՕ-244-Ն`) art. 6
  identical in the versions in force 2025-07-01 and 2026-11-22 (`armenia-law` @ `d95ceaba718b`); minimum
  wage 75 000 AMD unchanged (no amending law after `ՀՕ-501-Ն`). Under `ՀՕ-244-Ն` art. 5(1)(1), mandatory participants are
  those born on 1 January 1974 or later, which at the end of 2026 is age 52 or less (2025: 51).
* Law `ՀՕ-245-Ն` on compensation of damage caused to life or health of servicemen during the defence of the Republic of
  Armenia, art. 12(1)(1)-(2), as amended by Law `ՀՕ-477-Ն` of 17.12.2025 (officially published 24.12.2025, in force
  01.01.2026 under art. 2; official `https://www.arlis.am/hy/acts/218648`, SHA-256 `935dff42e5fc...`, and consolidated
  `https://www.arlis.am/hy/acts/230046`, SHA-256 `44ab6dd61a58...`):
  - art. 12(1)(1) monthly stamp duty on employees: «Մինչև 100 000 դրամ հաշվարկման բազայի դեպքում 1000 դրամ»,
    «100 001-ից մինչև 200 000 դրամ ... 1000 դրամ», «200 001-ից մինչև 500 000 դրամ ... 1000 դրամ»,
    «500 001-ից մինչև 1 000 000 դրամ ... 1000 դրամ», «1 000 001 դրամ և ավելի հաշվարկման բազայի դեպքում 15000 դրամ».
  - art. 12(1)(2) annual stamp duty on individual entrepreneurs: «Մինչև 2 400 000 դրամ հաշվարկման բազայի դեպքում 12000 դրամ»,
    «2 400 001-ից մինչև 6 000 000 դրամ ... 12000 դրամ», «6 000 001-ից մինչև 12 000 000 դրամ ... 12000 դրամ»,
    «12 000 001 դրամ և ավելի հաշվարկման բազայի դեպքում 120 000 դրամ». -/

namespace AmGlobal.Y2026.Pit
open TaxKernel

/-- art. 5 (1) (1): born 1 January 1974 or later; at the end of 2026 that is age 52 or less. -/
def participant (age : Nat) : Bool := age ≤ 52

/-- HO-245-N art. 12(1)(1) as amended by HO-477-N (in force 01.01.2026): 1 000 AMD up to 1 000 000, 15 000 AMD above. -/
def stampMonth26 (w : Int) : Int :=
  if w ≤ 0 then 0 else if w ≤ 1000000 then 1000 else 15000

/-- HO-245-N art. 12(1)(2) as amended by HO-477-N (in force 01.01.2026): 12 000 AMD up to 12 000 000, 120 000 AMD above. -/
def stampSelf26 (y : Int) : Int :=
  if y ≤ 0 then 0 else if y ≤ 12000000 then 12000 else 120000

def out26 (c : Canon) : Out :=
  let rows := c.adults.map fun a =>
    let m := divR .halfUp (pos a.wages) 12
    let socW := if participant a.age then 12 * AmTax.socWage.tax Rule.unitHalfUp m else 0
    let socS := if participant a.age then AmTax.socSelf.tax Rule.unitHalfUp (pos a.selfEmployment) else 0
    let stamp := 12 * stampMonth26 m + stampSelf26 (pos a.selfEmployment)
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
      Out.dStr "note" "2026: 20 % (TC art. 150(1)); funded-pension social payment HO-244-N art. 6 for those born 1974+ (age 52 or less at the end of 2026); stamp duty HO-245-N art. 12 as amended by HO-477-N (17.12.2025, in force 01.01.2026)"])
    (unsupported := (if c.adults.any (fun a => a.age == 52 || a.age == 53) then ["social payment: ages 52-53 straddle the 1 January 1974 birth date (HO-244-N art. 5(1)); age 52 treated as born 1974"] else []) ++
      ["voluntary social payment of those born before 1974 (art. 5(1)(2)) not modelled",
       "wages assumed paid evenly over 12 months (social payment and stamp duty are monthly)",
       "turnover-tax and micro-enterprise regimes for entrepreneurs not modelled (general regime, 20 %)",
       "interest assumed bank-deposit interest (art. 150(5.1), 10 %)",
       "art. 6(7) combined cap across salary and entrepreneurial income not modelled"])

def k26 : Country :=
  { AmTax.country with
    name := "Armenia 2026 (income tax + social payment + stamp duty)", year := "2026",
    compute := out26, computeWith := fun _ c => out26 c }

def evidence : String :=
  "Tax Code art. 150 unchanged for 2026 (armenia-law, 2025-07-01 vs 2026-11-22); Law on Funded Pensions art. 6 identical (@ d95ceaba718b), minimum wage 75 000 unchanged (pit; errata 2026-11-22); art. 5 (1) (1) born 1974+ = age 52 or less at the end of 2026; stamp duty HO-245-N art. 12 amended by HO-477-N of 17.12.2025 (in force 01.01.2026, arlis.am/hy/acts/218648 & 230046)"

/- 400 000 a month, age 35: income tax 960 000, social 240 000 in both years; stamp duty 12 000 in 2026 vs 66 000 in 2025. -/
def h35 : Canon := { id := "a", adults := [{ age := 35, wages := 4800000 }] }
#guard (k26.computeWith [] h35).incomeTax = 960000 ∧ (k26.computeWith [] h35).employeeSocial = 240000
#guard (k26.computeWith [] h35).surtaxes = [("stampDuty", 12000)] ∧ (AmTax.country.computeWith [] h35).surtaxes = [("stampDuty", 66000)]
#guard stampMonth26 1000000 = 1000 ∧ stampMonth26 1000001 = 15000
#guard stampSelf26 12000000 = 12000 ∧ stampSelf26 12000001 = 120000
#guard (k26.computeWith [] h35).employeeSocial = (AmTax.country.computeWith [] h35).employeeSocial
/- Year boundary: age 52 pays in 2026 (born 1974), not in the 2025 model; age 53 pays in neither. -/
def h52 : Canon := { id := "a", adults := [{ age := 52, wages := 4800000 }] }
def h53 : Canon := { id := "a", adults := [{ age := 53, wages := 4800000 }] }
#guard (k26.computeWith [] h52).employeeSocial = 240000 ∧ (AmTax.country.computeWith [] h52).employeeSocial = 0
#guard (k26.computeWith [] h53).employeeSocial = 0
#guard (k26.computeWith [] h52).incomeTax = (AmTax.country.computeWith [] h52).incomeTax

end AmGlobal.Y2026.Pit
