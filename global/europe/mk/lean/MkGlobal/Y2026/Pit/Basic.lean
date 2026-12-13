import MkGlobal.Y2026.Pit.Params

-- Copied from the vendored 1.x `MkTax/Basic.lean` by y2026/tools/pit_copy.py (namespace MkTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# North Macedonia 2025: personal income tax (flat 10 %), contributions

Base (член 9): gross income less compulsory contributions, less the tax reduction (for pay and pensions only, член 10
(1)), less statutory costs. All contributions in North Macedonia are calculated on the gross wage and withheld from it
(Закон за придонеси член 25): the employee bears 28 %. Minimum base (50 % of the average wage, член 15) and maximum
monthly base (16 average wages, член 16) need the average wage published in January 2025: not reached, not applied.
Capital income and capital gains at 10 % (член 11 (1)); deposit interest untaxed (член 12 (1) 37), член 116).
-/

namespace MkTax26
open TaxKernel

def contrib (w : Int) : Int :=
  if w ≤ 0 then 0 else
  divR .halfUp (w * pension) BP + divR .halfUp (w * health) BP + divR .halfUp (w * healthExtra) BP +
    divR .halfUp (w * unemployment) BP

-- Y2026 (builder B9): the contributions on pay of July-December 2026 (148/2026 член 5 (1) 1), 2), 3), 7), 8): 32 %)
def contribH2 (w : Int) : Int :=
  if w ≤ 0 then 0 else
  divR .halfUp (w * pension26h2) BP + divR .halfUp (w * injury26h2) BP + divR .halfUp (w * health26h2) BP +
    divR .halfUp (w * healthExtra26h2) BP + divR .halfUp (w * unemployment26h2) BP

-- Y2026 (builder B9): the year's pay taken as earned evenly: half (rounded down) January-June at the 2025 rates,
-- the rest July-December at the 148/2026 rates
/-- OWN4 2026-11-29 (LR5 REVIEW bd2a45aacf9e). Закон за придонеси член 16 (1) (UJP consolidated text 07/2026, held
exchange/law/MK/adj39_mk_9596_social26.pdf): «Највисока месечна основица ... е износот од шеснаесет просечни
плати». UJP notice of 22.01.2026 (ujp.gov.mk/mk/javnost/soopstenija/pogledni/1187, held
exchange/law/MK/MK_UJP_2026_bases.html, sha256 ea8d78087d113e62...): «Највисока основица за пресметка на
придонесите за 2026 година за примањата од работен однос ... изнесува 1.106.256,00 денари (16 x 69.141,00)», for the
pay of January to December 2026. Each half of the year's pay (taken as earned evenly) is capped at 6 months of it. The
minimum base (член 15) is still not applied. -/
def maxBaseHalf26 : Int := 6 * 1106256

def contrib26 (w : Int) : Int :=
  if w ≤ 0 then 0 else contrib (min (w / 2) maxBaseHalf26) + contribH2 (min (w - w / 2) maxBaseHalf26)

def taxOf (x : Int) : Int := divR .halfUp (schedule.ticks (pos x)) BP

-- Y2026 (builder B9): the 2026 contributions are deducted (член 9)
def wageBase (w : Int) : Int := if w ≤ 0 then 0 else pos (w - contrib26 w - taxReduction)

def out (c : HouseholdLine) : Out :=
  let ws := c.adults.map (·.wages)
  let wageT := sumInts (ws.map fun w => taxOf (wageBase w))
  let selfT := sumInts (c.adults.map fun a => taxOf a.selfEmployment)
  let capT := taxOf (pos c.dividends + pos c.capitalGains)
  let rentT := taxOf (pos c.rentalIncome - divR .halfUp (pos c.rentalIncome * rentCosts) BP)
  let unsup :=
    ["contributions: the 2026 maximum base (член 16 (1): 1.106.256 a month, UJP 22.01.2026) applies to each half of the year's pay taken as earned evenly; the minimum base (член 15) is not applied"] ++
    -- Y2026 (builder B9): the July-December 2026 rates and the split of the year's pay
    (if ws.any (· > 0) then ["contributions 2026: the year's pay is taken as earned evenly over the months: half (rounded down) at the January-June rates (28 %), the rest at the rates Службен весник 148/2026 член 5 sets for pay of July-December 2026 (32 %: pension and disability 19,9 %, disability and injury at work 4 %, health 7,5 %, additional health 0,5 %, unemployment 0,1 %)"] else []) ++
    (if c.interest != 0 then ["interest: taken as deposit interest, not taxed (член 12 (1) 37), член 116); other interest (10 %) not distinguished"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: 10 % on the amount given as taxable income; contributions of the self-employed not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: the tax reduction also applies to pensions (член 10 (1)); pension income not modelled",
      -- Y2026 (builder B9)
      "pensioners' health contribution (11,8 % from 1.1.2026: 267/2025; 148/2026 член 5 (1) 6)): not modelled"] else [])
  -- Y2026 (builder B9): employee contributions of 2026
  Out.make c "MK" "MKD" (wageT + selfT + capT + rentT) (employeeSocial := sumInts (ws.map contrib26))
    (detail := [Out.d "wageTax" wageT, Out.d "capitalIncomeTax" capT, Out.d "rentTax" rentT,
                Out.d "taxableIncome" (sumInts (ws.map wageBase)), Out.d "taxReduction" taxReduction,
                Out.dStr "note" "flat 10 % (член 11, 274/2022) on gross pay less contributions (28 % January-June, 32 % July-December 2026: 148/2026 член 5; the year's pay split evenly) and the tax reduction"])
    (unsupported := unsup)

-- Y2026 (builder B9): tax year 2026
def country : Country :=
  { code := "MK", name := "North Macedonia (данок на личен доход, придонеси)", currency := "MKD", year := "2026",
    compute := out }

end MkTax26
