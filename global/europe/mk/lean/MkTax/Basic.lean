import MkTax.Params

/-!
# North Macedonia 2025: personal income tax (flat 10 %), contributions

Base (член 9): gross income less compulsory contributions, less the tax reduction (for pay and pensions only, член 10
(1)), less statutory costs. All contributions in North Macedonia are calculated on the gross wage and withheld from it
(Закон за придонеси член 25): the employee bears 28 %. Minimum base (50 % of the average wage, член 15) and maximum
monthly base (16 average wages, член 16) need the average wage published in January 2025: not reached, not applied.
Capital income and capital gains at 10 % (член 11 (1)); deposit interest untaxed (член 12 (1) 37), член 116).
-/

namespace MkTax
open TaxKernel

/-- OWN4 2026-11-29 (LR5 REVIEW bd2a45aacf9e). Закон за придонеси од задолжително социјално осигурување член 16 (1)
(UJP consolidated text 07/2026, held exchange/law/MK/adj39_mk_9596_social26.pdf, sha256 b71840feddfc4865...):
«Највисока месечна основица за пресметување и уплата на придонесите за примањата од работен однос од еден обврзник за
пресметка и уплата на придонеси е износот од шеснаесет просечни плати». UJP notice of 22.01.2025
(ujp.gov.mk/mk/javnost/soopstenija/pogledni/1090, held exchange/law/MK/MK_UJP_2025_bases.html, sha256
acb2bd2d340bf5a7...): «Највисока основица за пресметка на придонесите за 2025 година за примањата од работен однос ...
изнесува 1.010.464,00 денари (16 x 63.154,00)», for the pay of January to December 2025. The year's pay is taken as
earned evenly over the months (as the 2026 key does), so the yearly cap is 12 x 1.010.464. Conditions: employment
income, modelled; one obligor (one employer), taken; pay spread over the months, taken (a pay concentrated in fewer
months meets the cap sooner: not modelled). The minimum base (член 15) is still not applied. -/
def maxBaseYear : Int := 12 * 1010464

def contrib (w : Int) : Int :=
  if w ≤ 0 then 0 else
  let w := min w maxBaseYear
  divR .halfUp (w * pension) BP + divR .halfUp (w * health) BP + divR .halfUp (w * healthExtra) BP +
    divR .halfUp (w * unemployment) BP

def taxOf (x : Int) : Int := divR .halfUp (schedule.ticks (pos x)) BP

def wageBase (w : Int) : Int := if w ≤ 0 then 0 else pos (w - contrib w - taxReduction)

def out (c : HouseholdLine) : Out :=
  let ws := c.adults.map (·.wages)
  let wageT := sumInts (ws.map fun w => taxOf (wageBase w))
  let selfT := sumInts (c.adults.map fun a => taxOf a.selfEmployment)
  let capT := taxOf (pos c.dividends + pos c.capitalGains)
  let rentT := taxOf (pos c.rentalIncome - divR .halfUp (pos c.rentalIncome * rentCosts) BP)
  let unsup :=
    ["contributions: the 2025 maximum base (член 16 (1): 1.010.464 a month, UJP 22.01.2025) applies to the year's pay taken as earned evenly; the minimum base (член 15) is not applied"] ++
    (if c.interest != 0 then ["interest: taken as deposit interest, not taxed (член 12 (1) 37), член 116); other interest (10 %) not distinguished"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: 10 % on the amount given as taxable income; contributions of the self-employed not modelled"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: the tax reduction also applies to pensions (член 10 (1)); pension income not modelled"] else [])
  Out.make c "MK" "MKD" (wageT + selfT + capT + rentT) (employeeSocial := sumInts (ws.map contrib))
    (detail := [Out.d "wageTax" wageT, Out.d "capitalIncomeTax" capT, Out.d "rentTax" rentT,
                Out.d "taxableIncome" (sumInts (ws.map wageBase)), Out.d "taxReduction" taxReduction,
                Out.dStr "note" "flat 10 % (член 11, 274/2022) on gross pay less 28 % contributions and the tax reduction"])
    (unsupported := unsup)

def country : Country :=
  { code := "MK", name := "North Macedonia (данок на личен доход, придонеси)", currency := "MKD", year := "2025",
    compute := out }

end MkTax
