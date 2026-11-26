import DmTax.Legacy
import TaxKernel.Global
import AmerCommon

/-! 2025 fix DM 2025-FIX-B17 (errata "DM pit, 6, 15"): the resident scale is 15 / 25 / 35 % on the
chargeable income over the allowance of 30,000 (bands 20,000 and 50,000 over the allowance; IRD Dominica rates page,
copy of 26.8.2025; Deloitte Highlights 2026: in force since 1.1.2018) and the employee's Social Security is 6.75 % of
gross earnings up to 7,000 a month in 2025 (DSS official pages, captures 12.6.2025 and 16.10.2025; ceiling S.R.O. 22 of
2019). The1.x model keeps16/26/36% income-tax rates (Act9/2008); hw1 corrected its employee contribution to6.75%/7000 from DSS2025/2026 and SRO22/2019.
`out25` is its `out` (copied) with `sched25` and `ssMonth25`. Legacy mode (no `--global`) is the 1.x program. -/
namespace DmGlobal
open TaxKernel DmTax

/-- 15 / 25 / 35 % on the chargeable income after the allowance of 30,000. -/
def sched25 : Schedule := Schedule.ofList [(0, 1500), (20000, 2500), (50000, 3500)]

/-- Employee's Social Security 6.75 % of monthly insurable earnings up to 7,000 (DSS; S.R.O. 22 of 2019). -/
def ssMonth25 (m : Int) : Int := divR .down (675 * min (pos m) 7000) 10000

def person25 (a : Adult) : Person :=
  let w := pos a.wages
  let ss := if a.age ≥ 16 && a.age < 65 then perPeriod 12 ssMonth25 w else 0
  let assessable := w + pos a.selfEmployment + pos a.pension
  let chargeable := pos (assessable - allowance)
  { ss := ss, chargeable := chargeable, tax := sched25.tax Rule.unitDown chargeable }

def out25 (c : Canon) : Out :=
  let ps := c.adults.map person25
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["interest, dividends, rents (residential rent exempt, s. 27A) and gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pension exemptions (s. 25(1)(jj),(kk), SRO 4/2009) not modelled"] else [])
  Out.make c "DM" "XCD" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.ss)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.chargeable))), Out.d "socialSecurity" (sumInts (ps.map (·.ss))),
      Out.dStr "note" "individual taxation; s. 47 allowance 30,000 (Act 6/2018); 15/25/35 % at 20,000/50,000 over the allowance (IRD Dominica rates page, in force since 1.1.2018); Social Security 6.75 % to 7,000/month (DSS; S.R.O. 22/2019)"])
    (unsupported := unsup ++ ["Social Security rate and ceiling as of the DSS pages (6.75 % employee in 2025); the self-employed contribution is a separate charge",
      "mortgage and other deductions (ss. 48-48C) need inputs"])

/-- The 1.x country with the resident scale 15 / 25 / 35 % and the employee's 6.75 % to 7,000 (2025 fix). -/
def country25 : Country := { DmTax.country with compute := out25, computeWith := fun _ c => out25 c }

#guard sched25.tax Rule.unitDown 20000 == 3000
#guard sched25.tax Rule.unitDown 50000 == 10500
#guard sched.tax Rule.unitDown 50000 == 11000
#guard ssMonth25 7000 == 472
#guard ssMonth25 9000 == 472
#guard DmTax.ssMonth 9000 == 472
end DmGlobal

namespace DmGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model with the 2025 scale and employee rate of the 2025 fix (`ofCountry`). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (base.pit args c)

end DmGlobal
