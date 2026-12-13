import DmTax.Legacy
import TaxKernel.Global
import AmerCommon
import TaxKernel.WellFormed

/-! 2025 fix DM 2025-FIX-B17 (builder B17; research R20, errata "DM pit, 6, 15"): the resident scale is 15 / 25 / 35 % on the
chargeable income over the allowance of 30,000 (bands 20,000 and 50,000 over the allowance; IRD Dominica rates page,
an archived copy 26.8.2025; Deloitte Highlights 2026: in force since 1.1.2018) and the employee's Social Security is 6.75 % of
gross earnings up to 7,000 a month in 2025 (DSS official pages, captures 12.6.2025 and 16.10.2025; ceiling S.R.O. 22 of
2019). The1.x model keeps16/26/36% income-tax rates (Act9/2008); hw1 corrected its employee contribution to6.75%/7000 from DSS2025/2026 and SRO22/2019.
`out25` is its `out` (copied) with `sched25` and `ssMonth25`. Legacy mode (no `--global`) is the 1.x program. -/
namespace DmGlobal
open TaxKernel DmTax

/-- 15 / 25 / 35 % on the chargeable income after the allowance of 30,000. -/
def sched25 : Schedule := Schedule.ofList [(0, 1500), (20000, 2500), (50000, 3500)]

-- provenance: property (well-formedness of the parameter record)
theorem sched25_valid : TaxKernel.Schedule.wf sched25 = true := by decide

/-- Employee's Social Security 6.75 % of monthly insurable earnings up to 7,000 (DSS; S.R.O. 22 of 2019). -/
def ssMonth25 (m : Int) : Int := divR .down (675 * min (pos m) 7000) 10000

/-- Insurable earnings ceiling a month: Social Security (Collection of Contributions) Regulations, S.R.O. 5 of 1976
reg. 2 "insurable earnings" (ii), as amended by S.R.O. 22 of 2019 reg. 3 (b): "$6000" becomes "$7000" (in force 2019,
unchanged for 2026). -/
def ssInsurableMonth : Int := 7000

/-- Employee's Social Security rate in basis points: DSS table of contribution rates (December 2024 edition), "From
January 2026 6.75%" (employee); DSS Payment of Contributions page (13.12.2026): "6.75% of his gross income". -/
def ssEmployeeRate : Int := 675

/-- 2 Dec 2026: dividends of a resident individual from a resident company. Income Tax Act Chap. 67:01 s. 36 (1)
(the dividend is assessable income) and s. 63 (2) (held scan, read by OCR) as amended by Act 6 of 2018 s. 14
(official copy read 2 Dec 2026: «thirty per cent» and «thirty-five» become «twenty-five»): «(a) where the tax
payable by reason of the inclusion of dividend ... is payable at a rate of not more than [twenty-five] per cent, a tax
credit equal to the whole amount of the tax; (b) where ... payable at a rate greater than [twenty-five] per cent, a
tax credit equal to [twenty-five] per cent of the net dividend». The credit is taken as the lesser of the tax the
dividend adds and 25 % of the dividend (it is not set against tax on other income). The household's `dividends` are
read as dividends from a resident company, half to each of two adults. -/
def person25 (a : Adult) (dividend : Int := 0) : Person :=
  let w := pos a.wages
  -- Social Security (Collection of Contributions) Regulations, S.R.O. 5 of 1976 reg. 4 (1) with S.R.O. 22 of 2019: the
  -- contribution is the scheduled rate on the wages of each month up to 7,000; 6.75 % of 7,000 is 472.50, not rounded
  -- down to the dollar each month: the year's amount is rounded once.
  let ss := if a.age ≥ 16 && a.age < 65 then divR .down (ssEmployeeRate * perPeriod 12 (fun m => min (pos m) ssInsurableMonth) w) 10000 else 0
  let other := w + pos a.selfEmployment + pos a.pension
  let d := pos dividend
  let chargeable := pos (other + d - allowance)
  let gross := sched25.tax Rule.unitDown chargeable
  let added := gross - sched25.tax Rule.unitDown (pos (other - allowance))
  let credit := min added (d * 25 / 100)
  { ss := ss, chargeable := chargeable, tax := gross - credit }

def out25 (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let ps := c.adults.zipIdx.map fun (a, i) =>
    person25 a (if n == 2 then (if i == 0 then half1 c.dividends else half2 c.dividends) else if i == 0 then c.dividends else 0)
  let unsup :=
    (if c.dividends ≠ 0 then ["dividends: read as dividends of a resident company (s. 63 (2): credit of the whole tax up to the 25 % rate, otherwise 25 % of the dividend); dividends from abroad are not told apart"] else []) ++
    (if c.interest ≠ 0 || c.rentalIncome ≠ 0 || c.capitalGains ≠ 0 then
      ["interest, rents (residential rent exempt, s. 27A) and gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pension exemptions (s. 25(1)(jj),(kk), SRO 4/2009) not modelled"] else [])
  Out.make c "DM" "XCD" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.ss)))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map (·.chargeable))), Out.d "socialSecurity" (sumInts (ps.map (·.ss))),
      Out.dStr "note" "individual taxation; s. 47 allowance 30,000 (Act 6/2018); 15/25/35 % at 20,000/50,000 over the allowance (IRD Dominica rates page, in force since 1.1.2018); Social Security 6.75 % to 7,000/month (DSS; S.R.O. 22/2019)"])
    (unsupported := unsup ++ ["Social Security rate and ceiling as of the DSS pages (6.75 % employee in 2025); the self-employed contribution is a separate charge",
      "mortgage and other deductions (ss. 48-48C) need inputs"])

/-- The 1.x country with the resident scale 15 / 25 / 35 % and the employee's 6.75 % to 7,000 (2025 fix). -/
def country25 : Country := { DmTax.country with compute := out25, computeWith := fun _ c => out25 c }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched25.tax Rule.unitDown 20000 == 3000
#guard sched25.tax Rule.unitDown 50000 == 10500
#guard sched.tax Rule.unitDown 50000 == 11000
#guard ssMonth25 7000 == 472
#guard ssMonth25 9000 == 472
#guard DmTax.ssMonth 9000 == 472
-- provenance: statute (Income Tax Act Chap. 67:01 s. 63 (2) as amended by Act 6 of 2018 s. 14, law/ita_amd_act6_2018.txt: "twenty-five per cent" of the net dividend; scale 15/25/35 % over the allowance 30,000)
/- wages 100,003 and a dividend of 40,000: chargeable 140,003 - 30,000 = 110,003; gross 20,000 x 15 % + 30,000 x 25 % + 60,003 x 35 % = 3,000 + 7,500 + 21,001.05 = 31,501 (down);
   without the dividend 70,003: 3,000 + 7,500 + 20,003 x 35 % = 17,501 (down); tax the dividend adds 14,000; credit min(14,000, 25 % x 40,000 = 10,000) = 10,000; tax 31,501 - 10,000 = 21,501 -/
#guard (person25 {wages := 100003} 40000).tax == 21501
end DmGlobal

namespace DmGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model with the 2025 scale and employee rate of the 2025 fix (`ofCountry`). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end DmGlobal

-- B3 band statute tests: begin (expected values: marginal-band arithmetic on the band starts and rates printed in the saved official text, found by the build tools and reviewed by B3; not the model's output)
-- provenance: statute (law/ird_current_income_tax_rates_2026-11-26.html: "e Current Income Tax Rates Current Income Tax Rates Effective 1st January 2018, every resident individual, is entitled to the Resident Allowance of $30,000.00. On the chargeable income of every individual, unincorporated body of persons or trustees: Income Range 0 to 30,000 for every dollar on the first $30,000 no tax 30,001 to 50,000 for every dollar on the next $20,000 tax @ 15% 50,001", quoted; bands as printed: from 0: 15 %; from 20,000: 25 %; from 50,000: 35 %): exact ticks (rate x amount) at each band start - 1, the start, + 1 and 10 % above the top start
#guard DmGlobal.sched25.ticks 19999 == 29998500
#guard DmGlobal.sched25.ticks 20000 == 30000000
#guard DmGlobal.sched25.ticks 20001 == 30002500
#guard DmGlobal.sched25.ticks 49999 == 104997500
#guard DmGlobal.sched25.ticks 50000 == 105000000
#guard DmGlobal.sched25.ticks 50001 == 105003500
#guard DmGlobal.sched25.ticks 55000 == 122500000
-- B3 band statute tests: end
