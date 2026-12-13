import TaxKernel.World
import TaxKernel.WellFormed

/-!
# The Bahamas 2025: no income tax; National Insurance contribution of an employed person

Sources (Bahamas Laws On-line, laws.bahamas.gov.bs, point-in-time indexes at 2025-07-01; `bs/law/`):
* No income tax: the alphabetical index of Acts in force on 2025-07-01 (letter I) lists no income tax act, only the
  International Tax Cooperation Act and its orders (`lawsbs_index_bs_acts_I.html`); the Department of Inland
  Revenue's site lists VAT, real property tax, business licence and condo hotel taxes (official secondary).
* National Insurance (Contributions) Regulations (S.I. 68/1984 as revised to LRO 1/2017, `nic_regs_1984.pdf`):
  reg. 2 "basic wages" (wages for a normal period without overtime) and "insurable wage or income" = "the basic
  wage ... up to the wage ceiling set out in regulation 52"; reg. 52: "With effect from the 3rd day of January, 2011,
  the ceiling on insurable wages or income shall be $500 per week or $2,166 per month", "July 2nd, 2012: $600 per
  week or $2,600 per month", and from "July 2014 and every second year thereafter: To be determined based on the
  change in the Retail Price Index ... plus 2%".
* National Insurance (Contributions) (Amendment) Regulations, 2024 (S.I. No. 37 of 2024, in force 1 July 2024,
  `nic_regs_amend_2024.pdf`): Fifth Schedule: "Employed persons other than those in categories listed below: Basic
  wages 3.9 [employed person] 5.9 [employer] 9.8 [total]"; persons 65 and over not receiving retirement benefit
  3.4 / 5.4; reg. 23(1A): "a rate of contribution increase of one and one half percent on the rate of contribution
  set out in column 5 of the Fifth Schedule which shall be shared equally between the employer and employed person
  commencing the 1st day of July 2024". Employee rate in 2025: 3.9 % + 0.75 % = 4.65 %.

The National Insurance Board Contributions page publishes $810 weekly effective July 2024. Regulation 52
indexes the ceiling every second July. Under the 52-even-weeks annual convention this is $42,120 in 2025
($3,510 monthly equivalent). The Board publishes the weekly amount. Ages 60–64 at or below half the
ceiling and ages 65+ have retirement-benefit-dependent classes left uncomputed without that fact.
-/

namespace BsTax
open TaxKernel

def rate : Int := 465                 -- Fifth Schedule 3.9 % + reg. 23(1A) 0.75 %
def ceiling25 : Int := 810 * 52  -- Board weekly ceiling effective July 2024; 52 even weeks
def lastPrintedCeiling : Int := ceiling25  -- retained older public name for compatibility

def ni : Contribution := Contribution.flatCapped "nationalInsurance" rate ceiling25

-- provenance: property (well-formedness of the parameter record)
theorem ni_valid : TaxKernel.Contribution.wf ni = true := by decide

def out (c : HouseholdLine) : Out :=
  let s := sumInts (c.adults.map fun a => if a.age < 65 && !(a.age >= 60 && a.wages > 0 && a.wages <= 21060) then ni.amount a.wages else 0)
  let uns :=
    (if c.adults.any (fun a => a.wages > ceiling25) then
      ["NI ceiling $810 weekly effective July 2024 (National Insurance Board Contributions page; $42,120 annual equivalent = $3,510 monthly under 52-week convention and reg. 52): contributions capped there"] else [])
    ++ (if c.adults.any (fun a => a.age ≥ 65 ∧ a.wages > 0) then
      ["employed persons 65 and over: rate depends on receipt of retirement benefit (Fifth Schedule), not modelled"] else [])
    ++ (if c.adults.any (fun a => a.age >= 60 && a.age < 65 && a.wages > 0 && a.wages <= 21060) then
      ["employed persons aged 60–64 earning no more than half the published July 2024 wage ceiling: employee contribution depends on retirement-benefit receipt and is not computed for this household class"] else [])
    ++ (if c.adults.any (fun a => a.selfEmployment > 0) then
      ["self-employed persons' contributions (Fifth Schedule, income-based): on the 2300 line of the 2026 key, not in this line"] else [])
  Out.make c "BS" "BSD" 0 (employeeSocial := s)
    (detail := [Out.d "nationalInsurance" s,
      Out.dStr "note" "no income tax act in force (Bahamas Laws index at 2025-07-01); NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 3.9 % + reg. 23(1A) 0.75 %; ceiling $810 weekly effective July 2024 (National Insurance Board Contributions page; $42,120 annual equivalent under reg. 52)"])
    (unsupported := uns)

def country : Country :=
  { code := "BS", name := "The Bahamas (employed person)", currency := "BSD", year := "2025", compute := out }

-- provenance: statute (NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) and reg. 23(1)(d), (1A): employee 4.65 %; ages 65+ and the 60-64 class at or below half the $810 weekly ceiling (810*52/2 = 21060) excluded)
-- age 64, 21061: 21061*465/10000 = 979.3 -> 979; age 64, 21060: excluded -> 0; age 65, 30000: excluded -> 0 with the 65+ note
#guard (out { id := "t", adults := [{ age := 64, wages := 21061 }] }).employeeSocial == 979
#guard (out { id := "t", adults := [{ age := 64, wages := 21060 }] }).employeeSocial == 0
#guard (out { id := "t", adults := [{ age := 65, wages := 30000 }] }).employeeSocial == 0
#guard (out { id := "t", adults := [{ age := 65, wages := 30000 }] }).unsupported.length == 1
#guard (out { id := "t", adults := [{ age := 64, wages := 21060 }] }).unsupported.length == 1
#guard (out { id := "t", adults := [{ age := 59, wages := 21060 }] }).unsupported.length == 0

end BsTax
