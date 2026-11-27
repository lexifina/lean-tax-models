import ZaTax.Basic

/-! # South Africa 2026: normal tax on individuals, 2027 year of assessment (1 March 2026 - 28 February 2027)

The 2026 calendar key uses the 2027 assessment period. Act 3 of 2026 s. 2(3)(a) and Schedule I para. 1
apply to assessment years commencing on or after 1 March 2025. The Income Tax Act s. 6(2) rebates are
as amended by Act 19 of 2023 s. 3. B34-2026 proposals are not reflected pending enactment. -/

namespace ZaGlobal.Y2026.Pit
open TaxKernel

/-- Act 3 of 2026 s. 2(3)(a), Schedule I para. 1; the same enacted bands cover both calendar keys. -/
def sched26 : Schedule :=
  ZaTax.sched

/-- Income Tax Act s. 6(2)(a)–(c), as substituted by Act 19 of 2023 s. 3(1). -/
def rebate26 (age : Nat) : Int := ZaTax.rebate age

def personTax26 (age : Nat) (ti : Int) : Int := pos (sched26.tax Rule.unitDown (pos ti) - rebate26 age)

#guard personTax26 40 95750 = 0 ∧ personTax26 40 95756 > 0
#guard personTax26 65 148217 = 0 ∧ personTax26 65 148223 > 0
#guard personTax26 75 165689 = 0 ∧ personTax26 75 165695 > 0
#guard personTax26 40 1878600 - personTax26 40 1817000 = 27720

def out26 (c : Canon) : Out :=
  let n : Int := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let tis := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    (a.age, ZaTax.personTI a (share c.interest i) (share c.rentalIncome i))
  let it := sumInts (tis.map fun (age, ti) => personTax26 age ti)
  let dt := divR .down (ZaTax.dividendsTaxRate * c.dividends) BP
  let ss := sumInts (c.adults.map fun a => ZaTax.uif.amount a.wages)
  Out.make c "ZA" "ZAR" it (surtaxes := [("dividendsTax", dt)]) (employeeSocial := ss)
    (detail := [Out.d "taxableIncome" (sumInts (tis.map (·.2))),
      Out.d "taxBeforeCredits" (sumInts (tis.map fun (_, ti) => sched26.tax Rule.unitDown (pos ti)))])
    (unsupported := (if c.capitalGains ≠ 0 then ["capital gains (Eighth Schedule inclusion and annual exclusion) not modelled"] else []) ++
      (if c.pensionContributions ≠ 0 then ["retirement-fund contribution deduction (s. 11F) not modelled"] else []) ++
      ["medical scheme fees tax credit (s. 6A/6B): no contract input",
       "2027 year of assessment: uses the enacted schedule and rebates; the rates and rebates proposed in B34-2026 are not applied (at Introduction on 2026-11-27)",
       "2027 year: interest exemption (R23 800 / R34 500), UIF ceiling (R212 544) and dividends tax rate (20 %) not read for 2027; 2026-year values kept"])

def k26 : Country :=
  { ZaTax.country with
    name := "South Africa (2027 year of assessment)", year := "2026", compute := out26
    computeWith := fun _ c => out26 c }

def evidence : String :=
  "2027 year of assessment (1.3.2026-28.2.2027): Act 3 of 2026 s. 2(3)(a), Schedule I para. 1 (18 % through R237 100; 45 % over R1 817 000); Income Tax Act s. 6(2)(a)-(c) as amended by Act 19 of 2023 s. 3 (rebates R17 235 / R9 444 / R3 145). B34-2026 rates and rebates are not applied pending enactment."

def h1 : Canon := { id := "h", adults := [{ age := 40, wages := 500000, selfEmployment := 0, pension := 0 }] }
#guard (k26.computeWith [] h1).incomeTax = 100272
#guard (ZaTax.country.computeWith [] h1).incomeTax = 100272

end ZaGlobal.Y2026.Pit
