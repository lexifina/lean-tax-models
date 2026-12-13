import BsTax.Legacy
import TaxKernel.Global
import AmerCommon
import TaxKernel.WellFormed

/-! 2025 fix (builder B15, 2026-11-23, FIXES_2025.md bs, FINDINGS BS 2025-FIX-1; research errata "reviewer R16" BS pit, 16).
The National Insurance Board Contributions page states "up to the insurable wage ceiling of $810 (effective July 2024)".
Reg. 52 indexes that weekly ceiling every second July. Under the 52-even-weeks model convention, $810 per week is
$42,120 per year or $3,510 per month; the Board page publishes the weekly figure, not a monthly amount.
S.I. 37/2024 Fifth Schedule and reg. 23(1A) give employee 4.65 % and employer 6.65 % for the ordinary class. The
default 1.x code now uses the same published 2025 ceiling and retirement-benefit-class limitation; `outWith`
shares that 1.x calculation shape (the `#guard` below compares the two implementations). `country25` retains its
separate $3,510 monthly-equivalent ceiling; 2026 uses a separate uncomputed NI module. -/

namespace BsGlobal
open TaxKernel TaxKernel.Global Lean

/-- BsTax.out with the contribution (`amount` of an adult's annual wages), the test for the ceiling note, the note and
the law note as parameters. -/
def outWith (amount : Int → Int) (above : Int → Bool) (aboveNote law : String) (c : HouseholdLine) : Out :=
  -- S.I. 37/2024 reg. 23(1)(d) and Fifth Schedule distinguish low-wage
  -- retirement-benefit recipients aged 60–64. The July 2024 Board ceiling
  -- is $810 weekly; half is $21,060 annually for evenly spread wages.
  let s := sumInts (c.adults.map fun a =>
    if a.age < 65 && !(a.age >= 60 && a.wages > 0 && a.wages <= 21060)
    then amount a.wages else 0)
  let uns :=
    (if c.adults.any (fun a => above a.wages) then [aboveNote] else [])
    ++ (if c.adults.any (fun a => a.age ≥ 65 ∧ a.wages > 0) then
      ["employed persons 65 and over: rate depends on receipt of retirement benefit (Fifth Schedule), not modelled"] else [])
    ++ (if c.adults.any (fun a => a.age >= 60 && a.age < 65 && a.wages > 0 && a.wages <= 21060) then
      ["employed persons aged 60–64 earning no more than half the published July 2024 wage ceiling: employee contribution depends on retirement-benefit receipt and is not computed for this household class"] else [])
    ++ (if c.adults.any (fun a => a.selfEmployment > 0) then
      ["self-employed persons' contributions (Fifth Schedule, income-based): on the 2300 line of the 2026 key, not in this line"] else [])
  Out.make c "BS" "BSD" 0 (employeeSocial := s)
    (detail := [Out.d "nationalInsurance" s,
      Out.dStr "note" law])
    (unsupported := uns)

def note1x : String :=
  "NI ceiling $810 weekly effective July 2024 (National Insurance Board Contributions page; $42,120 annual equivalent = $3,510 monthly under 52-week convention and reg. 52): contributions capped there"
def law1x : String :=
  "no income tax act in force (Bahamas Laws index at 2025-07-01); NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 3.9 % + reg. 23(1A) 0.75 %; ceiling $810 weekly effective July 2024 (National Insurance Board Contributions page; $42,120 annual equivalent under reg. 52)"

/-- The copy with the 1.x parameters prints the 1.x line. -/
def out1x (c : HouseholdLine) : Out := outWith BsTax.ni.amount (· > BsTax.ceiling25) note1x law1x c
def hh (ws : List (Nat × Int × Int)) : HouseholdLine := { id := "t", adults := ws.map fun (a, w, s) => { age := a, wages := w, selfEmployment := s } }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard [hh [(40, 20000, 0)], hh [(40, 50000, 0)], hh [(40, 50000, 0), (70, 10000, 0)], hh [(30, 0, 5000)], hh [(40, 31200, 0), (50, 31201, 100)], hh [(60, 20000, 0)], hh [(64, 21060, 0)]].all
  fun c => (out1x c).toJson == (BsTax.out c).toJson

/-- 2025: the ceiling of July 2024, $3,510 a month. -/
def ceiling25 : Int := 3510 * 12
def ni25 : Contribution := Contribution.flatCapped "nationalInsurance" BsTax.rate ceiling25

-- provenance: property (well-formedness of the parameter record)
theorem ni25_valid : TaxKernel.Contribution.wf ni25 = true := by decide
def note25 : String :=
  "NI ceiling $810 weekly effective July 2024 (National Insurance Board Contributions page; $42,120 annual equivalent = $3,510 monthly under 52-week convention and reg. 52): contributions capped there"
def law25 : String :=
  "no income tax act in force (Bahamas Laws index at 2025-07-01); NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 3.9 % + reg. 23(1A) 0.75 %; ceiling $810 weekly effective July 2024 (National Insurance Board Contributions page; $42,120 annual equivalent under reg. 52)"
def out25 (c : HouseholdLine) : Out := outWith ni25.amount (· > ceiling25) note25 law25 c

def country25 : Country :=
  { BsTax.country with compute := out25, computeWith := fun _ c => out25 c }

-- Both 2025 paths now use 4.65 % of 42,120 = 1,958 above the ceiling; lower wages retain the same amount.
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ni25.amount 50000 == 1958 && BsTax.ni.amount 50000 == 1958
#guard ni25.amount 30000 == BsTax.ni.amount 30000

/-- The 1.x model with the 2025 ceiling (`ofCountry country25`). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

-- provenance: statute (NI (Contributions) Regs Fifth Schedule (S.I. 37/2024), reg. 23(1)(d), (1A): employee 4.65 %; 65+ and the 60-64 class at or below 810*52/2 = 21060 excluded)
-- age 64, 21061: 21061*465/10000 = 979.3 -> 979; age 64, 21060 -> 0 (60-64 note); age 65, 30000 -> 0 (65+ note); age 59, 21060: 979.29 -> 979
#guard (out25 { id := "t", adults := [{ age := 64, wages := 21061 }] }).employeeSocial == 979
#guard (out25 { id := "t", adults := [{ age := 64, wages := 21060 }] }).employeeSocial == 0
#guard (out25 { id := "t", adults := [{ age := 59, wages := 21060 }] }).employeeSocial == 979
#guard (out25 { id := "t", adults := [{ age := 65, wages := 30000 }] }).employeeSocial == 0
#guard (out25 { id := "t", adults := [{ age := 65, wages := 30000 }] }).unsupported.length == 1
#guard (out25 { id := "t", adults := [{ age := 64, wages := 21060 }] }).unsupported.length == 1
#guard (out25 { id := "t", adults := [{ age := 64, wages := 21061 }] }).unsupported.length == 0

end BsGlobal
