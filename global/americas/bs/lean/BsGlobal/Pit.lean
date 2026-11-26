import BsTax.Legacy
import TaxKernel.Global
import AmerCommon

/-! 2025 fix (2026-11-23, FIXES_2025.md bs, FINDINGS BS 2025-FIX-1; research errata "" BS pit, 16).
The National Insurance ceiling on insurable wages in 2025 was $3,510 a month ($810 a week), fixed by the biennial
adjustment of July 2024 under reg. 52 (RPI + 2 % every second year since July 2014), not the last printed $2,600 of
reg. 52: Deloitte Bahamas Highlights 2025 (updated January 2025) and 2026 (updated January 2026), both read:
employee 4.65 %, employer 6.65 %, ceiling BSD 3,510 a month / 810 a week since the July 2024 adjustment. The
vendored 1.x code is not edited: `outWith` is the 1.x `out` (BsTax/Basic.lean, copied; the `#guard`s below check that it
prints the 1.x line with the 1.x parameters) with the contribution, its ceiling note and the law note as parameters;
`country25` uses the $3,510 ceiling; legacy mode (no `--global`) is the 1.x program and keeps $2,600. -/

namespace BsGlobal
open TaxKernel TaxKernel.Global Lean

/-- BsTax.out with the contribution (`amount` of an adult's annual wages), the test for the ceiling note, the note and
the law note as parameters. -/
def outWith (amount : Int → Int) (above : Int → Bool) (aboveNote law : String) (c : Canon) : Out :=
  let s := sumInts (c.adults.map fun a => if a.age < 65 then amount a.wages else 0)
  let uns :=
    (if c.adults.any (fun a => above a.wages) then [aboveNote] else [])
    ++ (if c.adults.any (fun a => a.age ≥ 65 ∧ a.wages > 0) then
      ["employed persons 65 and over: rate depends on receipt of retirement benefit (Fifth Schedule), not modelled"] else [])
    ++ (if c.adults.any (fun a => a.selfEmployment > 0) then
      ["self-employed persons' contributions (Fifth Schedule, income-based) not modelled"] else [])
  Out.make c "BS" "BSD" 0 (employeeSocial := s)
    (detail := [Out.d "nationalInsurance" s,
      Out.dStr "note" law])
    (unsupported := uns)

def note1x : String :=
  "2025 ceiling on insurable wages (reg. 52: RPI + 2 % every second year since July 2014) not in an accessible text: contributions capped at the last printed ceiling ($2,600 a month), so they are understated above it"
def law1x : String :=
  "no income tax act in force (Bahamas Laws index at 2025-07-01); NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 3.9 % + reg. 23(1A) 0.75 %"

/-- The copy with the 1.x parameters prints the 1.x line. -/
def out1x (c : Canon) : Out := outWith BsTax.ni.amount (· > BsTax.lastPrintedCeiling) note1x law1x c
def hh (ws : List (Nat × Int × Int)) : Canon := { id := "t", adults := ws.map fun (a, w, s) => { age := a, wages := w, selfEmployment := s } }
#guard [hh [(40, 20000, 0)], hh [(40, 50000, 0)], hh [(40, 50000, 0), (70, 10000, 0)], hh [(30, 0, 5000)], hh [(40, 31200, 0), (50, 31201, 100)]].all
  fun c => (out1x c).toJson == (BsTax.out c).toJson

/-- 2025: the ceiling of July 2024, $3,510 a month. -/
def ceiling25 : Int := 3510 * 12
def ni25 : Contribution := Contribution.flatCapped "nationalInsurance" BsTax.rate ceiling25
def note25 : String :=
  "NI ceiling $3,510 a month (biennial adjustment of July 2024 under reg. 52; Deloitte Bahamas Highlights 2025 and 2026, secondary): contributions capped there"
def law25 : String :=
  "no income tax act in force (Bahamas Laws index at 2025-07-01); NI (Contributions) Regs Fifth Schedule (S.I. 37/2024) 3.9 % + reg. 23(1A) 0.75 %; ceiling $3,510 a month (July 2024 adjustment, reg. 52)"
def out25 (c : Canon) : Out := outWith ni25.amount (· > ceiling25) note25 law25 c

def country25 : Country :=
  { BsTax.country with compute := out25, computeWith := fun _ c => out25 c }

-- the fixed value: wages 50,000 a year: 4.65 % of 42,120 = 1,958 (1.x: of 31,200 = 1,450); below the old ceiling no change
#guard ni25.amount 50000 == 1958 && BsTax.ni.amount 50000 == 1450
#guard ni25.amount 30000 == BsTax.ni.amount 30000

/-- The 1.x model with the 2025 ceiling (`ofCountry country25`). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (base.pit args c)

end BsGlobal
