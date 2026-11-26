import LyTax.Legacy
import TaxKernel.Global

/-! 2025 fix (2026-11-23; FIXES_2025.md ly, RESEARCH_ERRATA.md "ly pit, 1" correction row).
The Jihad tax (Law 44/1970) was declared unconstitutional by the Supreme Court (constitutional challenge 5/64 J.,
3.2.2025) and cancelled by Minister of Finance directive 380/33 of 14.7.2025, prospectively, for salaries and company
profits (EY tax alert 5.8.2025; secondary, the ruling and the directive were not read). The 1.x PIT (vendored
LyTax, not edited) charges it on the whole year's wages and pensions. `out25` is the 1.x `out` (LyTax/Basic.lean,
copied) with the Jihad tax on the pay of January-June 2025 only (the monthly July pay falls due after 14.7.2025):
six twelfths of the 1.x annual amount, at the band of the monthly pay as in the 1.x. Legacy mode (no `--global`) is the
1.x program and keeps the whole year. -/
namespace LyGlobal
open TaxKernel LyTax

/-- The Jihad tax on salaries or pensions (Law 44/1970 art. 2 أولاً: 1 / 2 / 3 % of the whole monthly income) for
`months` of the 12 equal months of `annual`, at the band of the monthly pay as `LyTax.jihad`; 12 months is
`LyTax.jihad`. -/
def jihadMonths (months annual : Int) : Int :=
  let m := pos annual / 12
  if m ≤ 0 then 0 else if m ≤ 50 then pos annual * months / 1200
  else if m ≤ 100 then pos annual * 2 * months / 1200 else pos annual * 3 * months / 1200

/-- 2025: the pay of January-June (directive 380/33 of 14.7.2025). -/
def jihad25 (annual : Int) : Int := jihadMonths 6 annual

def noteJihad25 : String :=
  "Jihad tax (Law 44/1970 art. 2 أولاً) on the pay of January-June 2025 only: ruled unconstitutional (Supreme Court, challenge 5/64 J., 3.2.2025) and cancelled from 14.7.2025 by Minister of Finance directive 380/33 (EY alert 5.8.2025, secondary); the July pay is taken as paid after 14.7.2025"

def out25 (c : Canon) : Out :=
  let kids := c.childrenUnder 18
  let a1 := c.adult1
  let t1 := workTax a1.wages (exemption c.married kids)
  let t2 := match c.adult2? with | some a => workTax a.wages (exemption c.married 0) | none => 0
  let jh := sumInts (c.adults.map fun a => jihad25 a.wages + jihad25 a.pension)
  let intTax := pos c.interest * 5 / 100
  let ss := sumInts (c.adults.map fun a => ssEmployee a.wages + solidarity a.wages)
  Out.make c "LY" "LYD" (t1 + t2 + intTax) (surtaxes := [("jihadTax", jh)]) (employeeSocial := ss)
    (detail := [Out.d "workIncomeTax" (t1 + t2), Out.d "interestTax" intTax])
    (unsupported := ["trade, craft and professional income (art. 35 أ-ج) not modelled; rents and dividends not modelled",
      "post-2016 amendments not verified (source: the Tax Authority's 2016 encyclopaedia)",
      noteJihad25,
      "pensions: income-tax treatment not read (jihad tax applied)"])

/-- The 1.x country with the 2025 Jihad tax fix. -/
def country25 : Country := { LyTax.country with compute := out25, computeWith := fun _ c => out25 c }

-- 12 months is the 1.x annual Jihad tax, at every band edge
#guard [0, 600, 601, 1200, 1201, 1212, 24000, 120000, 120001].all fun x => jihadMonths 12 x == LyTax.jihad x
-- 2025: half the 1.x amount: 24 000 a year (2 000 a month, 3 %) 720 -> 360; 1 200 of pension (100 a month, 2 %) 24 -> 12
#guard jihad25 24000 == 360 ∧ LyTax.jihad 24000 == 720
#guard jihad25 1200 == 12 ∧ LyTax.jihad 1200 == 24
def hJ : Canon := { id := "a", adults := [{ age := 40, wages := 24000, pension := 1200 }] }
-- the income tax, social contributions and detail are the 1.x ones; only the Jihad surtax is halved (744 -> 372)
#guard (country25.computeWith [] hJ).incomeTax == (LyTax.country.computeWith [] hJ).incomeTax
#guard (country25.computeWith [] hJ).employeeSocial == (LyTax.country.computeWith [] hJ).employeeSocial
#guard (country25.computeWith [] hJ).surtaxes == [("jihadTax", 372)] ∧ (LyTax.country.computeWith [] hJ).surtaxes == [("jihadTax", 744)]
end LyGlobal
