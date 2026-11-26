import TmTax.Legacy
import TaxKernel.Global

/-! 2025 fix TM 2025-FIX-B17 (errata "tm pit, 4"): individuals' dividends are PIT income at 10 %
(Tax Code art. 184 (1) a) with art. 192 (1)); the 15 % of art. 172 (2) is the profit-tax rate on dividends received by
legal entities. The vendored 1.x code (TmTax/Basic.lean) is not edited: `out25` is its `out` (copied) with the dividend
rate `divRate25` (10 %). Legacy mode (no `--global`) is the 1.x program and keeps 15 %. -/
namespace TmGlobal
open TaxKernel TmTax

/-- art. 192 (1) 10 % on individuals' dividends (art. 184 (1) a)). -/
def divRate25 : Int := 1000

def out25 (c : Canon) : Out :=
  let bv? := c.int? "baseValue"
  let rows := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    let deps : Int := if i = 0 then (c.childrenUnder 18 : Int) else 0
    let ded := match bv? with | some bv => 12 * bv * (1 + deps) | none => 0
    let base := pos (pos a.wages + pos a.selfEmployment - ded)
    (sched.tax Rule.unitHalfUp base, base)
  let earnTax := sumInts (rows.map (·.1))
  let divTax := pct divRate25 (pos c.dividends)
  let rentTax := pct rate (pos c.rentalIncome)
  let cgTax := pct rate (pos c.capitalGains)
  Out.make c "TM" "TMT" (earnTax + divTax + rentTax + cgTax) (employeeSocial := 0)
    (detail := [Out.d "taxableIncome" (sumInts (rows.map (·.2))), Out.d "earningsTax" earnTax,
      Out.d "dividendTax" divTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "10 % (TC art. 192(1)); individuals' dividends 10 % (art. 184(1)(a), 192(1); art. 172(2) 15 % is the profit-tax rate of legal entities); deposit interest and pensions excluded (art. 187); no compulsory employee pension contribution (Social Protection Code)"])
    (unsupported := (if bv?.isNone then ["monthly deduction of one base value per person and per dependant (TC art. 188(1)(a),(g)) not applied: the 2025 base value was not reached"] else []) ++
      ["dependants: children under 18 given to the first adult (art. 188(1)(g) allows either spouse)",
       "self-employment taxed at 10 % on the given profit; the simplified regime for entrepreneurs (art. 200) not modelled",
       "capital gains and rent taxed at 10 %",
       "text read from mejlis.gov.tm's consolidated version (amendments to 12 April 2025); dates of entry into force of that law not read"])

/-- The 1.x country with individuals' dividends at 10 % (2025 fix). -/
def country25 : Country := { TmTax.country with compute := out25, computeWith := fun _ c => out25 c }

#guard (out25 { id := "m", adults := [{ wages := 36000 }], dividends := 1000 }).incomeTax == 3700
#guard (TmTax.out { id := "m", adults := [{ wages := 36000 }], dividends := 1000 }).incomeTax == 3750
#guard (out25 { id := "m", adults := [{ wages := 36000 }] }).incomeTax == (TmTax.out { id := "m", adults := [{ wages := 36000 }] }).incomeTax
end TmGlobal

namespace TmGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model with individuals' dividends at 10 % (`ofCountry`; 2025 fix). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : Canon) : Int := jsonIncomeTax (base.pit args c)

end TmGlobal
