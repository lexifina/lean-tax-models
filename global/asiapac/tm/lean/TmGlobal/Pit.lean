import TmTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! 2025 fix TM 2025-FIX-B17 (builder B17; research R20 errata "tm pit, 4"): individuals' dividends are PIT income at 10 %
(Tax Code art. 184 (1) a) with art. 192 (1)); the 15 % of art. 172 (2) is the profit-tax rate on dividends received by
legal entities. The vendored 1.x code (TmTax/Basic.lean) is not edited: `out25` is its `out` (copied) with the dividend
rate `divRate25` (10 %). Legacy mode (no `--global`) is the 1.x program and keeps 15 %. -/
/-! Simplified-regime PIT handling generated from owners/TM/work/Pit_simplified.template.lean by owners/TM/generate_simplified_guard.py. -/
/-! Simplified-regime warning generated from owners/TM/work/Pit_warning.template.lean by owners/TM/generate_simplified_warning.py. -/
/-! Missing-base warning generated from owners/TM/work/Pit_basewarning.template.lean by owners/TM/generate_base_warning.py. -/
/-! Single-person allowance allocation generated from owners/TM/work/Pit_single_allowance.template.lean by owners/TM/generate_single_allowance.py. -/
namespace TmGlobal
open TaxKernel TmTax Lean

/-- art. 192 (1) 10 % on individuals' dividends (art. 184 (1) a)). -/
def divRate25 : Int := 1000

def out25 (c : HouseholdLine) : Out :=
  let bv? := c.int? "baseValue"
  let rows := (c.adults.zip (List.range c.adults.length)).map fun (a, i) =>
    let deps : Int := if i = 0 then (c.childrenUnder 18 : Int) else 0
    let ded := match bv? with | some bv => 12 * bv * (1 + deps) | none => 0
    let simpleRegime := boolField ((TaxKernel.K.«adults».arr c.raw)[i]?.getD Json.null) "simplifiedRegime"
    let base := pos (pos a.wages + (if simpleRegime then 0 else pos a.selfEmployment) - ded)
    (sched.tax Rule.unitHalfUp base, base)
  let earnTax := sumInts (rows.map (·.1))
  -- The supplied ordinary personal base is used once; dependent relief is not
  -- carried onto aggregate income because dependency facts are not encoded.
  let unusedPersonal : Int := match bv?, c.adults with
    | some bv, [a] =>
      let simpleRegime := boolField ((TaxKernel.K.«adults».arr c.raw)[0]?.getD Json.null) "simplifiedRegime"
      let ordinaryEarnings := pos a.wages + (if simpleRegime then 0 else pos a.selfEmployment)
      pos (12 * pos bv - ordinaryEarnings)
    | _, _ => 0
  let d := pos c.dividends
  let r := pos c.rentalIncome
  let k := pos c.capitalGains
  let dNet := pos (d - unusedPersonal)
  let rNet := pos (r - pos (unusedPersonal - d))
  let kNet := pos (k - pos (unusedPersonal - d - r))
  -- One taxpayer's common ordinary base is rounded once; component amounts
  -- are increments of that same rounded total. Multiple taxpayers remain
  -- on the existing aggregate convention pending recipient allocation.
  let single := c.adults.length == 1
  let earnBase := sumInts (rows.map (·.2))
  let divTax := if single then pct rate (earnBase + dNet) - earnTax else pct divRate25 d
  let rentTax := if single then pct rate (earnBase + dNet + rNet) - earnTax - divTax else pct rate r
  let cgTax := if single then pct rate (earnBase + dNet + rNet + kNet) - earnTax - divTax - rentTax else pct rate k
  Out.make c "TM" "TMT" (earnTax + divTax + rentTax + cgTax) (employeeSocial := 0)
    (detail := [Out.d "taxableIncome" (sumInts (rows.map (·.2))), Out.d "earningsTax" earnTax,
      Out.d "dividendTax" divTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "10 % (TC art. 192(1)); individuals' dividends 10 % (art. 184(1)(a), 192(1); art. 172(2) 15 % is the profit-tax rate of legal entities); deposit interest and pensions excluded (art. 187); no compulsory employee pension contribution (Social Protection Code)"])
    (unsupported := (if bv?.isNone then ["monthly deduction of one base value per person and per dependant (TC art. 188(1)(a),(g)) not applied: the tax-and-fee base value was not supplied as a number"] else []) ++
      ["dependants: children under 18 given to the first adult (art. 188(1)(g) allows either spouse)",
       (if c.adults.zipIdx.any (fun (_, i) => boolField ((TaxKernel.K.«adults».arr c.raw)[i]?.getD Json.null) "simplifiedRegime") then
          "simplified self-employment tax is not computed; mixed simplified and ordinary business income cannot be separated"
        else "self-employment taxed at 10 % on the given profit; the simplified regime for entrepreneurs (art. 200) not modelled"),
       "capital gains and rent taxed at 10 %",
       "text read from mejlis.gov.tm's consolidated version (amendments to 12 April 2025); dates of entry into force of that law not read"])

/-- The 1.x country with individuals' dividends at 10 % (2025 fix). -/
def country25 : Country := { TmTax.country with compute := out25, computeWith := fun _ c => out25 c }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out25 { id := "m", adults := [{ wages := 36000 }], dividends := 1000 }).incomeTax == 3700
#guard (TmTax.out { id := "m", adults := [{ wages := 36000 }], dividends := 1000 }).incomeTax == 3750
#guard (out25 { id := "m", adults := [{ wages := 36000 }] }).incomeTax == (TmTax.out { id := "m", adults := [{ wages := 36000 }] }).incomeTax
/- Statute check, art. 192(1) 10 % on individuals' dividends, rounding art. 193(4) (50 tenge and more up).
Two adults, no wages, dividends 123457: 123457 × 10 % = 12345.7, rounded 12346. -/
-- provenance: statute (Tax Code art. 184(1)(a), 192(1), 193(4); lawget turkmenistan-law kodeksler/salgytlar-bitewi-kanuny)
#guard (out25 { id := "m", adults := [{}, {}], dividends := 123457 }).incomeTax == 12346

/- Statute check, art. 188(1) monthly deduction of one base value in each month of the tax period, with art. 192(1) 10 %.
Single adult, wages 87653, baseValue 1234 a month: deduction 12 × 1234 = 14808; base 87653 − 14808 = 72845;
tax 7284.5, rounded 7285 (art. 193(4)). -/
-- provenance: statute (Tax Code art. 188(1) "salgyt döwrüniň her aýynda", 192(1), 193(4))
#guard (out25 { id := "m", adults := [{ wages := 87653 }], raw := Lean.Json.mkObj [("baseValue", Lean.toJson (1234 : Int))] }).incomeTax == 7285

/- Statute check, unused annual deduction carried to the same person's dividends (single taxpayer, one base).
Wages 10000, baseValue 1234, dividends 23456: deduction 12 × 1234 = 14808; wage base 0; unused 14808 − 10000 = 4808;
dividend base 23456 − 4808 = 18648; tax 1864.8, rounded 1865. -/
-- provenance: statute (Tax Code art. 188(1), 192(1), 193(4))
#guard (out25 { id := "m", adults := [{ wages := 10000 }], dividends := 23456, raw := Lean.Json.mkObj [("baseValue", Lean.toJson (1234 : Int))] }).incomeTax == 1865
end TmGlobal

namespace TmGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model with individuals' dividends at 10 % (`ofCountry`; 2025 fix). -/
def base : GlobalModel := GlobalModel.ofCountry country25

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

end TmGlobal
