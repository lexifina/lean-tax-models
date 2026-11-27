import TaxKernel.Global2

/-! Russia, federal excise component of the supplied consumer basket, 2025/2026.
Code 181(1)(8), 187(2)(1), 193(1)(37), 194(1); source packet:
owners/RU/DIESEL_MASS_SOURCE.md. No density is inferred. This component is not
producer/importer settlement under 179/182/192/194(5), nor a deduction calculation.
The basket's known physical mass is aggregated before whole-ruble presentation. -/
namespace RuGlobal.DieselMass
open TaxKernel TaxKernel.Global

def measured (g : CanonGlobal) : List (Spend × SpendX) :=
  (consumptionX g).filter fun sx => sx.1.good == .diesel && decide (sx.2.massG >= 0)

def mass (g : CanonGlobal) : Int := isum ((measured g).map (fun sx => sx.2.massG))

def rate (year : Nat) : Int :=
  -- 193(1)(37): «с 1 января по 31 декабря 2025 года включительно - 12 120 рублей за 1 тонну».
  if year == 2025 then 12120 else
  -- 425-ФЗ: «с 1 января по 31 декабря 2026 года включительно - 12 738 рублей за 1 тонну».
  if year == 2026 then 12738 else 0

def charges (g : CanonGlobal) : List Charge :=
  if rate g.year == 0 || mass g <= 0 then [] else
  let grams := mass g
  -- 52(6): «50 копеек и более округляется до полного рубля».
  -- One tonne = 1,000,000 grams. Aggregate before rounding, not per record.
  let due := (grams * rate g.year + 500000) / 1000000
  [charge .excise "Акциз (дизельное топливо, компонент потребления)" grams id (fun _ => due)
    (event := "diesel measured mass") (bearer := .consumer)
    (statute := s!"НК РФ ст.181(1)(8),187(2)(1),193(1)(37),194(1): {rate g.year} RUB/tonne ({g.year}); measured grams, aggregate basket component; whole-ruble presentation per52(6)")]

def notes (g : CanonGlobal) : List String :=
  if rate g.year == 0 || mass g <= 0 then [] else
  ["5121 diesel: gross component attributed to supplied consumer basket; known massG summed before whole-ruble presentation. Missing/invalid mass is unpriced; no density inferred. Producer/importer taxable events, monthly settlement under192/194(5), exemptions and deductions are not represented."]

end RuGlobal.DieselMass
