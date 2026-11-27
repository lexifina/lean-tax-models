import TaxKernel.Global2

/-! Federal Russia, explicit counted tobacco classes in the consumer basket.
Code181(1)(5),187(2)(1),193(1)(21)-(22),194(1),52(6).
Original sources, dates, hashes and conditions: owners/RU/CIGAR_COUNT_SOURCE.md.
Existing quantity is items times1000. Only whole-item quantities are represented.
Gross component only; no producer/importer monthly liability or adjustments. -/
namespace RuGlobal.CigarCount
open TaxKernel TaxKernel.Global

def kind (sub : String) : Nat :=
  if sub == "cigar" then 1 else
  if sub == "cigarillo" || sub == "bidi" || sub == "kretek" then 2 else 0

def selected (g : CanonGlobal) (k : Nat) : List (Spend × SpendX) :=
  (consumptionX g).filter fun sx =>
    (g.year == 2025 || g.year == 2026) && sx.1.good == .tobaccoOther &&
    kind sx.2.sub == k && decide (sx.1.quantity >= 0) && sx.1.quantity % 1000 == 0

def units (g : CanonGlobal) (k : Nat) : Int :=
  isum ((selected g k).map (fun sx => sx.1.quantity / 1000))

def count (g : CanonGlobal) : Int := units g 1 + units g 2

def rate (year : Nat) (k : Nat) : Int :=
  if year == 2025 then
    -- 193(1)(21)-(22): «315 рублей за1штуку»; «4485 рублей за1000штук» (2025).
    if k == 1 then 315 else 4485
  else
    -- 193(1)(21)-(22): «351 рубль за1штуку»; «4992 рубля за1000штук» (2026).
    if k == 1 then 351 else 4992

def charges (g : CanonGlobal) : List Charge :=
  [1, 2].flatMap fun k =>
    let n := units g k
    if n <= 0 then [] else
    let amount := n * rate g.year k
    -- Class22 is quoted per1000items;52(6): «50копеек и более округляется».
    let due := if k == 1 then amount else (amount + 500) / 1000
    [charge .excise (if k == 1 then "Акциз (сигары, компонент потребления)" else
        "Акциз (сигариллы, биди, кретек, компонент потребления)") n id (fun _ => due)
      (event := if k == 1 then "cigar counted items" else "related tobacco counted items")
      (bearer := .consumer)
      (statute := s!"НК РФ ст.181(1)(5),187(2)(1),193(1)({if k == 1 then 21 else 22}),194(1): {rate g.year k} RUB/{if k == 1 then 1 else 1000} items ({g.year}); gross basket component; whole-RUB presentation per52(6)")]

def notes (g : CanonGlobal) : List String :=
  if count g <= 0 then [] else
  ["5121 counted tobacco: explicit sub=cigar/cigarillo/bidi/kretek and quantity=whole items times1000; each statutory class is aggregated before whole-RUB presentation. Other classes and absent/invalid/fractional-item quantities remain unpriced. Gross consumer-basket component only; producer/importer taxable events, monthly settlement, exemptions, deductions and monitoring adjustments are not represented."]

end RuGlobal.CigarCount
