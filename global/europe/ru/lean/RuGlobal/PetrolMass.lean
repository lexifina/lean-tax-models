import TaxKernel.Global2

/-! Federal Russia: gross petrol component in the supplied consumer basket.
Code181(1)(7),187(2)(1),193(1)(35)-(36),194(1); source packet:
owners/RU/PETROL_MASS_SOURCE.md. Existing consumption.sub states the fuel class;
existing massG supplies grams. No density or unspecified class is inferred.
Basket presentation is not the producer/importer's monthly settlement. -/
namespace RuGlobal.PetrolMass
open TaxKernel TaxKernel.Global

def rate (year : Nat) (sub : String) : Int :=
  if year == 2025 then
    -- 193(1)(36): «с 1 января по 31 декабря 2025 года ... 17 088 рублей за 1 тонну».
    if sub == "class5" then 17088 else
    -- 193(1)(35): «не соответствующий классу 5 ... 17 518 рублей за 1 тонну» (2025).
    if sub == "otherThanClass5" then 17518 else 0
  else if year == 2026 then
    -- 193(1)(36): «с 1 января по 31 декабря 2026 года ... 17 959 рублей за 1 тонну».
    if sub == "class5" then 17959 else
    -- 193(1)(35): «не соответствующий классу 5 ... 18 411 рублей за 1 тонну» (2026).
    if sub == "otherThanClass5" then 18411 else 0
  else 0

def measured (g : CanonGlobal) : List (Spend × SpendX) :=
  (consumptionX g).filter fun sx => sx.1.good == .petrol &&
    decide (sx.2.massG >= 0) && decide (rate g.year sx.2.sub > 0)

def mass (g : CanonGlobal) : Int := isum ((measured g).map (fun sx => sx.2.massG))

def charges (g : CanonGlobal) : List Charge :=
  if mass g <= 0 then [] else
  let weighted := isum ((measured g).map (fun sx => sx.2.massG * rate g.year sx.2.sub))
  -- One tonne = 1,000,000 grams; final basket presentation follows52(6):
  -- «50 копеек и более округляется до полного рубля».
  let due := (weighted + 500000) / 1000000
  [charge .excise "Акциз (автомобильный бензин, компонент потребления)" (mass g) id (fun _ => due)
    (event := "petrol measured mass") (bearer := .consumer)
    (statute := s!"НК РФ ст.181(1)(7),187(2)(1),193(1)(35)-(36),194(1): class5 {rate g.year "class5"}, otherThanClass5 {rate g.year "otherThanClass5"} RUB/tonne ({g.year}); measured grams; gross basket component, whole-RUB presentation per52(6)")]

def notes (g : CanonGlobal) : List String :=
  if mass g <= 0 then [] else
  ["5121 petrol: consumer-basket gross component from measured massG and explicit sub=class5 or otherThanClass5; weighted class amounts combined before whole-RUB presentation. Missing/invalid mass or class is unpriced; no density inferred. Producer/importer taxable events, monthly settlement under192/194(5), exemptions and deductions are not represented."]

end RuGlobal.PetrolMass
