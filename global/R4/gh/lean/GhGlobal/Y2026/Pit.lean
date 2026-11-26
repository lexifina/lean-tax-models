import GhTax.Legacy

/-! # Ghana 2026: income tax of a resident individual, year of assessment 2026

Income Tax (Amendment) Act, 2026 (Act 1178), as published by the GRA PAYE page (official secondary; the Act's text was
not read:; pit): from 1 September 2026 the annual resident bands are first 7 056 at 0 %, next
960 at 5 %, next 1 200 at 10 %, next 34 800 at 17.5 %, next 192 000 at 25 %, next 363 984 at 30 %, above 600 000 at
35 % ("Year of Assessment 2026 | Chargeable Income GH¢ | Rate % | First | 7,056.00 | – | Next | 960.00 | 5.00").
January-August 2026 is not stated: the 2025 bands (Act 1111, `GhTax.schedExplicit` or the chain reading) are taken.
reading (BUILD_PROGRESS): PAYE is monthly (Act 896 s. 116) on bands that are the annual bands / 12, so with
equal monthly pay the year's tax is 8/12 of the 2025 table's tax plus 4/12 of the 2026 table's tax on the chargeable
income (rounded down). SSNIT 5.5 % (Act 766 s. 3) and the Fifth Schedule reliefs are kept (not re-read for 2026). -/

namespace GhGlobal.Y2026.Pit
open TaxKernel GhTax

def sched26 : Schedule :=
  Schedule.ofList [(0, 0), (7056, 500), (8016, 1000), (9216, 1750), (44016, 2500), (236016, 3000), (600000, 3500)]
/- The printed "Next" chain ends at 600 000: 7 056 + 960 + 1 200 + 34 800 + 192 000 + 363 984. -/
#guard 7056 + 960 + 1200 + 34800 + 192000 + 363984 = 600000

/-- One person: the 1.x person (2025 bands) and the 2026 bands on the same chargeable income, 8/12 and 4/12. -/
def person26 (chain : Bool) (a : Adult) (relief : Int) : Person :=
  let p := person chain a relief
  { p with tax := (8 * p.tax + 4 * sched26.tax Rule.unitDown p.chargeable) / 12 }

def out26 (c : Canon) : Out :=
  let chain := (c.str? "gh1111Reading").getD "" == "next"
  let inSchool := Int.ofNat (min ((c.int? "childrenInSchool").getD 0).toNat reliefEducationMax)
  let kids := c.childrenUnder 18
  let spouseDependant := match c.adult2? with
    | some b => c.married && b.wages + b.selfEmployment ≤ 0
    | none => false
  let r1 := (if spouseDependant || kids ≥ 2 then reliefFamily else 0) + reliefEducation * inSchool +
            (if c.adult1.age ≥ 60 then reliefAged else 0)
  let p1 := person26 chain c.adult1 r1
  let ps := p1 :: (match c.adult2? with
    | some b => [person26 chain b (if b.age ≥ 60 then reliefAged else 0)]
    | none => [])
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 then ["interest, dividends and rents: final withholding not modelled"] else []) ++
    (if c.capitalGains ≠ 0 then ["gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled (exempt from SSNIT, Act 766 s. 89(2))"] else [])
  Out.make c "GH" "GHS" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.ssnit)))
    (detail := [Out.d "chargeableIncome" (sumInts (ps.map (·.chargeable))), Out.d "reliefs" (sumInts (ps.map (·.relief))),
      Out.dStr "reading" "2026: 8/12 of the Act 1111 bands (January-August) + 4/12 of the Act 1178 bands (from 1 September 2026, GRA PAYE page)",
      Out.dStr "note" "individual taxation; SSNIT 5.5 % exempt (Act 766 s. 89); Fifth Schedule reliefs (spouse/children 200, aged 200, education 200 per child up to 3)"])
    (unsupported := unsup ++ ["education relief needs input childrenInSchool (default 0)", "disability and dependant-relative reliefs need inputs not in the contract",
      "business income taxed on the same scale without business deductions",
      "2026: Act 1178 bands from the GRA PAYE page (Act text not read); January-August taken at the 2025 bands; SSNIT rate and reliefs not re-read"])

def k26 : Country := { GhTax.country with year := "2026", compute := out26, computeWith := fun _ c => out26 c }

def evidence : String :=
  "Income Tax (Amendment) Act, 2026 (Act 1178) bands from 1 September 2026 (GRA PAYE page, official secondary: B): 2026 = 8/12 x Act 1111 bands + 4/12 x Act 1178 bands; SSNIT 5.5 % and reliefs kept (not re-read); Y2026/Pit.lean"

/- Guards. Chargeable income 50 000 GHS (self-employment, no SSNIT, no reliefs): 2025 table 5 % x 1 320 + 10 % x
1 560 + 17.5 % x 38 000 + 25 % x 3 240 = 66 + 156 + 6 650 + 810 = 7 682; 2026 table 48 + 120 + 6 090 + 25 % x 5 984 =
1 496 -> 7 754; year 2026 = (8 x 7 682 + 4 x 7 754) / 12 = 7 706. -/
#guard sched.tax Rule.unitDown 50000 = 7682
#guard sched26.tax Rule.unitDown 50000 = 7754
#guard (8 * 7682 + 4 * 7754) / 12 = 7706
def h1 : Canon := { id := "a", adults := [{ age := 40, selfEmployment := 50000 }] }
#guard (k26.computeWith [] h1).incomeTax = 7706
#guard (GhTax.country.computeWith [] h1).incomeTax = 7682
/- Below 5 880 nothing is due in either year; at 7 000 the 2025 table charges 5 % x 1 120 = 56 and the 2026 table 0:
(8 x 56) / 12 = 37. -/
def h0 : Canon := { id := "a", adults := [{ age := 40, selfEmployment := 7000 }] }
#guard (k26.computeWith [] h0).incomeTax = 37
#guard (GhTax.country.computeWith [] h0).incomeTax = 56

end GhGlobal.Y2026.Pit
