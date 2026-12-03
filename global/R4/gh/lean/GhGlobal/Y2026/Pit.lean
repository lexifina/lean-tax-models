import GhTax.Legacy

/-! # Ghana 2026: income tax of a resident individual, year of assessment 2026

Income Tax (Amendment) Act, 2026 (Act 1178), as published by the GRA PAYE page (official secondary; the Act's text was
not read:; pit): from 1 September 2026 the annual resident bands are first 7 056 at 0 %, next
960 at 5 %, next 1 200 at 10 %, next 34 800 at 17.5 %, next 192 000 at 25 %, next 363 984 at 30 %, above 600 000 at
35 % ("Year of Assessment 2026 | Chargeable Income GH¢ | Rate % | First | 7,056.00 | – | Next | 960.00 | 5.00").
January-August 2026 is not stated: the 2025 bands (Act 1111, `GhTax.schedExplicit` or the chain reading) are taken.
reading (BUILD_PROGRESS): PAYE is monthly (Act 896 s. 116) on bands that are the annual bands / 12, so with
equal monthly pay the year's tax is 8/12 of the 2025 table's tax plus 4/12 of the 2026 table's tax on the chargeable
income (rounded down).

Act 766 s. 3(1) says a worker contributes “five and half per centum of salary for the period”; s. 63(3)
says the first-tier “maximum contribution shall not exceed thirteen and half per centum of a maximum amount”. Held
official Parliament scan (Act issued 12 December 2008; retrieved 2026-11-26; URL
https://repository.parliament.gh/bitstreams/216d5fba-5a4c-4114-bd24-82bac2202d81/download; SHA-256
b6d33af177a4b1b2f91a8346fc3bc88c6e990e22fcca93a94e745dcc85830e86). The
official SSNIT notice issued 13 January 2026 says the 2026 maximum insurable earnings increased “from GHS 61,000.00 to
GHS 69,000.00” and is “In effect, from 1 January 2026” (official PDF URL
https://www.ssnit.org.gh/wp-content/uploads/2026/01/Public-Notice-Min-Max-Insurable.pdf; retrieved 2026-11-26;
SHA-256 71df42f118d1f7aefa135d3aa57c4ab6a846e0298cc1a8f3af506785bba756ba). The worker contribution is capped on
monthly salary at that 2026 MIE. The annual `wages` input is divided into 12 equal monthly periods. Basic-salary
components and worker membership or transition-exemption status are not inputs.

The 2025 key caps monthly insurable earnings at GHS 61,000 (`GhTax.mie25`, SSNIT notice of 13 Jan 2026 "from GHS
61,000.00 to GHS 69,000.00"; NPRA Annual Report 2025 p. 16); the 2026 key applies the GHS 69,000 MIE effective
1 January 2026 (`mie26`). -/

namespace GhGlobal.Y2026.Pit
open TaxKernel GhTax

def sched26 : Schedule :=
  Schedule.ofList [(0, 0), (7056, 500), (8016, 1000), (9216, 1750), (44016, 2500), (236016, 3000), (600000, 3500)]
/- The printed "Next" chain ends at 600 000: 7 056 + 960 + 1 200 + 34 800 + 192 000 + 363 984. -/
#guard 7056 + 960 + 1200 + 34800 + 192000 + 363984 = 600000

/-- 2026 MIE: the official SSNIT notice says “GHS 69,000.00” and “In effect, from 1 January 2026”. -/
def mie26 : Int := 69000

/-- One person: employee contribution on monthly salary capped by the 2026 MIE, then 8/12 and 4/12 tax schedules. -/
def person26 (chain : Bool) (a : Adult) (relief : Int) : Person :=
  let w := pos a.wages
  let ssnit := pct ssnitRate (min w (12 * mie26))
  -- 2026-11-30: Act 896 s. 2 (2) "determine chargeable income from each source separately"; s. 17 (1), (4) (as
  -- amended by Act 1094 s. 3): an unrelieved business loss is deducted from the business's income of later years or
  -- "in calculating income from an investment", never from employment income. A negative `selfEmployment` no longer
  -- lowers the wage base (the PIT base here holds no investment income it could reduce).
  let assessable := pos (w - ssnit) + pos a.selfEmployment
  let ci := pos (assessable - relief)
  let sched25 := if chain then schedChain else schedExplicit
  let tax25 := sched25.tax Rule.unitDown ci
  let tax26 := sched26.tax Rule.unitDown ci
  { tax := (8 * tax25 + 4 * tax26) / 12, chargeable := ci, ssnit := ssnit, relief := min relief assessable }

/- Act 766 s. 3(1) (2026): “contribution of an amount equal to five and half per centum of salary for the period.” On the same DEV annual-wage input GHS5,166, the 2026 MIE is not reached and the whole-GHS output is GHS284. The case amount is not a statutory figure. -/
#guard (person26 false { age := 34, wages := 5166 } 0).ssnit = 284
-- Act 896 ss. 2 (2), 17 (4): a business loss of 600 000 leaves the tax on wages of 900 000 unchanged
#guard (person26 false { age := 40, wages := 900000, selfEmployment := -600000 } 0).tax = (person26 false { age := 40, wages := 900000 } 0).tax

/-- Non-resident individual (in force for the whole of 2026). Act 896 First Schedule para 1 (2), as substituted by Act
1094 s. 13: "the chargeable income of a non-resident individual for a year of assessment is taxed at the rate of
twenty-five per cent" (GRA PAYE page, year of assessment 2026: "The chargeable income of non-resident individuals is
generally taxed at a flat rate of 25%."). The personal reliefs are for residents (GRA Personal Tax Relief page: "A
relief is an allowance given to a resident individual to reduce his or her tax burden."). Input `resident = false`. -/
def nrRate : Int := 2500

def adultNonResident (j : Lean.Json) : Bool :=
  match j.getObjVal? "resident" with | .ok (.bool false) => true | _ => false

def personNR26 (a : Adult) : Person :=
  let w := pos a.wages
  let ssnit := pct ssnitRate (min w (12 * mie26))
  let ci := pos (w - ssnit) + pos a.selfEmployment   -- Act 896 ss. 2 (2), 17 (4): no business loss against wages
  { tax := pct nrRate ci, chargeable := ci, ssnit := ssnit, relief := 0 }

/-- Income Tax Act 2015 (Act 896) Fifth Schedule personal reliefs as amended, stated by the GRA ("Amendments to the
Income Tax 2015 Act 896", updated September 2026, gra.gov.gh): marriage / responsibility GH¢1,200 a year, children's
education GH¢600 per child (at most three), old age (60 and above) GH¢1,500 a year. A relief is granted to the
resident individual who claims it: the old-age relief applies when adults[].ghAgedReliefClaimed is true (PAYE
withholding grants none unclaimed); the family relief keeps its ghFamilyReliefEligible input. -/
def reliefFamily26 : Int := 1200
def reliefEducation26 : Int := 600
def reliefAged26 : Int := 1500

def out26 (c : Canon) : Out :=
  let chain := (c.str? "gh1111Reading").getD "" == "next"
  let inSchool := Int.ofNat (min ((c.int? "childrenInSchool").getD 0).toNat reliefEducationMax)
  let js := arrField c.raw "adults"
  let agedClaimed (i : Nat) : Bool := match js[i]? with | some j => boolField j "ghAgedReliefClaimed" | none => false
  let r1 := (if GhTax.familyReliefFor c > 0 then reliefFamily26 else 0) + reliefEducation26 * inSchool +
            (if c.adult1.age ≥ 60 && agedClaimed 0 then reliefAged26 else 0)
  let nr (i : Nat) : Bool := match js[i]? with | some j => adultNonResident j | none => false
  let p1 := if nr 0 then personNR26 c.adult1 else person26 chain c.adult1 r1
  let ps := p1 :: (match c.adult2? with
    | some b => [if nr 1 then personNR26 b else person26 chain b (if b.age ≥ 60 && agedClaimed 1 then reliefAged26 else 0)]
    | none => [])
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 then ["interest, dividends and rents: final withholding not modelled"] else []) ++
    (if c.capitalGains ≠ 0 then ["gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled (exempt from SSNIT, Act 766 s. 89(2))"] else [])
  Out.make c "GH" "GHS" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.ssnit)))
    (detail := [Out.d "chargeableIncome" (sumInts (ps.map (·.chargeable))), Out.d "reliefs" (sumInts (ps.map (·.relief))),
      Out.dStr "reading" "2026: 8/12 of the Act 1111 bands (January-August) + 4/12 of the Act 1178 bands (from 1 September 2026, GRA PAYE page)",
      Out.dStr "note" "individual taxation; employee SSNIT contribution 5.5 % exempt (Act 766 s. 89) and capped at 2026 MIE GHS69,000; Fifth Schedule reliefs as stated by the GRA (marriage/responsibility 1,200, aged 1,500 when claimed, education 600 per child up to 3)"])
    (unsupported := unsup ++ ["family relief needs ghFamilyReliefEligible for the first adult's confirmed dependency and eligibility (default false)",
      "education relief needs input childrenInSchool (default 0)", "disability and dependant-relative reliefs need inputs not in the contract",
      "business income taxed on the same scale without business deductions",
      "2026: Act 1178 bands from the GRA PAYE page (Act text not read); January-August taken at the 2025 bands; relief amounts not re-read",
      "SSNIT cap uses annual wages divided into 12 equal monthly periods; basic-salary components, joining-age history, and section 60 transition status are not inputs"])

def k26 : Country := { GhTax.country with year := "2026", compute := out26, computeWith := fun _ c => out26 c }

def evidence : String :=
  "Income Tax (Amendment) Act, 2026 (Act 1178) bands from 1 September 2026 (GRA PAYE page, official secondary: B): 2026 = 8/12 x Act 1111 bands + 4/12 x Act 1178 bands; Act 766 s. 3(1) 5.5 % worker contribution capped at GHS69,000 MIE from 1 January 2026 (official SSNIT notice, SHA-256 71df42f118d1f7aefa135d3aa57c4ab6a846e0298cc1a8f3af506785bba756ba); Y2026/Pit.lean"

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

/- Same annual salary boundary probes on both year keys: 2025 caps at GHS61,000/month (annual 40,260); 2026 caps at
GHS69,000/month (annual 45,540). -/
def mieBoundary : Adult := { age := 40, wages := 12 * 69000 }
def mieAbove : Adult := { age := 40, wages := 12 * 70000 }
#guard (person26 false mieBoundary 0).ssnit = 45540
#guard (person26 false mieAbove 0).ssnit = 45540
#guard (GhTax.person false { age := 40, wages := 12 * 61000 } 0).ssnit = 40260
#guard (GhTax.person false mieAbove 0).ssnit = 40260
/- First Schedule para 1 (2): a non-resident with GHS 50 000 of business income pays 25 % = 12 500 (resident: 7 706). -/
def rawNR : Lean.Json := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])]
def h1NR : Canon := { id := "a", adults := [{ age := 40, selfEmployment := 50000 }], raw := rawNR }
#guard (k26.computeWith [] h1NR).incomeTax = 12500

end GhGlobal.Y2026.Pit
