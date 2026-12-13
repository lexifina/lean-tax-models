import GhTax.Legacy
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-! # Ghana 2026: income tax of a resident individual, year of assessment 2026

Income Tax (Amendment) Act, 2026 (Act 1178), as published by the GRA PAYE page (official secondary; the Act's text was
not read: grade B; research gh.json pit): from 1 September 2026 the annual resident bands are first 7 056 at 0 %, next
960 at 5 %, next 1 200 at 10 %, next 34 800 at 17.5 %, next 192 000 at 25 %, next 363 984 at 30 %, above 600 000 at
35 % ("Year of Assessment 2026 | Chargeable Income GH¢ | Rate % | First | 7,056.00 | – | Next | 960.00 | 5.00").
January-August 2026 is not stated: the 2025 bands (Act 1111, `GhTax.schedExplicit` or the chain reading) are taken.
Builder 3 reading (BUILD_PROGRESS): PAYE is monthly (Act 896 s. 116) on bands that are the annual bands / 12, so with
equal monthly pay the year's tax is 8/12 of the 2025 table's tax plus 4/12 of the 2026 table's tax on the chargeable
income (rounded down).

Act 766 s. 3(1) says a worker contributes “five and half per centum of the worker's salary for the period”; s. 63(3)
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

-- provenance: property (well-formedness of the parameter record)
theorem sched26_valid : TaxKernel.Schedule.wf sched26 = true := by decide
/- The printed "Next" chain ends at 600 000: 7 056 + 960 + 1 200 + 34 800 + 192 000 + 363 984. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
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

/- Act 766 s. 3(1) (2026): “a worker's contribution of an amount equal to five and half per centum of the worker's salary for the period.” On the same DEV annual-wage input GHS5,166, the 2026 MIE is not reached and the whole-GHS output is GHS284. The case amount is not a statutory figure. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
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
  match j.getObjVal? TaxKernel.K.«resident».name with | .ok (.bool false) => true | _ => false

def personNR26 (a : Adult) : Person :=
  let w := pos a.wages
  let ssnit := pct ssnitRate (min w (12 * mie26))
  let ci := pos (w - ssnit) + pos a.selfEmployment   -- Act 896 ss. 2 (2), 17 (4): no business loss against wages
  { tax := pct nrRate ci, chargeable := ci, ssnit := ssnit, relief := 0 }

/-- Income Tax Act, 2015 (Act 896) s. 51 and Fifth Schedule (held official Act 896 scan, retrieved 2026-11-26,
https://gra.gov.gh/wp-content/uploads/2020/09/INCOME-TAX-ACT-2015-ACT-896.pdf, SHA-256
9a3f9c91702e01eabd7e900d313baae38dad8f7b68dd034e1e8e5c29cea948b8) as amended for 2026, stated by the GRA Personal Tax
Relief page (official secondary, retrieved 2026-11-26 & verified live,
https://www.gra.gov.gh/domestic-tax/personal-tax-relief/, SHA-256
154667db875657f4269eae65db28bd83ab0d2669bf0418244215c0de4d258515) and GRA Tax Relief Application Form (retrieved
2026-11-26, https://gra.gov.gh/wp-content/uploads/2020/09/Tax-Relief-Application-Form.pdf, SHA-256
c15c23e0681ac93261cfe70a9f04073153157ac2659766900cff6bb200c09e32):
- s. 51: "In arriving at the chargeable income of a resident individual for a year of assessment under section 2,
  deduct the personal reliefs specified in the Fifth Schedule."
- Fifth Schedule para. 1(a) & para. 3 (Marriage / Responsibility Relief): "in the case of an individual who has a
  dependant spouse or at least two dependant children, that individual is entitled to a personal relief of [GH¢1,200]"
  (GRA page: "This relief is granted to a resident individual who takes care of his wife or her husband or takes care
  of at least two children. The relief is GH¢1,200 per Year"; para. 3: "'dependant child, spouse or relative' ...
  means a child, spouse or relative of the individual for whom that individual provides the necessities of life.").
- Fifth Schedule para. 1(d) & para. 2 (Child Education Relief): "in the case of an individual who is sponsoring the
  education of the child or ward of that individual in a recognised registered educational institution in the country,
  that individual is entitled to a personal relief of [GH¢600] per child or ward up to a maximum of three children or
  wards" (GRA page: "The relief is granted to a maximum of three children attending any recognized registered
  educational institution in Ghana. ... Both parents cannot claim this relief in respect of the same child /children
  The relief is GH¢600 per Child per Year.").
- Fifth Schedule para. 1(c) (Old Age Relief, 60 and above): GH¢1,500 per year; kept gated on
  `adults[].ghAgedReliefClaimed` (unclaimed PAYE withholding grants none).
Conditions (2026):
  1. Resident individual (s. 51): modelled (`!adultNonResident`).
  2. Dependant spouse / >= 2 dependant children (para. 1(a), 3): modelled from `married` with one non-earning or
     unlisted spouse, or `children.length >= 2`; explicit override via input flag `ghFamilyReliefEligible`.
  3. School-attending child in recognised institution in Ghana, max 3 (para. 1(d)): modelled from `children` with
     `age >= 4` (kindergarten/basic education entry age) capped at 3; explicit override via input flag
     `childrenInSchool`; institution registration and fee receipts are not contract inputs.
  4. Single claimant per household / child (para. 2; GRA Form NOTE): modelled by allocating household reliefs to the
     resident adult with higher post-aged assessable income (tie -> adult 1). -/
def reliefFamily26 : Int := 1200
def reliefEducation26 : Int := 600
def reliefAged26 : Int := 1500

def assessable26 (a : Adult) : Int :=
  let w := pos a.wages
  let ssnit := pct ssnitRate (min w (12 * mie26))
  pos (w - ssnit) + pos a.selfEmployment

def adultGross26 (a : Adult) : Int :=
  pos a.wages + pos a.selfEmployment + pos a.pension

def familyReliefEligible26 (c : HouseholdLine) : Bool :=
  match c.bool? "ghFamilyReliefEligible" with
  | some b => b
  | none =>
      let depSpouse :=
        if !c.married then false
        else match c.adult2? with
          | none => true
          | some b =>
              let g1 := adultGross26 c.adult1
              let g2 := adultGross26 b
              (g1 == 0 && g2 > 0) || (g2 == 0 && g1 > 0)
      depSpouse || c.children.length ≥ 2

def childrenInSchool26 (c : HouseholdLine) : Nat :=
  let rawCount : Nat :=
    match c.int? "childrenInSchool" with
    | some n => n.toNat
    | none => (c.children.filter (fun ch => ch.age ≥ 4)).length
  min rawCount reliefEducationMax

def out26 (c : HouseholdLine) : Out :=
  let chain := (c.str? "gh1111Reading").getD "" == "next"
  let inSchool := Int.ofNat (childrenInSchool26 c)
  let hhRelief := (if familyReliefEligible26 c then reliefFamily26 else 0) + reliefEducation26 * inSchool
  let js := TaxKernel.K.«adults».arr c.raw
  let agedClaimed (i : Nat) : Bool := match js[i]? with | some j => TaxKernel.K.«ghAgedReliefClaimed».bool j | none => false
  let nr (i : Nat) : Bool := match js[i]? with | some j => adultNonResident j | none => false
  let aged1 := if c.adult1.age ≥ 60 && agedClaimed 0 then reliefAged26 else 0
  let hhToSecond : Bool :=
    match c.adult2? with
    | none => false
    | some b =>
        let aged2 := if b.age ≥ 60 && agedClaimed 1 then reliefAged26 else 0
        !(nr 1) && (nr 0 || pos (assessable26 b - aged2) > pos (assessable26 c.adult1 - aged1))
  let r1 := (if !hhToSecond then hhRelief else 0) + aged1
  let p1 := if nr 0 then personNR26 c.adult1 else person26 chain c.adult1 r1
  let ps := p1 :: (match c.adult2? with
    | some b =>
        let aged2 := if b.age ≥ 60 && agedClaimed 1 then reliefAged26 else 0
        let r2 := (if hhToSecond then hhRelief else 0) + aged2
        [if nr 1 then personNR26 b else person26 chain b r2]
    | none => [])
  let unsup :=
    (if c.interest ≠ 0 || c.dividends ≠ 0 || c.rentalIncome ≠ 0 then ["interest, dividends and rents: final withholding not modelled"] else []) ++
    (if c.capitalGains ≠ 0 then ["gains not modelled"] else []) ++
    (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled (exempt from SSNIT, Act 766 s. 89(2))"] else [])
  Out.make c "GH" "GHS" (sumInts (ps.map (·.tax))) (employeeSocial := sumInts (ps.map (·.ssnit)))
    (detail := [Out.d "chargeableIncome" (sumInts (ps.map (·.chargeable))), Out.d "reliefs" (sumInts (ps.map (·.relief))),
      Out.dStr "reading" "2026: 8/12 of the Act 1111 bands (January-August) + 4/12 of the Act 1178 bands (from 1 September 2026, GRA PAYE page)",
      Out.dStr "note" "individual taxation; employee SSNIT contribution 5.5 % exempt (Act 766 s. 89) and capped at 2026 MIE GHS69,000; Fifth Schedule reliefs as stated by the GRA (marriage/responsibility 1,200 for dependant spouse or 2+ dependant children, education 600 per school-age child up to 3, aged 1,500 when claimed)"])
    (unsupported := unsup ++ ["marriage/responsibility and child-education reliefs assume claim/TRC and school registration for children age 4+ unless overridden by ghFamilyReliefEligible / childrenInSchool",
      "disability and dependant-relative reliefs need inputs not in the contract",
      "business income taxed on the same scale without business deductions",
      "2026: Act 1178 bands from the GRA PAYE page (Act text not read); January-August taken at the 2025 bands; relief amounts from GRA Personal Tax Relief page",
      "SSNIT cap uses annual wages divided into 12 equal monthly periods; basic-salary components, joining-age history, and section 60 transition status are not inputs"])

def k26 : Country := { GhTax.country with year := "2026", compute := out26, computeWith := fun _ c => out26 c }

def evidence : String :=
  "Income Tax (Amendment) Act, 2026 (Act 1178) bands from 1 September 2026 (GRA PAYE page, official secondary: B): 2026 = 8/12 x Act 1111 bands + 4/12 x Act 1178 bands; Act 766 s. 3(1) 5.5 % worker contribution capped at GHS69,000 MIE from 1 January 2026 (official SSNIT notice, SHA-256 71df42f118d1f7aefa135d3aa57c4ab6a846e0298cc1a8f3af506785bba756ba); Y2026/Pit.lean (builder 3)"

/- Guards. Chargeable income 50 000 GHS (self-employment, no SSNIT, no reliefs): 2025 table 5 % x 1 320 + 10 % x
1 560 + 17.5 % x 38 000 + 25 % x 3 240 = 66 + 156 + 6 650 + 810 = 7 682; 2026 table 48 + 120 + 6 090 + 25 % x 5 984 =
1 496 -> 7 754; year 2026 = (8 x 7 682 + 4 x 7 754) / 12 = 7 706. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard sched.tax Rule.unitDown 50000 = 7682
#guard sched26.tax Rule.unitDown 50000 = 7754
#guard (8 * 7682 + 4 * 7754) / 12 = 7706
def h1 : HouseholdLine := { id := "a", adults := [{ age := 40, selfEmployment := 50000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1).incomeTax = 7706
#guard (GhTax.country.computeWith [] h1).incomeTax = 7682
/- Below 5 880 nothing is due in either year; at 7 000 the 2025 table charges 5 % x 1 120 = 56 and the 2026 table 0:
(8 x 56) / 12 = 37. -/
def h0 : HouseholdLine := { id := "a", adults := [{ age := 40, selfEmployment := 7000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h0).incomeTax = 37
#guard (GhTax.country.computeWith [] h0).incomeTax = 56

/- Same annual salary boundary probes on both year keys: 2025 caps at GHS61,000/month (annual 40,260); 2026 caps at
GHS69,000/month (annual 45,540). -/
def mieBoundary : Adult := { age := 40, wages := 12 * 69000 }
def mieAbove : Adult := { age := 40, wages := 12 * 70000 }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (person26 false mieBoundary 0).ssnit = 45540
#guard (person26 false mieAbove 0).ssnit = 45540
#guard (GhTax.person false { age := 40, wages := 12 * 61000 } 0).ssnit = 40260
#guard (GhTax.person false mieAbove 0).ssnit = 40260
/- First Schedule para 1 (2): a non-resident with GHS 50 000 of business income pays 25 % = 12 500 (resident: 7 706). -/
def rawNR : Lean.Json := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("resident", Lean.Json.bool false)]])]
def h1NR : HouseholdLine := { id := "a", adults := [{ age := 40, selfEmployment := 50000 }], raw := rawNR }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1NR).incomeTax = 12500

/- Act 896 s. 51 & Fifth Schedule para. 1(a), 1(d), 2, 3 (2026 only):
At wages GHS 36,000 (SSNIT 1,980, assessable 34,020, 17.5% marginal rate in both 2025 & 2026 tables):
- 0 children, unmarried: relief 0, tax 4,597
- 1 child age 8: education relief 600 -> tax drops 105 to 4,492
- 2 children ages 8, 10: responsibility 1,200 + education 1,200 = 2,400 -> tax drops 420 to 4,177
- 3 children ages 6, 9, 12: responsibility 1,200 + education 1,800 = 3,000 -> tax drops 525 to 4,072
- 4 children ages 4, 6, 9, 12: capped at 3 education reliefs (total 3,000) -> tax 4,072
- married single-earner (either spouse order): responsibility relief 1,200 -> tax drops 210 to 4,387
- explicit overrides (`childrenInSchool: 0`, `ghFamilyReliefEligible: false`): relief 0 -> tax 4,597
- 2025 key unchanged (4,642 for 0 or 3 children). -/
def hW36 (ch : List Child) (married : Bool := false) (raw : Lean.Json := Lean.Json.null) : HouseholdLine :=
  { id := "w36", year := 2026, married := married, adults := [{ age := 35, wages := 36000 }], children := ch, raw := raw }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] (hW36 [])).incomeTax = 4597
#guard (k26.computeWith [] (hW36 [{ age := 8 }])).incomeTax = 4492
#guard (k26.computeWith [] (hW36 [{ age := 8 }, { age := 10 }])).incomeTax = 4177
#guard (k26.computeWith [] (hW36 [{ age := 6 }, { age := 9 }, { age := 12 }])).incomeTax = 4072
#guard (k26.computeWith [] (hW36 [{ age := 4 }, { age := 6 }, { age := 9 }, { age := 12 }])).incomeTax = 4072
def hM1 : HouseholdLine := { id := "m1", year := 2026, married := true, adults := [{ age := 35, wages := 36000 }, { age := 33, wages := 0 }] }
def hM2 : HouseholdLine := { id := "m2", year := 2026, married := true, adults := [{ age := 33, wages := 0 }, { age := 35, wages := 36000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hM1).incomeTax = 4387
#guard (k26.computeWith [] hM2).incomeTax = 4387
def rawNoRelief : Lean.Json := Lean.Json.mkObj [("childrenInSchool", Lean.toJson (0 : Int)), ("ghFamilyReliefEligible", Lean.Json.bool false)]
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] (hW36 [{ age := 6 }, { age := 9 }, { age := 12 }] false rawNoRelief)).incomeTax = 4597
#guard (GhTax.country.computeWith [] (hW36 [])).incomeTax = 4642
#guard (GhTax.country.computeWith [] (hW36 [{ age := 6 }, { age := 9 }, { age := 12 }])).incomeTax = 4642

end GhGlobal.Y2026.Pit

-- B8 statute tests: begin
/- B8 (wrong-number detection): 2026 PIT path, by hand. Act 766 s. 3 (1) 5.5 % worker contribution on monthly salary
capped at the 2026 MIE GHS 69,000 (12 x 69,000 = 828,000 a year): wages 840,000 -> 5.5 % x 828,000 = 45,540;
assessable / chargeable 840,000 - 45,540 = 794,460; a non-resident (First Schedule para 1 (2), Act 1094 s. 13) pays 25 %
= 198,615. Act 896 s. 2 (2), 17 (4): business income is chargeable as it stands (no SSNIT): 50,000 and 7,000; wages
36,000 -> SSNIT 1,980, chargeable 34,020. Fifth Schedule para 1 (c) old-age relief GH¢1,500 at 60 and above, claimed:
a couple each on wages 36,000 (no family relief: both earn, no children), the second adult aged 60 -> adult 1 4,597
(as at 36,000 alone) + adult 2 on 32,520: 2025 bands 66 + 156 + 17.5 % x 23,760 = 4,380, 2026 bands 48 + 120 + 17.5 %
x 23,304 = 4,246.2 -> 4,246, (8 x 4,380 + 4 x 4,246) / 12 = 4,335 -> 8,932; aged 59: 2 x 4,597 = 9,194. -/
-- provenance: statute (Act 766 s. 3 (1), SSNIT notice 13.1.2026 MIE 69,000; Act 896 s. 2 (2), s. 51, Fifth Schedule para 1 (c), First Schedule para 1 (2), via anchor anchor_GhGlobal_Y2026_Pit_sched26 / anchor_GhGlobal_Y2026_Pit_mie26; old-age relief GH¢1,500 at "60 years of age and above": law/gh_gra_personal_tax_relief_page_2026-11-26.html)
#guard GhGlobal.Y2026.Pit.assessable26 { age := 40, wages := 840000 } == 794460
#guard (GhGlobal.Y2026.Pit.personNR26 { age := 40, wages := 840000 }).tax == 198615
#guard (GhGlobal.Y2026.Pit.personNR26 { age := 40, wages := 840000 }).ssnit == 45540
#guard (GhGlobal.Y2026.Pit.person26 false GhGlobal.Y2026.Pit.mieAbove 0).chargeable == 794460
#guard GhGlobal.Y2026.Pit.h1.adults.map (fun a => (GhGlobal.Y2026.Pit.person26 false a 0).chargeable) == [50000]
#guard GhGlobal.Y2026.Pit.h1NR.adults.map (fun a => (GhGlobal.Y2026.Pit.personNR26 a).chargeable) == [50000]
#guard GhGlobal.Y2026.Pit.h0.adults.map (fun a => (GhGlobal.Y2026.Pit.person26 false a 0).chargeable) == [7000]
#guard (GhGlobal.Y2026.Pit.hW36 []).adults.map (fun a => (GhGlobal.Y2026.Pit.person26 false a 0).chargeable) == [34020]
#guard (GhGlobal.Y2026.Pit.k26.computeWith [] { id := "a60", married := true, adults := [{ age := 40, wages := 36000 }, { age := 60, wages := 36000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [], Lean.Json.mkObj [("ghAgedReliefClaimed", Lean.Json.bool true)]])] }).incomeTax == 8932
#guard (GhGlobal.Y2026.Pit.k26.computeWith [] { id := "a59", married := true, adults := [{ age := 40, wages := 36000 }, { age := 59, wages := 36000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [], Lean.Json.mkObj [("ghAgedReliefClaimed", Lean.Json.bool true)]])] }).incomeTax == 9194
#guard (GhGlobal.Y2026.Pit.k26.computeWith [] { id := "b60", married := true, adults := [{ age := 60, wages := 36000 }, { age := 40, wages := 36000 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("ghAgedReliefClaimed", Lean.Json.bool true)], Lean.Json.mkObj []])] }).incomeTax == 8932
-- B8 statute tests: end
