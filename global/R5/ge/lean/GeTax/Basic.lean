import TaxKernel.World
import TaxKernel.WellFormed

/-!
# Georgia: personal income tax (Tax Code of Georgia 2010, Part V) and the funded-pension contribution, tax years 2025–2026

Statutes read (Global law `georgia/national/acts`, official text matsne.gov.ge; held extracts in `ge/law/` and
`owners/GE/sources/`), verified in force for 2025-07-01 (`adffe0193d6a`) and 2026 (`04466700`):
* Tax Code art. 81 (last changed by Law №134-Iმს-XIმპ of 13.12.2024, in force 2025-01-01;
  official https://matsne.gov.ge/ka/document/view/1043717): (1) "ფიზიკური პირის დასაბეგრი შემოსავალი იბეგრება
  20 პროცენტით"; (2) residential letting by a person who claims no deductions "5 პროცენტით იბეგრება"; (3) gains on a
  dwelling or a car 5 %.
* art. 80(1): the taxable income is gross income of the calendar year less the deductions of the Code.
* art. 82(1)(ბ): state pensions exempt; (ბ³) "დაგროვებითი საპენსიო სქემის მონაწილის ინდივიდუალურ საპენსიო ანგარიშზე
  განხორციელებული საპენსიო შენატანი" (the funded-pension contribution) exempt.
* art. 82(2)(ა)(ა.გ) (English art. 82(2)(a)(a.c), matsne 1043717, in force 2026): "2. საშემოსავლო გადასახადით არ
  იბეგრება: ა) შემდეგ ფიზიკურ პირთა მიერ კალენდარული წლის განმავლობაში მიღებული დასაბეგრი შემოსავალი 3000 ლარამდე:
  ... ა.გ) მარტოხელა მშობლის;" (taxable income up to GEL 3,000/year earned by a single parent is exempt from PIT;
  single-parent status defined in Civil Code of Georgia art. 1191¹, matsne 31702, for an unmarried parent of a minor
  child under 18). Married couples have no general child PIT exemption (art. 82(2)(ა)(ა.ვ) high-mountain budgetary-org
  employee child relief is not modelled). Guarded to tax year ≥ 2026 to preserve the released 2025 baseline.
* art. 130(1): dividends paid by a resident enterprise to a natural person "იბეგრება გადახდის წყაროსთან ... 5-პროცენტიანი
  განაკვეთით"; (3) not included in gross income afterwards (final).
* art. 131(1): interest 5 % at source, (3) final; (5) interest from a licensed financial institution "გადახდის წყაროსთან
  არ იბეგრება" and is not included in gross income.
* Law on Funded Pensions (№3303-რს, 2018) art. 3 (last changed by Law №4313 of 27.06.2024, in force 2024-07-12;
  unchanged in 2025 and 2026): (2) participation compulsory for every employee except one who was 60 (man) / 55 (woman)
  before the law took effect (2019-01-01); (3) participation is **voluntary** ("ნებაყოფლობითია") for self-employed
  persons ("თვითდასაქმებულისთვის, თვითდასაქმებულის შემოსავლის ნაწილში"); (6)(ბ) employee contribution "დასაბეგრი
  ხელფასის 2 პროცენტის ოდენობით"; (6)(გ) voluntary self-employed contribution 4 %.
Unit: individual (art. 80). No general personal allowance; single-parent exemption up to GEL 3,000/year under art. 82(2)(ა)(ა.გ).
-/

namespace GeTax
open TaxKernel

/-- Rounding of a percentage to whole lari, half up (the Code's rounding rule, art. 37, was not read: flagged). -/
def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

/-- art. 81(1): the general rate, 20 %. -/
def rate : Int := 2000
def sched : Schedule := Schedule.flat rate

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
/-- art. 81(2): residential letting without deductions, 5 %. -/
def rentRate : Int := 500
/-- art. 130(1): dividends, 5 % at source, final (130(3)). -/
def divRate : Int := 500
/-- art. 131(1): interest, 5 % at source (not for interest from a licensed financial institution, 131(5)). -/
def intRate : Int := 500
/-- Law of Georgia on Funded Pensions (No. 3303-რს of 21 July 2018) art. 3(6)(ბ): employee contribution 2 % of taxable salary. -/
def penEmployee : Int := 200
/-- art. 3(6)(გ): voluntary self-employed contribution 4 % of income (art. 3(3): voluntary). -/
def penSelf : Int := 400
/-- Tax Code art. 82(1)(ბ⁴.ა) (in force from 2025-01-01, unchanged in 2026): voluntary private pension contribution exempt up to GEL 6,000/year per participant. -/
def privPenCap : Int := 6000
/-- Tax Code art. 82(2)(ა)(ა.გ) (art. 82(2)(a)(a.c), matsne 1043717, in force 2026): taxable income up to GEL 3,000/year earned by a single parent ("მარტოხელა მშობლის") is exempt from PIT. -/
def singleParentEx : Int := 3000

/-- Law №3303 art. 3(2): an employee is a compulsory participant unless 60 (men) / 55 (women) before 2019-01-01.
At the end of `year` (≥ 2019), a man who turned 60 before 2019-01-01 is at least `60 + (year - 2019) + 1`, so ages
`≤ 60 + (year - 2019)` (≤ 66 in 2025, ≤ 67 in 2026) are treated as participants; the 5-year band where women are
excluded and men are not (62–66 in 2025, 63–67 in 2026) is flagged because the canonical household has no sex. -/
def participantFor (year age : Nat) : Bool :=
  let y := if year ≥ 2019 then year else 2025
  age ≤ 60 + (y - 2019)

def participant (age : Nat) : Bool := participantFor 2025 age

def taxOn (x : Int) : Int := sched.tax Rule.unitHalfUp (pos x)

def out (c : HouseholdLine) : Out :=
  let y := if c.year ≥ 2019 then c.year else 2025
  let rows := c.adults.map fun a =>
    let part := participantFor y a.age
    let penW := if part then pct penEmployee (pos a.wages) else 0
    -- Law №3303 art. 3(3): funded-pension participation is voluntary ("ნებაყოფლობითია") for self-employed persons
    let penS : Int := 0
    -- art. 82(1)(ბ³): the funded-pension contribution is exempt, so it leaves the taxable salary
    let base := pos (a.wages - penW) + pos (a.selfEmployment - penS)
    (taxOn base, penW + penS, base)
  let grossEarnBase := sumInts (rows.map (·.2.2))
  -- Tax Code art. 82(1)(ბ⁴.ა): voluntary private pension contribution up to GEL 6,000/year exempt from PIT
  let privPenEx := min (min (pos c.pensionContributions) privPenCap) grossEarnBase
  let netEarnBase := grossEarnBase - privPenEx
  -- Tax Code art. 82(2)(ა)(ა.გ) (in force 2026): single parent exempt on up to GEL 3,000/year of taxable income
  -- Applied to 20 % bases (earnings, then capital gains) before 5 % residential rent; guarded to y ≥ 2026
  let isSingleParent := y ≥ 2026 && !c.married && c.adults.length == 1 && c.children.any (·.age < 18)
  let spCap := if isSingleParent then singleParentEx else 0
  let spExEarn := min netEarnBase spCap
  let taxableEarnBase := netEarnBase - spExEarn
  let earnTax := if privPenEx == 0 && spExEarn == 0 then sumInts (rows.map (·.1)) else taxOn taxableEarnBase
  let pension := sumInts (rows.map (·.2.1))
  let otherInterest := (c.str? "interestSource") == some "other"
  let intTax := if otherInterest then pct intRate (pos c.interest) else 0
  let divTax := pct divRate (pos c.dividends)
  let spExCg := min (pos c.capitalGains) (spCap - spExEarn)
  let cgTax := taxOn (pos c.capitalGains - spExCg)
  let spExRent := min (pos c.rentalIncome) (spCap - spExEarn - spExCg)
  let rentTax := pct rentRate (pos c.rentalIncome - spExRent)
  let spExTotal := spExEarn + spExCg + spExRent
  let ambLo := 55 + (y - 2019) + 1
  let ambHi := 60 + (y - 2019)
  let ambiguous := c.adults.any fun a => ambLo ≤ a.age && a.age ≤ ambHi
  let hasSe := c.adults.any fun a => a.selfEmployment ≠ 0
  Out.make c "GE" "GEL" (earnTax + intTax + divTax + rentTax + cgTax)
    (employeeSocial := pension)
    (detail := [Out.d "taxableIncome" taxableEarnBase, Out.d "earningsTax" earnTax,
      Out.d "dividendTax" divTax, Out.d "interestTax" intTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.d "fundedPension" pension] ++
      (if spExTotal > 0 then [Out.d "singleParentExemption" spExTotal] else []) ++
      [Out.dStr "note" "20 % flat (TC art. 81(1)); 2 % funded-pension contribution exempt (art. 82(1)(b3)); dividends 5 % final (art. 130); bank interest exempt (art. 131(5)); residential rent 5 % (art. 81(2))"])
    (unsupported := (if ambiguous then [s!"funded pension: participation at ages {ambLo}-{ambHi} depends on sex (Law 3303 art. 3(2)); treated as participant"] else []) ++
      (if hasSe then ["funded pension: self-employed participation (4 %, Law 3303 art. 3(3), 3(6)(g)) is voluntary; default non-participant"] else []) ++
      (if c.pensionContributions > 0 then ["voluntary private pension exemption (TC art. 82(1)(b4.a), cap GEL 6,000/participant): qualifying scheme under Law on Voluntary Private Pensions assumed" ++ (if c.adults.length > 1 && c.pensionContributions > privPenCap then "; single-participant GEL 6,000 cap applied (household total not split per adult)" else "")] else []) ++
      (if isSingleParent then ["single-parent exemption (TC art. 82(2)(a)(a.c), GEL 3,000): formal single-parent status (Civil Code art. 1191^1) assumed for unmarried single adult with minor child (< 18)"] else []) ++
      (if c.capitalGains ≠ 0 then ["capital gains taxed at 20 %; dwellings and cars 5 % (art. 81(3)) and the art. 82 exemptions (holding periods) not modelled"] else []) ++
      (if c.interest ≠ 0 && !otherInterest then ["interest source not identified to the legacy PIT; the global capital family uses resident-company payer facts where given (art. 131(1), (5), (8), (9))"] else []) ++
      (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions assumed state pensions: exempt (art. 82(1)(b)); private pensions not modelled"] else []) ++
      ["employees aged 40+ in 2019 could leave the funded scheme (Law 3303 art. 3(5), 22): not modelled (default participant)",
       "rounding to whole lari half up (TC rounding rule not read)"])

def country : Country := { code := "GE", name := "Georgia (PIT + funded pension)", currency := "GEL", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- Worked checks:
   1. 1 000 lari of salary (age 35, 2025): contribution 20, tax 20 % of 980 = 196.
   2. 1 000 lari of self-employment (age 35): voluntary pension 0 (Law 3303 art. 3(3)), tax 20 % of 1 000 = 200.
   3. Age-cohort boundary (Law 3303 art. 3(2)): age 67 excluded in 2025, participant in 2026; age 68 excluded in 2026.
   4. Single-parent exemption (TC art. 82(2)(a)(a.c), 2026): GEL 3,000 exempt for unmarried single adult with minor child (< 18), saving GEL 600 at 20 %. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "g", adults := [{ age := 35, wages := 1000 }] }).incomeTax = 196
#guard (out { id := "g", adults := [{ age := 35, wages := 1000 }] }).employeeSocial = 20
#guard (out { id := "g", adults := [{ age := 35, selfEmployment := 1000 }] }).incomeTax = 200
#guard (out { id := "g", adults := [{ age := 35, selfEmployment := 1000 }] }).employeeSocial = 0
#guard (out { id := "g", year := 2025, adults := [{ age := 67, wages := 1000 }] }).employeeSocial = 0
#guard (out { id := "g", year := 2026, adults := [{ age := 67, wages := 1000 }] }).employeeSocial = 20
#guard (out { id := "g", year := 2026, adults := [{ age := 68, wages := 1000 }] }).employeeSocial = 0
#guard (out { id := "g", year := 2025, adults := [{ age := 35, wages := 50000 }], pensionContributions := 4000 }).incomeTax = 9000
#guard (out { id := "g", year := 2025, adults := [{ age := 35, wages := 50000 }], pensionContributions := 10000 }).incomeTax = 8600
#guard (out { id := "g", year := 2026, adults := [{ age := 35, wages := 50000 }], pensionContributions := 10000 }).incomeTax = 8600
#guard (out { id := "g", year := 2026, adults := [{ age := 35, wages := 24000 }] }).incomeTax = 4704
#guard (out { id := "g", year := 2026, adults := [{ age := 35, wages := 24000 }], children := [{ age := 5 }] }).incomeTax = 4104
#guard (out { id := "g", year := 2026, adults := [{ age := 35, wages := 24000 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }] }).incomeTax = 4104
#guard (out { id := "g", year := 2026, adults := [{ age := 35, wages := 2000 }], children := [{ age := 5 }] }).incomeTax = 0
#guard (out { id := "g", year := 2026, adults := [{ age := 35, wages := 24000 }], children := [{ age := 18 }] }).incomeTax = 4704
#guard (out { id := "g", year := 2026, married := true, adults := [{ age := 35, wages := 24000 }, { age := 35, wages := 0 }], children := [{ age := 5 }, { age := 8 }, { age := 12 }] }).incomeTax = 4704
#guard (out { id := "g", year := 2025, adults := [{ age := 35, wages := 24000 }], children := [{ age := 5 }] }).incomeTax = 4704

end GeTax
