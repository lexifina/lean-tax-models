import AmTax.Basic

/-! # Armenia 2026: income tax, social-expense credit, funded-pension social payment, stamp duty and state child benefits

Sources read:
* `y2026/research/am.json` pit and errata 2026-11-22: Tax Code art. 150 rates unchanged for 2026 (the new 7.1, 8.1, 9.1
  on crypto-assets are not inputs; the other changes are in force from 2027); Law on Funded Pensions (`ՀՕ-244-Ն`) art. 6
  identical in the versions in force 2025-07-01 and 2026-11-22 (`armenia-law` `law/64546/6.md` @ `d95ceaba718b`); minimum
  wage 75 000 AMD unchanged (no amending law after `ՀՕ-501-Ն`). Under `ՀՕ-244-Ն` art. 5(1)(1), mandatory participants are
  those born on 1 January 1974 or later, which at the end of 2026 is age 52 or less (2025: 51).
* Law `ՀՕ-245-Ն` on compensation of damage caused to life or health of servicemen during the defence of the Republic of
  Armenia, art. 12(1)(1)-(2), as amended by Law `ՀՕ-477-Ն` of 17.12.2025 (officially published 24.12.2025, in force
  01.01.2026 under art. 2; official `https://www.arlis.am/hy/acts/218648`, SHA-256 `935dff42e5fc...`, and consolidated
  `https://www.arlis.am/hy/acts/230046`, SHA-256 `44ab6dd61a58...`, held in `law/`):
  - art. 12(1)(1) monthly stamp duty on employees: «Մինչև 100 000 դրամ հաշվարկման բազայի դեպքում 1000 դրամ»,
    «100 001-ից մինչև 200 000 դրամ ... 1000 դրամ», «200 001-ից մինչև 500 000 դրամ ... 1000 դրամ»,
    «500 001-ից մինչև 1 000 000 դրամ ... 1000 դրամ», «1 000 001 դրամ և ավելի հաշվարկման բազայի դեպքում 15000 դրամ».
  - art. 12(1)(2) annual stamp duty on individual entrepreneurs: «Մինչև 2 400 000 դրամ հաշվարկման բազայի դեպքում 12000 դրամ»,
    «2 400 001-ից մինչև 6 000 000 դրամ ... 12000 դրամ», «6 000 001-ից մինչև 12 000 000 դրամ ... 12000 դրամ»,
    «12 000 001 դրամ և ավելի հաշվարկման բազայի դեպքում 120 000 դրամ».
* Tax Code of the Republic of Armenia (`04.10.2016 ՀՕ-165-Ն`, official consolidation
  `https://www.arlis.am/hy/acts/109017/latest`, SHA-256 `42f7c655b8db7ba0...`):
  - art. 147(1)(1): state benefits received under RA legislation (other than temporary incapacity and maternity benefits)
    are deducted (non-taxable) income.
  - art. 147.1 (added `23.12.22 ՀՕ-593-Ն`): «Սոցիալական ծախսեր են համարվում հարկային տարվա ընթացքում ֆիզիկական անձի՝
    իր և իր ընտանիքի անդամների համար՝ Օրենսգրքի 55-րդ հոդվածի 2-րդ մասի 1-4-րդ կետերով սահմանված հաշվարկային
    փաստաթղթերով հիմնավորված՝ առողջապահության, կրթության և բնակարանային ապահովության գծով ծախսերը:»
  - art. 156(4.1)(3): universal annual income declaration for RA resident citizens from reporting year 2025 onward.
  - art. 158(3): social expenses are reimbursed from income tax calculated and/or paid under art. 150 on the art. 143
    tax base (non-refundable beyond income tax).
* Government Decree `29.06.2023 N 1067-Ն` (as amended `13.02.25 N 157-Ն`, `30.04.25 N 510-Ն`, `12.02.26 N 140-Ն`,
  official consolidation `https://www.arlis.am/hy/acts/220792/latest`, in force `13.02.2026-present`,
  SHA-256 `26c56fd038054456...`), Annex:
  - pts. 2.1, 2.2(2), 3, 7(3), 8(2)(ա): textbook rental within secondary general education programs is automatically
    substantiated via Ministry of Education student-and-parent data without payment proof, at «յուրաքանչյուր աշակերտի
    համար տարեկան 3․000 դրամ» (3 000 AMD/year per student).
  - pt. 8(1): health insurance package up to «տարեկան առավելագույնը 50.000 դրամը» (50 000 AMD/year per declarant).
  - pt. 8(2)(բ): education expenses up to «ընդհանուր տարեկան առավելագույնը 100.000 դրամը» (100 000 AMD/year).
  - pt. 9: combined annual social-expense cap «տարեկան 100.000 դրամ» (100 000 AMD/year per declarant).
* Law on General Education (`10.07.2009 ՀՕ-160-Ն`, official `https://www.arlis.am/hy/acts/53007/latest`,
  SHA-256 `0be637b765a17614...`):
  - art. 3(1)(4) & art. 4(6): «Հայաստանի Հանրապետությունում իրականացվում է 12-ամյա միջնակարգ կրթություն» (12-year
    secondary education covering all three general-education stages).
  - art. 16(2): children turning 6 by 31 December enter 1st grade (ages 6 to 17 inclusive at year-end).
* Law on State Benefits (`12.12.2013 ՀՕ-154-Ն`, official `https://www.arlis.am/hy/acts/87738/latest`,
  SHA-256 `518b1caecbfd8547...`) and amending Law `17.12.2025 ՀՕ-482-Ն` (`https://www.arlis.am/hy/acts/218849`,
  SHA-256 `20571a49b49fc11b...`):
  - Childcare benefit under age 2 (arts. 28.2–28.4) and Government Decree `29.12.2015 N 1566-Ն` pt. 2 (as amended
    `19.02.2026 N 186-Ն`, official `https://www.arlis.am/hy/acts/203345/latest`, SHA-256 `8ea19bce3af13638...`):
    universal benefit for each child over 70 days and under 2 years: «31600 դրամ, եթե ծնողը չի գտնվում մինչև երկու
    տարեկան երեխայի խնամքի արձակուրդում»; 50 % of the 75 000 AMD minimum wage (37 500 AMD/month) if on childcare leave;
    both combined (69 100 AMD/month) for a rural parent on childcare leave (art. 28.3(5)).
  - Third and each subsequent child benefit (Ch. 6.1 arts. 26.1–26.2; `ՀՕ-482-Ն` art. 17) and Government Decree
    `19.02.2026 N 194-Ն` pt. 1(1) (`https://www.arlis.am/hy/acts/221341/latest`, SHA-256 `f90f7af64eb62006...`):
    universal monthly benefit of «50000 դրամ» (600 000 AMD/year) for each 3rd or subsequent child under age 6 born on
    or after 01.01.2022 (ages 0–4 at end of 2026); multiple births receive the highest birth order in the group
    (art. 26.2(3)). -/

namespace AmGlobal.Y2026.Pit
open TaxKernel

/-- art. 5 (1) (1): born 1 January 1974 or later; at the end of 2026 that is age 52 or less. -/
def participant (age : Nat) : Bool := age ≤ 52

/-- HO-245-N art. 12(1)(1) as amended by HO-477-N (in force 01.01.2026): 1 000 AMD up to 1 000 000, 15 000 AMD above. -/
def stampMonth26 (w : Int) : Int :=
  if w ≤ 0 then 0 else if w ≤ 1000000 then 1000 else 15000

/-- HO-245-N art. 12(1)(2) as amended by HO-477-N (in force 01.01.2026): 12 000 AMD up to 12 000 000, 120 000 AMD above. -/
def stampSelf26 (y : Int) : Int :=
  if y ≤ 0 then 0 else if y ≤ 12000000 then 12000 else 120000

/-- Law on General Education HO-160-N arts. 4(6) & 16(2): 12-year secondary general education covers ages 6..17 at year-end. -/
def isSchoolChild (age : Nat) : Bool := 6 ≤ age && age ≤ 17

/-- Decree 1067-N Annex pts. 2.1, 2.2(2), 3, 7(3), 8(2)(a): 3 000 AMD/year per school student, automatic without payment proof. -/
def textbookRentalEligible (c : HouseholdLine) : Int :=
  3000 * ((c.children.filter fun ch => isSchoolChild ch.age).length : Int)

/-- Allocate annual health (cap 50 000) and education (cap 100 000, combined cap 100 000) social-expense credit
    against one declarant's PIT under TC art. 158(3) and Decree 1067-N Annex pts. 8–9. -/
def allocSocialOne (pit hRem eRem : Int) : Int × Int × Int :=
  let p := pos pit
  let h := min hRem (min 50000 p)
  let e := min eRem (min (100000 - h) (p - h))
  (h + e, hRem - h, eRem - e)

/-- Symmetric household allocation of TC art. 147.1 / art. 158(3) social-expense reimbursement across adult declarants. -/
def socialExpenseCredit (adultEarnTaxes : List Int) (capTax healthExp eduExp : Int) : Int :=
  let pits :=
    match adultEarnTaxes with
    | [] => [pos capTax]
    | [e1] => [pos e1 + pos capTax]
    | e1 :: e2 :: _ =>
      let hi := max (pos e1) (pos e2)
      let lo := min (pos e1) (pos e2)
      [hi + pos capTax, lo]
  let rec go (ps : List Int) (hRem eRem acc : Int) : Int :=
    match ps with
    | [] => acc
    | p :: rest =>
      let (cr, hRem', eRem') := allocSocialOne p hRem eRem
      go rest hRem' eRem' (acc + cr)
  go pits (pos healthExp) (pos eduExp) 0

/-- HO-154-N arts. 28.2–28.4 & Decree 1566-N pt. 2 (amended 19.02.2026 N 186-N):
    universal childcare benefit under age 2 (31 600 AMD/mo default; 37 500 on childcare leave; 69 100 rural on leave).
    Age 1 receives 12 months; age 0 receives 9 months after the statutory 70-day post-birth waiting period (art. 28.3(1)(3)). -/
def childcareBenefit26 (c : HouseholdLine) : Int :=
  let onLeave := c.bool? "childcareLeave" == some true
  let rural := c.bool? "rural" == some true
  let monthly : Int :=
    if onLeave then (if rural then 69100 else 37500) else 31600
  sumInts <| c.children.map fun ch =>
    if ch.age == 1 then 12 * monthly
    else if ch.age == 0 then 9 * monthly
    else 0

/-- HO-154-N Ch. 6.1 arts. 26.1–26.2, HO-482-N art. 17 & Decree 194-N pt. 1(1) (19.02.2026):
    universal 50 000 AMD/month (600 000 AMD/year) for each 3rd or subsequent child under age 6 born on/after 01.01.2022
    (age <= 4 at end of 2026). Multiple births receive the highest birth order in their tie group (art. 26.2(3)). -/
def thirdChildBenefit26 (c : HouseholdLine) : Int :=
  let ages := c.children.map (·.age)
  let qualifying := c.children.filter fun ch =>
    ch.age ≤ 4 && (ages.filter (· ≥ ch.age)).length ≥ 3
  600000 * (qualifying.length : Int)

def out26 (c : HouseholdLine) : Out :=
  let rows := c.adults.map fun a =>
    let m := divR .halfUp (pos a.wages) 12
    let socW := if participant a.age then 12 * AmTax.socWage.tax Rule.unitHalfUp m else 0
    let socS := if participant a.age then AmTax.socSelf.tax Rule.unitHalfUp (pos a.selfEmployment) else 0
    let stamp := 12 * stampMonth26 m + stampSelf26 (pos a.selfEmployment)
    (AmTax.taxOn (pos a.wages + pos a.selfEmployment), socW + socS, stamp)
  let adultEarnTaxes := rows.map (·.1)
  let earnTax := sumInts adultEarnTaxes
  let soc := sumInts (rows.map (·.2.1))
  let stamp := sumInts (rows.map (·.2.2))
  let rent := pos c.rentalIncome
  let rentTax := AmTax.pct AmTax.rentRate rent + AmTax.pct AmTax.rentRate (pos (rent - AmTax.rentExtraFrom))
  let intTax := AmTax.pct AmTax.depositRate (pos c.interest)
  let divTax := AmTax.pct AmTax.divRate (pos c.dividends)
  let cgTax := AmTax.pct AmTax.propRate (pos c.capitalGains)
  let capTax := rentTax + intTax + divTax + cgTax
  let grossTax := earnTax + capTax
  let tbElig := textbookRentalEligible c
  let healthExp := pos ((c.int? "socialHealthExpenses").getD 0)
  let eduExp := pos ((c.int? "socialEducationExpenses").getD 0)
  let socialCredit := socialExpenseCredit adultEarnTaxes capTax healthExp (tbElig + eduExp)
  let netIncomeTax := grossTax - socialCredit
  let ccBen := childcareBenefit26 c
  let thirdBen := thirdChildBenefit26 c
  let totalBenefits := ccBen + thirdBen
  Out.make c "AM" "AMD" netIncomeTax
    (surtaxes := [("stampDuty", stamp)]) (employeeSocial := soc) (benefits := totalBenefits)
    (detail := [Out.d "taxableIncome" (sumInts (c.adults.map fun a => pos a.wages + pos a.selfEmployment)),
      Out.d "earningsTax" earnTax, Out.d "socialPayment" soc, Out.d "stampDuty" stamp,
      Out.d "interestTax" intTax, Out.d "dividendTax" divTax, Out.d "rentTax" rentTax, Out.d "propertyGainTax" cgTax,
      Out.d "textbookRentalEligible" tbElig, Out.d "socialExpenseCredit" socialCredit,
      Out.d "childcareBenefit" ccBen, Out.d "thirdChildBenefit" thirdBen,
      Out.dStr "note" "2026: 20 % (TC art. 150(1)) less art. 147.1/158(3) social-expense credit (Decree 1067-N); funded-pension social payment HO-244-N art. 6 for those born 1974+ (age 52 or less at the end of 2026); stamp duty HO-245-N art. 12 as amended by HO-477-N (17.12.2025, in force 01.01.2026); state child benefits HO-154-N Ch. 6.1 & 7.1 (Decrees 194-N & 1566-N)"])
    (unsupported := (if c.adults.any (fun a => a.age == 52 || a.age == 53) then ["social payment: ages 52-53 straddle the 1 January 1974 birth date (HO-244-N art. 5(1)); age 52 treated as born 1974"] else []) ++
      (if !c.children.isEmpty then
        ["one-time childbirth lump-sum benefit (HO-154-N art. 25) not modelled",
         "social-expense credit (TC art. 147.1) assumes RA resident citizen declarant; optional health/tuition expenses require socialHealthExpenses / socialEducationExpenses inputs",
         "exact birth month within the year not modelled for state child benefits (age 0 childcare uses 9 months after 70-day waiting period; 3rd-child cohort born >= 2022-01-01 uses age <= 4)"]
       else []) ++
      ["voluntary social payment of those born before 1974 (art. 5(1)(2)) not modelled",
       "wages assumed paid evenly over 12 months (social payment and stamp duty are monthly)",
       "turnover-tax and micro-enterprise regimes for entrepreneurs not modelled (general regime, 20 %)",
       "interest assumed bank-deposit interest (art. 150(5.1), 10 %)",
       "art. 6(7) combined cap across salary and entrepreneurial income not modelled"])

def k26 : Country :=
  { AmTax.country with
    name := "Armenia 2026 (income tax + social payment + stamp duty + child benefits)", year := "2026",
    compute := out26, computeWith := fun _ c => out26 c }

def evidence : String :=
  "Tax Code art. 150 unchanged for 2026 (armenia-law, 2025-07-01 vs 2026-11-22); TC arts. 147.1, 156(4.1)(3), 158(3) social-expense credit (Decree 1067-N amended 12.02.26 N 140-N, arlis.am/hy/acts/220792/latest); Law on Funded Pensions art. 6 identical (law/64546/6.md @ d95ceaba718b), minimum wage 75 000 unchanged (research am.json pit; errata 2026-11-22, A); art. 5 (1) (1) born 1974+ = age 52 or less at the end of 2026; stamp duty HO-245-N art. 12 amended by HO-477-N of 17.12.2025 (in force 01.01.2026, arlis.am/hy/acts/218648 & 230046, A); state child benefits HO-154-N arts. 26.1-26.2 & 28.2-28.4, HO-482-N art. 17, Decrees 194-N & 1566-N (arlis.am/hy/acts/87738/latest, 221341/latest, 203345/latest)"

/- 400 000 a month, age 35, no children: income tax 960 000, social 240 000 in both years; stamp duty 12 000 in 2026 vs 66 000 in 2025; benefits 0. -/
def h35 : HouseholdLine := { id := "a", adults := [{ age := 35, wages := 4800000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h35).incomeTax = 960000 ∧ (k26.computeWith [] h35).employeeSocial = 240000 ∧ (k26.computeWith [] h35).benefits = 0
#guard (k26.computeWith [] h35).surtaxes = [("stampDuty", 12000)] ∧ (AmTax.country.computeWith [] h35).surtaxes = [("stampDuty", 66000)]
#guard stampMonth26 1000000 = 1000 ∧ stampMonth26 1000001 = 15000
#guard stampSelf26 12000000 = 12000 ∧ stampSelf26 12000001 = 120000
#guard (k26.computeWith [] h35).employeeSocial = (AmTax.country.computeWith [] h35).employeeSocial
/- Year boundary: age 52 pays in 2026 (born 1974), not in the 2025 model; age 53 pays in neither. -/
def h52 : HouseholdLine := { id := "a", adults := [{ age := 52, wages := 4800000 }] }
def h53 : HouseholdLine := { id := "a", adults := [{ age := 53, wages := 4800000 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h52).employeeSocial = 240000 ∧ (AmTax.country.computeWith [] h52).employeeSocial = 0
#guard (k26.computeWith [] h53).employeeSocial = 0
#guard (k26.computeWith [] h52).incomeTax = (AmTax.country.computeWith [] h52).incomeTax

/- 2026 child effect: 3 children ages 4, 7, 10 -> 2 school-age (6 000 AMD textbook credit) + 3rd child age 4 (600 000 AMD benefit). -/
def h3c : HouseholdLine := { id := "c3", adults := [{ age := 35, wages := 4800000 }], children := [{ age := 4 }, { age := 7 }, { age := 10 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h3c).incomeTax = 954000 ∧ (k26.computeWith [] h3c).benefits = 600000
/- Toddler age 1 -> 12 * 31 600 = 379 200 AMD childcare benefit; no school credit. -/
def h1t : HouseholdLine := { id := "c1", adults := [{ age := 35, wages := 4800000 }], children := [{ age := 1 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] h1t).incomeTax = 960000 ∧ (k26.computeWith [] h1t).benefits = 379200
/- Multiple birth tie rule (HO-154-N art. 26.2(3)): ages 7, 3, 3 -> both twins have rank 3 -> 1 200 000 AMD benefit + 3 000 credit for age 7. -/
def hTwins : HouseholdLine := { id := "tw", adults := [{ age := 35, wages := 4800000 }], children := [{ age := 7 }, { age := 3 }, { age := 3 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hTwins).incomeTax = 957000 ∧ (k26.computeWith [] hTwins).benefits = 1200000
/- Non-refundability (TC art. 158(3)): zero income -> 0 income tax (never negative), benefits still paid. -/
def hZero : HouseholdLine := { id := "z", adults := [{ age := 35, wages := 0 }], children := [{ age := 4 }, { age := 7 }, { age := 10 }] }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (k26.computeWith [] hZero).incomeTax = 0 ∧ (k26.computeWith [] hZero).benefits = 600000
/- Spouse-swap symmetry for couples with unequal wages and explicit social expenses. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard socialExpenseCredit [960000, 120000] 0 60000 120000 = socialExpenseCredit [120000, 960000] 0 60000 120000
#guard socialExpenseCredit [960000] 0 60000 120000 = 100000
#guard socialExpenseCredit [960000] 0 60000 0 = 50000
#guard socialExpenseCredit [960000, 960000] 0 60000 120000 = 180000

end AmGlobal.Y2026.Pit
