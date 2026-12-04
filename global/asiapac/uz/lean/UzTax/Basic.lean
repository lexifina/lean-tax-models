import TaxKernel.World

/-!
# Uzbekistan: personal income tax (Tax Code of 30.12.2019, Section XI), tax year 2025

Statute read: the official Russian text on lex.uz (Ministry of Justice), version in force on 01.01.2025
(`https://lex.uz/pages/getpage.aspx?lact_id=4674893&ONDATE=01.01.2025`; lex.uz text verified 2026-11-27).
The dated versions listed for 2025 (17.04, 22.04, 08.05, 17.05, 17.06, 26.06, 06.08, 22.08, 27.09, 20.10, 17.12,
25.12, 30.12) are to be checked for arts. 378 and 381 (see PROGRESS).
* art. 381 part 1: "Доходы физического лица — резидента Республики Узбекистан подлежат налогообложению по
  налоговой ставке 12 процентов"
* art. 381 part 2: "Доходы, в виде дивидендов и процентов облагаются налогом по налоговой ставке 5 процентов"
* art. 378 item 13: "проценты и выигрыши по вкладам в банках" are not taxed.
* "государственные пенсии, пособия, установленные законодательством" are not taxed (see `uz/law` excerpt).
* art. 385 part 7: "Исчисленная сумма налога уменьшается на сумму обязательных ежемесячных взносов на
  индивидуальные накопительные пенсионные счета физических лиц, начисленных в порядке, установленном
  законодательством." — the computed PIT is reduced by the obligatory monthly funded-pension contributions.
  The rate is set annually by Cabinet of Ministers (Law 702-II art. 10,
  `https://lex.uz/pages/getpage.aspx?lact_id=700453`): "устанавливается Кабинетом Министров Республики
  Узбекистан ежегодно при формировании Государственного бюджета."  For 2025 the rate is 0.1 % (10 bp) of wages
  (confirmed by Genix ERP payroll reference, git 42e6e146a5a9, 2026-08-15).  The contribution is booked as
  `employeeSocial` (OECD 2100) even though it reduces the PIT due.
  Computation is monthly (art. 385 p.7: "ежемесячных"): monthly wage = halfUp(annual/12); PIT and pension
  computed on monthly figure with halfUp rounding, multiplied by 12 for the annual amount.
No personal allowance. Social tax (12 %) is the employer's (art. 405).
-/

namespace UzTax
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

def rate : Int := 1200        -- art. 381 part 1
def sched : Schedule := Schedule.flat rate
def divIntRate : Int := 500   -- art. 381 part 2

/-- Monthly wage: annual wage divided by 12, rounded half-up. -/
def monthlyWage (annual : Int) : Int := divR .halfUp annual 12

/-- Obligatory funded-pension contribution (0.1 % of monthly wages per adult × 12),
    credited against PIT (art. 385 part 7: "ежемесячных взносов").
    Monthly amount rounded half-up; annual = monthly × 12. -/
def pensionContrib (c : Canon) : Int :=
  12 * sumInts (c.adults.map fun a => divR .halfUp (10 * monthlyWage (pos a.wages)) 10000)

/-- Annual wages PIT computed monthly (art. 385: monthly withholding): monthly wage × rate × 12. -/
def annualWageTax (annual : Int) : Int :=
  12 * divR .halfUp (rate * monthlyWage annual) 10000

/-- TC arts. 385(3)(1), 394 (2025): "не превышает сто миллионов сумов";
"фактически произведенные и документально подтвержденные расходы".
`annualDeclaration` records a valid election under art. 385(4), not mere filing.
ZRU-1108 removes this category from 1 January 2026 (official art. 385 Uzbek text).
Held official copies and SHA256: ownuz/law_2025.source.json, law_2026.source.json. -/
def annualDeclarant (c : Canon) (i : Nat) : Bool :=
  let a := (arrField c.raw "adults")[i]?.getD Lean.Json.null
  let sales := intField a "businessRevenue" (-1)
  c.year == 2025 && boolField a "registeredEntrepreneur" &&
    boolField a "annualDeclaration" && boolField a "taxResident" true &&
    boolField c.raw "taxResident" true && boolField a "resident" true && boolField c.raw "resident" true &&
    sales >= 0 && sales <= 100000000 && intField a "documentedBusinessExpenses" (-1) >= 0

/-- Household property amounts use the existing equal allocation between two adults. -/
def propertyShare (c : Canon) (i : Nat) (x : Int) : Int :=
  if c.adults.length <= 1 then pos x
  else if i == 0 then half1 (pos x) else if i == 1 then half2 (pos x) else 0

/-- 2026 self-employment / individual-entrepreneur tax (Tax Code of the Republic of Uzbekistan,
    as amended by Law O'RQ-1108 / ЗРУ-1108 of 25.12.2025, effective 01.01.2026;
    official Uzbek text: `https://lex.uz/docs/4674902`, copy SHA-256 `4fef9733f3c8f18cc2f4e50254db6dfcac95ce1d3577082f38219f64e654b8f4`;
    official Russian text: `https://lex.uz/ru/docs/4674893`, copy SHA-256 `4f8075fc09b50b9ed0559a93530fffdfd0394ffd81785dbeb02d13872666e52e`):
    * Art. 461(1)(2): «tovarlarni (xizmatlarni) realizatsiya qilishdan olingan daromadi bir milliard soʻmdan
      oshmagan yakka tartibdagi tadbirkorlar va oʻzini oʻzi band qilgan shaxslar» / «индивидуальные предприниматели
      и самозанятые лица, доход которых от реализации товаров (услуг) за налоговый период не превышает один
      миллиард сумов» (threshold 1 000 000 000 UZS, modelled).
    * Art. 467(1)(5): «Yakka tartibdagi tadbirkorlar va oʻzini oʻzi band qilgan shaxslar — 1» (1 % turnover tax,
      modelled); Art. 365(2): turnover-taxed business income is not an object of PIT (modelled).
    * Art. 462(7): «Soliq davri davomida jami daromadi bir milliard soʻmdan oshgan soliq toʻlovchilar, shu jumladan
      yangi tashkil etilgan yuridik shaxslar va yangi roʻyxatdan oʻtgan yakka tartibdagi tadbirkorlar, oʻzini oʻzi
      band qilgan shaxslar jami daromadi koʻrsatilgan miqdorga yetgan kundan eʼtiboran qoʻshilgan qiymat soligʻini
      va foyda soligʻini toʻlashga oʻtadi» — prospective transition from the day 1 000 000 000 UZS is reached
      (modelled: 1 % turnover tax retained on the first 1 000 000 000 UZS; Art. 361(2) excludes pre-transition
      turnover-taxed income from profit tax).
    * Art. 462(20), Art. 294(1)(5), Art. 295(4), Art. 360, Art. 337(1)(12): above 1 000 000 000 UZS, self-employed
      persons pay taxes (except social tax) as individual entrepreneurs, transitioning prospectively to 15 % profit
      tax («Qolgan soliq toʻlovchilar, bundan 1 — 11-bandlarda koʻrsatilganlar mustasno — 15», modelled on the
      excess above 1 000 000 000 UZS).
    * Conditions not modelled: deductible business expenses and optional 25 % simplified profit-tax base upon
      notification (Art. 360), output/input VAT on post-threshold supplies (Art. 237(1)(2), Art. 258(1)),
      restricted-activity/importer exclusions from turnover tax (Art. 461(2)), pro-rata threshold for newly
      registered taxpayers (Art. 462(8)), and conditional 6-month accounting-expense credit (Art. 483). -/
def seTurnoverLimit26 : Int := 1000000000
def seTurnoverRate26 : Int := 100     -- 1 % (TC art. 467(1)(5), eff. 01.01.2026)
def seProfitTaxRate26 : Int := 1500   -- 15 % (TC art. 337(1)(12), eff. 01.01.2026)

def seTax26 (b : Int) : Int :=
  if b ≤ seTurnoverLimit26 then
    divR .halfUp (seTurnoverRate26 * b) 10000
  else
    divR .halfUp (seTurnoverRate26 * seTurnoverLimit26) 10000 +
      divR .halfUp (seProfitTaxRate26 * (b - seTurnoverLimit26)) 10000

def out (c : Canon) : Out :=
  let rows := c.adults.zipIdx.map fun (a, i) =>
    if annualDeclarant c i then
      let raw := (arrField c.raw "adults")[i]?.getD Lean.Json.null
      -- TC arts. 370, 381, 394: "а также других доходов, указанных в статье 370";
      -- ordinary annual aggregate at "12 процентов", before the pension-account credit.
      let b := pos (pos a.wages + intField raw "businessRevenue" -
        intField raw "documentedBusinessExpenses" + propertyShare c i c.rentalIncome +
        propertyShare c i c.capitalGains)
      (pct rate b, b)
    else
      -- 2 Dec 2026: Tax Code art. 378 п. 16 (lex.uz/ru/docs/4674893): wages «направляемые на ... индивидуальные накопительные
      -- пенсионные счета граждан в Народном банке Республики Узбекистан на добровольной основе» are not taxed; the
      -- household's `pensionContributions` are read as such voluntary payments of the first adult.
      let b := pos (pos a.wages - (if i == 0 then pos c.pensionContributions else 0))
      (annualWageTax b, b)
  let seRows := c.adults.zipIdx.map fun (a, i) =>
    let b := if annualDeclarant c i then 0 else pos a.selfEmployment
    -- From 2026 (Law O'RQ-1108 / ЗРУ-1108, eff. 01.01.2026): 1 % turnover tax up to 1 000 000 000 UZS
    -- (TC arts. 365(2), 461(1)(2), 467(1)(5)), transitioning prospectively from the day 1 000 000 000 UZS
    -- is reached (arts. 462(7), 462(20), 361(2)) to 15 % profit tax on the excess (arts. 294(1)(5), 337(1)(12)).
    if c.year ≥ 2026 then (seTax26 b, b) else
    (sched.tax Rule.unitHalfUp b, b)
  let earnTax := sumInts (rows.map (·.1)) + sumInts (seRows.map (·.1))
  let otherInterest := (c.str? "interestSource") == some "other"
  let intTax := if otherInterest then pct divIntRate (pos c.interest) else 0
  let divTax := pct divIntRate (pos c.dividends)
  -- Art. 394: the declarant's property income is already included in the annual base.
  let declaredProperty := fun x => sumInts (c.adults.zipIdx.map fun (_, i) =>
    if annualDeclarant c i then propertyShare c i x else 0)
  let rentTax := pct rate (pos c.rentalIncome - declaredProperty c.rentalIncome)
  let cgTax := pct rate (pos c.capitalGains - declaredProperty c.capitalGains)
  -- TC art. 385(7), 2025 and 2026: "Исчисленная сумма налога уменьшается на сумму
  -- обязательных ежемесячных взносов на индивидуальные накопительные пенсионные счета".
  -- Credit the same contribution that is reported separately; no refundable excess.
  let pensionCredit := min (earnTax + intTax + divTax + rentTax + cgTax) (pensionContrib c)
  Out.make c "UZ" "UZS" (earnTax + intTax + divTax + rentTax + cgTax - pensionCredit)
    (employeeSocial := pensionContrib c)
    (detail := [Out.d "taxableIncome" (sumInts ((rows.map (·.2)) ++ (seRows.map (·.2)))), Out.d "earningsTax" earnTax,
      Out.d "dividendTax" divTax, Out.d "interestTax" intTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "12 % monthly (TC art. 381, 385); dividends and interest 5 %; bank-deposit interest exempt (art. 378(13)); funded-pension contribution 0.1 % of wages (art. 385 p.7) in employeeSocial"])
    (unsupported := ["self-employment: 2025: 12 % on the given profit; from 2026: 1 % turnover tax up to 1 000 000 000 sum (arts. 365(2), 461(1)(2), 467(1)(5)) and prospective 15 % profit tax on the excess above 1 000 000 000 sum (arts. 294(1)(5), 337(1)(12), 361(2), 462(7), 462(20)); deductible expenses, optional 25 % base (art. 360), post-threshold VAT (arts. 237(1)(2), 258(1)) and activity exclusions (art. 461(2)) not modelled",
       "interest assumed bank-deposit interest: exempt (art. 378(13)); interestSource=other gives 5 %",
       "capital gains taxed at 12 %; exemptions for property held long term not modelled",
       "pensions assumed state pensions: exempt",
       "dated versions after 01.01.2025 not yet compared for arts. 378/381"])

def country : Country := { code := "UZ", name := "Uzbekistan (PIT)", currency := "UZS", year := "2025", compute := out }

theorem sched_progressive : sched.progressive = true := by decide

#guard (out { id := "u", adults := [{ wages := 40119958 }] }).incomeTax = 4774284
#guard (out { id := "u", adults := [{ wages := 40119958 }] }).employeeSocial = 40116
#guard (out { id := "u", adults := [{ wages := 87548408 }] }).employeeSocial = 87552
#guard (out { id := "u", adults := [{ wages := 60000000 }] }).incomeTax = 7140000
#guard (out { id := "u", adults := [{ wages := 60000000 }] }).employeeSocial = 60000

#guard (out { id := "sent", year := 2025, adults := [{ wages := 120000000 }] }).incomeTax = 14280000
#guard (out { id := "sent", year := 2026, adults := [{ wages := 120000000 }] }).incomeTax = 14280000

#guard (out { id := "se26_lim", year := 2026, adults := [{ selfEmployment := 1000000000 }] }).incomeTax = 10000000
#guard (out { id := "se26_over1", year := 2026, adults := [{ selfEmployment := 1000000001 }] }).incomeTax = 10000000
#guard (out { id := "se26_over100", year := 2026, adults := [{ selfEmployment := 1000000100 }] }).incomeTax = 10000015
#guard (out { id := "se26_over100m", year := 2026, adults := [{ selfEmployment := 1100000000 }] }).incomeTax = 25000000
#guard (out { id := "se25_lim", year := 2025, adults := [{ selfEmployment := 1000000000 }] }).incomeTax = 120000000
#guard (out { id := "se25_over1", year := 2025, adults := [{ selfEmployment := 1000000001 }] }).incomeTax = 120000000

end UzTax
