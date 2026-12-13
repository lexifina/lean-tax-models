import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Uzbekistan: personal income tax (Tax Code of 30.12.2019, Section XI), tax years 2025–2026

Statute read: the official Russian text on lex.uz (Ministry of Justice), version in force on 01.01.2025
(`https://lex.uz/pages/getpage.aspx?lact_id=4674893&ONDATE=01.01.2025`; lex.uz text verified 2026-11-27),
and consolidated official texts in force on 01.01.2026 (`https://lex.uz/ru/docs/4674893`,
`https://lex.uz/docs/4674902`).
* art. 381 part 1: "Доходы физического лица — резидента Республики Узбекистан подлежат налогообложению по
  налоговой ставке 12 процентов"
* art. 381 part 2: "Доходы, в виде дивидендов и процентов облагаются налогом по налоговой ставке 5 процентов"
* art. 378 item 13: "проценты и выигрыши по вкладам в банках" are not taxed.
* art. 378 item 1: "государственные пенсии, пособия, установленные законодательством" are not taxed.
* art. 380 part 1 items 5–6 (modelled from 2026): partial PIT exemption of 1.41 × MROT per month for
  single mothers and non-pensioner widows/widowers with two or more children under 16 (and art. 380 part 6
  extending it to interest, dividends and rental income); 2026 MROT set by Presidential Decrees UP-91
  (02.06.2025, `https://lex.uz/ru/docs/7553336`) and UP-115 (23.06.2026, `https://lex.uz/ru/docs/8283680`).
* Social Register child benefit (`детское пособие`, modelled from 2026): Presidential Decrees UP-258
  (26.12.2025, `https://lex.uz/ru/docs/7952183`), UP-91, UP-115, Cabinet of Ministers Decree PKM 35
  (29.01.2026, `https://lex.uz/docs/8027513`), and 2026 minimum consumer expenditure (МПР = 715,000 UZS/mo,
  National Statistics Committee release of 04.03.2026).
* art. 385 part 7: "Исчисленная сумма налога уменьшается на сумму обязательных ежемесячных взносов на
  индивидуальные накопительные пенсионные счета физических лиц, начисленных в порядке, установленном
  законодательством." — the computed PIT is reduced by the obligatory monthly funded-pension contributions.
  The rate is set annually by Cabinet of Ministers (Law 702-II art. 10,
  `https://lex.uz/ru/docs/391377`): "устанавливается Кабинетом Министров Республики
  Узбекистан ежегодно при формировании Государственного бюджета."  For 2025–2026 the rate is 0.1 % (10 bp)
  of wages.  The contribution is booked as `employeeSocial` (OECD 2100) even though it reduces the PIT due.
  Computation is monthly (art. 385 p.7: "ежемесячных"): monthly wage = halfUp(annual/12); PIT and pension
  computed on monthly figure with halfUp rounding, multiplied by 12 for the annual amount.
No general personal allowance. Social tax (12 %) is the employer's (art. 405).
-/

namespace UzTax
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

def rate : Int := 1200        -- art. 381 part 1
def sched : Schedule := Schedule.flat rate

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def divIntRate : Int := 500   -- art. 381 part 2

/-- Monthly wage: annual wage divided by 12, rounded half-up. -/
def monthlyWage (annual : Int) : Int := divR .halfUp annual 12

/-- Obligatory funded-pension contribution (0.1 % of monthly wages per adult × 12),
    credited against PIT (art. 385 part 7: "ежемесячных взносов").
    Monthly amount rounded half-up; annual = monthly × 12. -/
def pensionContrib (c : HouseholdLine) : Int :=
  12 * sumInts (c.adults.map fun a => divR .halfUp (10 * monthlyWage (pos a.wages)) 10000)

/-- Annual wages PIT computed monthly (art. 385: monthly withholding): monthly wage × rate × 12. -/
def annualWageTax (annual : Int) : Int :=
  12 * divR .halfUp (rate * monthlyWage annual) 10000

/-- Tax Code of Uzbekistan (ZRU-599, consolidated text in force 01.01.2026,
    `https://lex.uz/ru/docs/4674893`, SHA-256 `4f8075fc09b50b9ed0559a93530fffdfd0394ffd81785dbeb02d13872666e52e`),
    Art. 380(1)(5)–(6) and Art. 380(6):
    * «Освобождаются от налогообложения частично (по доходам в размере 1,41-кратной минимального
      размера оплаты труда... за каждый месяц, в котором получены эти доходы) следующие налогоплательщики:
      5) одинокие матери, имеющие двух и более детей до шестнадцати лет...
      6) вдовы и вдовцы, имеющие двух и более детей до шестнадцати лет и не получающие пенсию по случаю
      потери кормильца.»
    * Art. 380(6): «Налоговые льготы, перечисленные в части первой настоящей статьи, распространяются
      также на доходы налогоплательщика, полученные в виде процентов и дивидендов, а также на доходы,
      полученные от сдачи имущества в аренду.»
    2026 MROT:
    * Jan–Aug 2026 (8 months): 1,271,000 UZS/mo (Presidential Decree UP-91 of 02.06.2025, Clause 3(б)(i),
      `https://lex.uz/ru/docs/7553336`, SHA-256 `3a7197dfd3e0d4f64503fae3b58479675f0a90df145a009752ec212db1dc5081`:
      «минимальный размер оплаты труда — 1 271 000 сумов в месяц»); 1.41 × 1,271,000 = 1,792,110 UZS/mo.
    * Sep–Dec 2026 (4 months): 1,360,000 UZS/mo (Presidential Decree UP-115 of 23.06.2026, Clause 3(б)(i),
      `https://lex.uz/ru/docs/8283680`, SHA-256 `580b48ead99dab809126321f57b521f1ea376e1ca35152f7f77133b552abdc7e`:
      «минимальный размер оплаты труда — 1 360 000 сумов в месяц»); 1.41 × 1,360,000 = 1,917,600 UZS/mo.
    * Annual 2026 exempt amount: 8 × 1,792,110 + 4 × 1,917,600 = 22,007,280 UZS.
    Conditions:
    * unmarried household with ≥ 2 children under 16 (modelled);
    * widowed / survivorPension / singleMother / sex (optional input flags; when omitted on a single-adult
      household, defaults to qualifying single parent; male without `widowed: true` or `singleMother: true`
      does not qualify);
    * civil-registry certificate per child (not modelled). -/
def art380ExemptJanAug26 : Int := 1792110   -- 1.41 × 1,271,000 (UP-91, Jan–Aug 2026)
def art380ExemptSepDec26 : Int := 1917600   -- 1.41 × 1,360,000 (UP-115, Sep–Dec 2026)
def art380ExemptAnnual26 : Int := 8 * art380ExemptJanAug26 + 4 * art380ExemptSepDec26

private def optBoolJson (j : Lean.Json) (k : String) : Option Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => some b
  | _ => none

private def optStrJson (j : Lean.Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

private def flagBool (c : HouseholdLine) (i : Nat) (k : String) : Option Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null
  match optBoolJson a k with
  | some b => some b
  | none => if i == 0 then c.bool? k else none

private def flagStr (c : HouseholdLine) (i : Nat) (k : String) : Option String :=
  let a := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null
  match optStrJson a k with
  | some s => some s
  | none => if i == 0 then c.str? k else none

/-- Whether adult `i` qualifies for the Art. 380(1)(5)–(6) partial PIT exemption in 2026. -/
def art380SingleParent26 (c : HouseholdLine) (i : Nat) : Bool :=
  if c.year < 2026 || c.married || c.childrenUnder 16 < 2 then false
  else
    let widowed := (flagBool c i "widowed").getD false
    let survivorPension := (flagBool c i "survivorPension").getD false
    let singleMother := flagBool c i "singleMother"
    let sexStr := (flagStr c i "sex").orElse (fun _ => flagStr c i "gender")
    let isMale := match sexStr with
      | some s => let l := s.toLower; l == "m" || l == "male"
      | none => false
    if widowed then !survivorPension
    else match singleMother with
      | some true => true
      | some false => false
      | none =>
        if isMale || survivorPension then false
        else c.adults.length == 1 && i == 0

/-- 2026 monthly wage PIT with Art. 380(1)(5)–(6) partial exemption (8 months UP-91 + 4 months UP-115). -/
def annualWageTaxArt380_26 (annual : Int) : Int :=
  let m := monthlyWage annual
  8 * divR .halfUp (rate * pos (m - art380ExemptJanAug26)) 10000 +
    4 * divR .halfUp (rate * pos (m - art380ExemptSepDec26)) 10000

/-- 2026 annual taxable wages after Art. 380(1)(5)–(6) exemption. -/
def taxableWagesArt380_26 (annual : Int) : Int :=
  let m := monthlyWage annual
  8 * pos (m - art380ExemptJanAug26) + 4 * pos (m - art380ExemptSepDec26)

/-- Unused portion of the annual 2026 Art. 380(1)(5)–(6) exemption after wages, available against
    rental income, interest and dividends under Art. 380(6). -/
def unusedArt380_26 (annualWages : Int) : Int :=
  let m := monthlyWage annualWages
  let used := 8 * min m art380ExemptJanAug26 + 4 * min m art380ExemptSepDec26
  pos (art380ExemptAnnual26 - used)

/-- Social Register child benefit (`детское пособие` / `болалар нафақаси`), 2026:
    * Presidential Decree UP-258 of 26.12.2025 (eff. 01.02.2026, `https://lex.uz/ru/docs/7952183`,
      SHA-256 `e9b656dd83a93e2d61b987b2fdd2941273321c2658d6384d34055096986f9c3e`), Clauses 3 & 5:
      unified Social Register for low-income families with monthly per-capita income below МПР.
    * Cabinet of Ministers Decree PKM 35 of 29.01.2026 (eff. 02.02.2026, `https://lex.uz/docs/8027513`,
      SHA-256 `4151f072fce634e7a38ffd77c4503d937bce643bf11fdc8f6d23634cf7b651f4`), Annex 1 Clauses 18–20
      (gross per-capita family income < МПР) & Annex 3 Clauses 2, 13 (benefit paid for children < 18,
      base rate determined by youngest child `< 3` vs `3–17`).
    * 2026 МПР: 715,000 UZS/person/month (National Statistics Committee of Uzbekistan press release of
      04.03.2026, `https://stat.uz/ru/press-tsentr/novosti-goskomstata/67180-minimal-istemol-kharazhatlari-ijmati-t-risida-3`,
      SHA-256 `057927635e71e3c8cffd4c955582b1809d193a0aa29b99208900be950c9eb57b`: «стоимость минимальных
      потребительских расходов, рассчитанная на 2026 год, в расчёте на душу населения в месяц составила
      715 тыс. сумов»).
    * Monthly rates, Jan–Jun 2026 (UP-91 Clause 1(в), `https://lex.uz/ru/docs/7553336`):
      360,000 UZS (one youngest child < 3) or 275,000 UZS (one child 3–17), +165,000 UZS (2nd child),
      +110,000 UZS (each 3rd+ child).
    * Monthly rates, Jul–Dec 2026 (UP-115 Clause 1(в), `https://lex.uz/ru/docs/8283680`, +7% from 1 Jul 2026):
      «386 000 сумов — на одного младшего ребенка в возрасте до 3 лет, 295 000 сумов — на одного ребенка
      в возрасте от 3 лет до 18 лет; 177 000 сумов — дополнительно на второго ребенка в семье;
      118 000 сумов — дополнительно на третьего и каждого следующего ребенка в семье».
    * Annual 2026 totals (6 × Jan–Jun + 6 × Jul–Dec): 4,476,000 (youngest < 3) or 3,420,000 (youngest 3–17),
      +2,052,000 (2nd child), +1,368,000 (each 3rd+ child). Exempt from PIT under TC Art. 378(1).
    * Conditions modelled: year ≥ 2026, children < 18, per-capita gross income < 715,000 UZS/mo
      (`c.gross < 12 * familySize * 715000`), optional `socialRegister: false` opt-out flag.
    * Conditions not modelled: property/vehicle/deposit asset tests and formal employment checks (PKM 35). -/
def mprMonthly26 : Int := 715000

def childBenefit26 (c : HouseholdLine) : Int :=
  if c.year < 2026 || c.bool? "socialRegister" == some false then 0
  else
    let kids18 := c.children.filter (·.age < 18)
    let nKids := kids18.length
    let famSize : Int := Int.ofNat (c.adults.length + c.children.length)
    if nKids == 0 || famSize ≤ 0 || c.gross ≥ 12 * famSize * mprMonthly26 then 0
    else
      let base := if kids18.any (·.age < 3) then 4476000 else 3420000
      let second := if nKids ≥ 2 then 2052000 else 0
      let extra := if nKids ≥ 3 then Int.ofNat (nKids - 2) * 1368000 else 0
      base + second + extra

/-- TC arts. 385(3)(1), 394 (2025): "не превышает сто миллионов сумов";
"фактически произведенные и документально подтвержденные расходы".
`annualDeclaration` records a valid election under art. 385(4), not mere filing.
ZRU-1108 removes this category from 1 January 2026 (official art. 385 Uzbek text).
Held official copies and SHA256: ownuz/law_2025.source.json, law_2026.source.json. -/
def annualDeclarant (c : HouseholdLine) (i : Nat) : Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null
  let sales := TaxKernel.K.«businessRevenue».int a (-1)
  c.year == 2025 && TaxKernel.K.«registeredEntrepreneur».bool a &&
    TaxKernel.K.«annualDeclaration».bool a && TaxKernel.K.«taxResident».bool a true &&
    TaxKernel.K.«taxResident».bool c.raw true && TaxKernel.K.«resident».bool a true && TaxKernel.K.«resident».bool c.raw true &&
    sales >= 0 && sales <= 100000000 && TaxKernel.K.«documentedBusinessExpenses».int a (-1) >= 0

/-- Household property amounts use the existing equal allocation between two adults. -/
def propertyShare (c : HouseholdLine) (i : Nat) (x : Int) : Int :=
  if c.adults.length <= 1 then pos x
  else if i == 0 then half1 (pos x) else if i == 1 then half2 (pos x) else 0

/-- 2026 self-employment / individual-entrepreneur tax (Tax Code of the Republic of Uzbekistan,
    as amended by Law O'RQ-1108 / ЗРУ-1108 of 25.12.2025, effective 01.01.2026;
    official Uzbek text: `https://lex.uz/docs/4674902`, held copy SHA-256 `4fef9733f3c8f18cc2f4e50254db6dfcac95ce1d3577082f38219f64e654b8f4`;
    official Russian text: `https://lex.uz/ru/docs/4674893`, held copy SHA-256 `4f8075fc09b50b9ed0559a93530fffdfd0394ffd81785dbeb02d13872666e52e`):
    * Art. 461(1)(2): «tovarlarni (xizmatlarni) realizatsiya qilishdan olingan daromadi bir milliard soʻmdan
      oshmagan yakka tartibdagi tadbirkorlar va oʻzini oʻzi band qilgan shaxslar» / «индивидуальные предприниматели
      и самозанятые лица, доход которых от реализации товаров (услуг) за налоговый период не превышает один
      миллиард сумов» (threshold 1 000 000 000 UZS, modelled).
    * Art. 467(1)(5): «Yakka tartibdagi tadbirkorlar va oʻzini oʻzi band qilgan shaxslar — 1» (1 % turnover tax,
      modelled); Art. 365(2): turnover-taxed business income is not an object of PIT (modelled).
    * Art. 462(7): «Soliq davri davomida jami daromadi bir milliard soʻmdan oshgan soliq toʻlovchilar, shu jumladan
      yangi tashkil etilgan yuridik shaxslar va yangi roʻyxatdan oʻtgan yakka tartibdagi tadbirkorlar, oʻzini oʻzi
      band qilgan shaxslar jami daromadi koʻrsatilgan miqdorga yetgan kundan eʼtiboran qoʻshilgan qiymat
      soligʻini va foyda soligʻini toʻlashga oʻtadi» (prospective transition at 1 000 000 000 UZS, modelled).
    * Art. 361(2), Art. 462(20), Art. 294(1)(5), Art. 295(4), Art. 360, Art. 337(1)(12): above 1 000 000 000 UZS, self-employed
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

def out (c : HouseholdLine) : Out :=
  let rows := c.adults.zipIdx.map fun (a, i) =>
    if annualDeclarant c i then
      let raw := (TaxKernel.K.«adults».arr c.raw)[i]?.getD Lean.Json.null
      -- TC arts. 370, 381, 394: "а также других доходов, указанных в статье 370";
      -- ordinary annual aggregate at "12 процентов", before the pension-account credit.
      let b := pos (pos a.wages + TaxKernel.K.«businessRevenue».int raw -
        TaxKernel.K.«documentedBusinessExpenses».int raw + propertyShare c i c.rentalIncome +
        propertyShare c i c.capitalGains)
      (pct rate b, b, (0 : Int))
    else
      -- 2 Dec 2026: Tax Code art. 378 п. 16 (lex.uz/ru/docs/4674893): wages «направляемые на ... индивидуальные накопительные
      -- пенсионные счета граждан в Народном банке Республики Узбекистан на добровольной основе» are not taxed; the
      -- household's `pensionContributions` are read as such voluntary payments of the first adult.
      let b := pos (pos a.wages - (if i == 0 then pos c.pensionContributions else 0))
      if art380SingleParent26 c i then
        (annualWageTaxArt380_26 b, taxableWagesArt380_26 b, unusedArt380_26 b)
      else
        (annualWageTax b, b, 0)
  let anyArt380 := c.adults.zipIdx.any fun (_, i) => art380SingleParent26 c i
  let unusedArt380 := sumInts (rows.map (·.2.2))
  let seRows := c.adults.zipIdx.map fun (a, i) =>
    let b := if annualDeclarant c i then 0 else pos a.selfEmployment
    -- From 2026 (Law O'RQ-1108 / ЗРУ-1108, eff. 01.01.2026): 1 % turnover tax up to 1 000 000 000 UZS
    -- (TC arts. 365(2), 461(1)(2), 467(1)(5)), transitioning prospectively from the day 1 000 000 000 UZS
    -- is reached (arts. 462(7), 462(20), 361(2)) to 15 % profit tax on the excess (arts. 294(1)(5), 337(1)(12)).
    if c.year ≥ 2026 then (seTax26 b, b) else
    (sched.tax Rule.unitHalfUp b, b)
  let earnTax := sumInts (rows.map (·.1)) + sumInts (seRows.map (·.1))
  let otherInterest := (c.str? "interestSource") == some "other"
  -- Art. 394: the declarant's property income is already included in the annual base.
  let declaredProperty := fun x => sumInts (c.adults.zipIdx.map fun (_, i) =>
    if annualDeclarant c i then propertyShare c i x else 0)
  -- Art. 380(6) (2026): unused Art. 380(1) partial exemption extends to rental income (12 %),
  -- taxable interest (5 %) and dividends (5 %); applied highest-rate first.
  let rentBase0 := pos (pos c.rentalIncome - declaredProperty c.rentalIncome)
  let remAfterRent := pos (unusedArt380 - rentBase0)
  let rentTax := pct rate (pos (rentBase0 - unusedArt380))
  let intBase0 := if otherInterest then pos c.interest else 0
  let remAfterInt := pos (remAfterRent - intBase0)
  let intTax := pct divIntRate (pos (intBase0 - remAfterRent))
  let divBase0 := pos c.dividends
  let divTax := pct divIntRate (pos (divBase0 - remAfterInt))
  let cgTax := pct rate (pos c.capitalGains - declaredProperty c.capitalGains)
  -- TC art. 385(7) & Law 702-II art. 10, 2025 and 2026: "Исчисленная сумма налога уменьшается на сумму
  -- обязательных ежемесячных взносов на индивидуальные накопительные пенсионные счета".
  -- Credit the same contribution that is reported separately; no refundable excess.
  let totalTax := earnTax + intTax + divTax + rentTax + cgTax
  let pensionCredit := min totalTax (pensionContrib c)
  let empSocial := if anyArt380 then pensionCredit else pensionContrib c
  let ben := childBenefit26 c
  Out.make c "UZ" "UZS" (totalTax - pensionCredit)
    (employeeSocial := empSocial)
    (benefits := ben)
    (detail := [Out.d "taxableIncome" (sumInts ((rows.map (·.2.1)) ++ (seRows.map (·.2)))), Out.d "earningsTax" earnTax,
      Out.d "dividendTax" divTax, Out.d "interestTax" intTax, Out.d "rentTax" rentTax, Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "12 % monthly (TC art. 381, 385); dividends and interest 5 %; bank-deposit interest exempt (art. 378(13)); funded-pension contribution 0.1 % of wages (art. 385 p.7) in employeeSocial"])
    (unsupported := ["self-employment: 2025: 12 % on the given profit; from 2026: 1 % turnover tax up to 1 000 000 000 sum (arts. 365(2), 461(1)(2), 467(1)(5)) and prospective 15 % profit tax on the excess above 1 000 000 000 sum (arts. 294(1)(5), 337(1)(12), 361(2), 462(7), 462(20)); deductible expenses, optional 25 % base (art. 360), post-threshold VAT (arts. 237(1)(2), 258(1)) and activity exclusions (art. 461(2)) not modelled",
       "interest assumed bank-deposit interest: exempt (art. 378(13)); interestSource=other gives 5 %",
       "capital gains taxed at 12 %; exemptions for property held long term not modelled",
       "pensions assumed state pensions: exempt",
       "dated versions after 01.01.2025 not yet compared for arts. 378/381"])

def country : Country := { code := "UZ", name := "Uzbekistan (PIT)", currency := "UZS", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "u", adults := [{ wages := 40119958 }] }).incomeTax = 4774284
#guard (out { id := "u", adults := [{ wages := 40119958 }] }).employeeSocial = 40116
#guard (out { id := "u", adults := [{ wages := 87548408 }] }).employeeSocial = 87552
#guard (out { id := "u", adults := [{ wages := 60000000 }] }).incomeTax = 7140000
#guard (out { id := "u", adults := [{ wages := 60000000 }] }).employeeSocial = 60000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "sent", year := 2025, adults := [{ wages := 120000000 }] }).incomeTax = 14280000
#guard (out { id := "sent", year := 2026, adults := [{ wages := 120000000 }] }).incomeTax = 14280000

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "se26_lim", year := 2026, adults := [{ selfEmployment := 1000000000 }] }).incomeTax = 10000000
#guard (out { id := "se26_over1", year := 2026, adults := [{ selfEmployment := 1000000001 }] }).incomeTax = 10000000
#guard (out { id := "se26_over100", year := 2026, adults := [{ selfEmployment := 1000000100 }] }).incomeTax = 10000015
#guard (out { id := "se26_over100m", year := 2026, adults := [{ selfEmployment := 1100000000 }] }).incomeTax = 25000000
#guard (out { id := "se25_lim", year := 2025, adults := [{ selfEmployment := 1000000000 }] }).incomeTax = 120000000
#guard (out { id := "se25_over1", year := 2025, adults := [{ selfEmployment := 1000000001 }] }).incomeTax = 120000000

-- 2025 unchanged for children (year guard)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "y25_s3", year := 2025, adults := [{ wages := 60000000 }], children := [{ age := 2 }, { age := 6 }, { age := 10 }] }).incomeTax = 7140000
#guard (out { id := "y25_s3", year := 2025, adults := [{ wages := 60000000 }], children := [{ age := 2 }, { age := 6 }, { age := 10 }] }).benefits = 0
#guard (out { id := "y25_low", year := 2025, adults := [{ wages := 15000000 }], children := [{ age := 2 }, { age := 6 }, { age := 10 }] }).incomeTax = 1785000
#guard (out { id := "y25_low", year := 2025, adults := [{ wages := 15000000 }], children := [{ age := 2 }, { age := 6 }, { age := 10 }] }).benefits = 0

-- 2026 Art. 380(1)(5)-(6): single parent with 2+ children under 16 (UP-91 Jan-Aug + UP-115 Sep-Dec)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard art380ExemptAnnual26 = 22007280
#guard (out { id := "a380_0", year := 2026, adults := [{ wages := 60000000 }] }).incomeTax = 7140000
#guard (out { id := "a380_1", year := 2026, adults := [{ wages := 60000000 }], children := [{ age := 5 }] }).incomeTax = 7140000
#guard (out { id := "a380_age16", year := 2026, adults := [{ wages := 60000000 }], children := [{ age := 16 }, { age := 17 }] }).incomeTax = 7140000
#guard (out { id := "a380_2", year := 2026, adults := [{ wages := 60000000 }], children := [{ age := 6 }, { age := 15 }] }).incomeTax = 4499128
#guard (out { id := "a380_2", year := 2026, adults := [{ wages := 60000000 }], children := [{ age := 6 }, { age := 15 }] }).employeeSocial = 60000
#guard (out { id := "a380_m2", year := 2026, married := true, adults := [{ wages := 60000000 }, { wages := 0 }], children := [{ age := 6 }, { age := 15 }] }).incomeTax = 7140000
#guard (out { id := "a380_rent", year := 2026, adults := [{ wages := 0 }], rentalIncome := 30000000, children := [{ age := 5 }, { age := 10 }] }).incomeTax = 959126

-- 2026 Social Register child benefit (UP-258, PKM 35, UP-91 Jan-Jun + UP-115 Jul-Dec, MPR = 715,000/mo)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "ben_s3_u3", year := 2026, adults := [{ wages := 15000000 }], children := [{ age := 2 }, { age := 6 }, { age := 10 }] }).incomeTax = 0
#guard (out { id := "ben_s3_u3", year := 2026, adults := [{ wages := 15000000 }], children := [{ age := 2 }, { age := 6 }, { age := 10 }] }).employeeSocial = 0
#guard (out { id := "ben_s3_u3", year := 2026, adults := [{ wages := 15000000 }], children := [{ age := 2 }, { age := 6 }, { age := 10 }] }).benefits = 7896000
#guard (out { id := "ben_s3_o3", year := 2026, adults := [{ wages := 15000000 }], children := [{ age := 4 }, { age := 6 }, { age := 10 }] }).benefits = 6840000
#guard (out { id := "ben_m2", year := 2026, married := true, adults := [{ wages := 15000000 }, { wages := 0 }], children := [{ age := 2 }, { age := 6 }] }).incomeTax = 1785000
#guard (out { id := "ben_m2", year := 2026, married := true, adults := [{ wages := 15000000 }, { wages := 0 }], children := [{ age := 2 }, { age := 6 }] }).benefits = 6528000
#guard (out { id := "ben_mpr_in", year := 2026, adults := [{ wages := 17159999 }], children := [{ age := 5 }] }).benefits = 3420000
#guard (out { id := "ben_mpr_out", year := 2026, adults := [{ wages := 17160000 }], children := [{ age := 5 }] }).benefits = 0

end UzTax
