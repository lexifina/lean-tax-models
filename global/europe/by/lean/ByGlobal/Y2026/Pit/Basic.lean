import TaxKernel.World
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `ByTax/Basic.lean` by y2026/tools/pit_copy.py (namespace ByTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
/-!
# Belarus: income tax of individuals (Tax Code, Special Part, ch. 16), tax year 2025

Statute read: Tax Code of the Republic of Belarus (Special Part), 29.12.2009 No. 71-З, the official consolidated text
on pravo.by (National Legal Internet Portal) as archived by the Internet Archive on 2025-06-14 (it lists Law 47-З of
13.12.2024 among the amendments and not Law 127-З of 30.12.2025; the live page now shows the 2026 text). Global law
holds no Belarusian text (empty corpus). Files in `by/law/`.
* art. 214(1): "Ставка ... устанавливается в размере тринадцать (13) процентов"; 214(8): "двадцати пяти (25) процентов
  в отношении совокупности начисленных доходов ... в виде дивидендов, в рамках трудовых отношений, а также по
  гражданско-правовым договорам ... в размере, превысившем за налоговый период 220 000 белорусских рублей", computed
  by the tax authority (art. 219); 214(3): individual entrepreneurs 20 %.
* art. 209(1)(1.1): "192 белорусских рублей в месяц при получении дохода ... в сумме, не превышающей 1164 белорусских
  рублей в месяц"; (1.2) "56 белорусских рублей в месяц на ребенка до восемнадцати лет", 107 a child for parents of two
  or more children, granted "обоим родителям".
* art. 208(3) pensions and 208(36) bank-deposit interest (with conditions) are exempt.
Not reached: the employee's 1 % pension contribution (Law 138-XIII "Об обязательных страховых взносах ..."): pravo.by
and etalonline.by serve the title but not the text, and no archived copy holds it; employeeSocial = 0 is flagged.
-/

namespace ByTax26
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

def rate : Int := 1300           -- art. 214(1)
def highRate : Int := 2500       -- art. 214(8)
def highFrom : Int := 220000
def ipRate : Int := 2000         -- art. 214(3)
/-- The rate schedule of art. 214(1),(8) on the aggregate of wages and dividends. -/
def sched : Schedule := Schedule.ofList [(0, rate), (highFrom, highRate)]

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def stdMonth : Int := 192        -- art. 209(1)(1.1)
def stdLimit : Int := 1164
def childMonth : Int := 56       -- art. 209(1)(1.2)
def childMonth2 : Int := 107     -- two or more children

-- Y2026
-- Закон № 127-З (30.12.2025) ст. 2 п. 98, ст. 6: НК ст. 214 п. 1.2, 1.3 from 1.1.2026 (п. 8 deleted): 25 % on the
-- aggregate of ст. 199 п. 8² incomes (wages, contractor income) above 350 000 to 600 000 BYN, 30 % above 600 000 BYN;
-- dividends 25 % above 350 000 BYN, counted apart. п. 93: ст. 209 п. 1.1 216 BYN a month (income to 1 308), п. 1.2 63 BYN
-- a child, 120 BYN for parents of two or more children.
def band25From26 : Int := 350000
-- Y2026
def band30From26 : Int := 600000
-- Y2026
def rate30 : Int := 3000
-- Y2026
def stdMonth26 : Int := 216
-- Y2026
def stdLimit26 : Int := 1308
-- Y2026
def childMonth26 : Int := 63
-- Y2026
def childMonth2b26 : Int := 120

/-- Standard and child deductions for a year of evenly paid wages `w` (monthly test of 209(1)(1.1)). -/
def deductions (w : Int) (kids : Nat) : Int :=
  let m := divR .halfUp w 12
  let std := if w > 0 && m ≤ stdLimit then stdMonth else 0
  let ch := if kids ≥ 2 then childMonth2 * kids else childMonth * kids
  12 * (std + (if w > 0 then ch else 0))

def out25 (c : Canon) : Out :=
  let kids := c.childrenUnder 18
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let rows := (c.adults.zip (List.range n)).map fun (a, i) =>
    let w := pos a.wages
    let ded := min w (deductions w kids)
    let dv := share (pos c.dividends) i
    -- art. 214(8): the excess of wages + dividends over 220 000 is taxed at 25 % (deductions taken from the 13 % part)
    let agg := w + dv
    let excess := pos (agg - highFrom)
    -- 2 Dec 2026: Tax Code (Special Part) art. 209 п. 2
    -- with art. 199 п. 4: an individual entrepreneur with no main place of work takes the standard deductions from
    -- the entrepreneurial income: art. 209 п. 1.1 (192 a month while the income is at most 3 496 a quarter, read as
    -- 13 984 a year) and п. 1.2 (56 a month a child; 107 for a parent of two or more children and for a single parent).
    let ipDed := if w > 0 || a.selfEmployment ≤ 0 then 0 else
      12 * ((if a.selfEmployment ≤ 4 * 3496 then stdMonth else 0) +
        (if kids ≥ 2 || (!c.married && n = 1) then childMonth2 else childMonth) * kids)
    let tax := pct rate (pos (agg - excess - ded)) + pct highRate excess + pct ipRate (pos (pos a.selfEmployment - ipDed))
    (tax, ded)
  let earnTax := sumInts (rows.map (·.1))
  let cgTax := pct rate (pos c.capitalGains)
  Out.make c "BY" "BYN" (earnTax + cgTax) (employeeSocial := 0)
    (detail := [Out.d "deductions" (sumInts (rows.map (·.2))), Out.d "earningsAndDividendTax" earnTax,
      Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "13 % (TC SP art. 214(1)); 25 % on wages + dividends above 220 000 (214(8)); 192 a month if the month's income <= 1 164, 56/107 a child (209)"])
    (unsupported := ["employee pension contribution to the FSZN (Law 138-XIII, 1 %): text not reached; employeeSocial 0",
       "wages assumed paid evenly over 12 months at the main employer",
       "rent of dwellings is taxed in fixed sums set by regional councils (art. 214(2)): not modelled (rent ignored)",
       "dividends at 13 %; the 6 % and 0 % rates for retained profits (214(5)-(6)) not modelled",
       "interest assumed exempt bank-deposit interest (art. 208(36))",
       "pensions assumed exempt (art. 208(3))",
       "capital gains taxed at 13 %; exemptions for one dwelling every five years etc. not modelled"])

-- Y2026
/-- The 2026 deductions (ст. 209 п. 1.1, 1.2 as amended by Закон № 127-З п. 93), the 2025 monthly test. -/
def deductions26 (w : Int) (kids : Nat) : Int :=
  let m := divR .halfUp w 12
  let std := if w > 0 && m ≤ stdLimit26 then stdMonth26 else 0
  let ch := if kids ≥ 2 then childMonth2b26 * kids else childMonth26 * kids
  12 * (std + (if w > 0 then ch else 0))

-- Y2026
/-- Tax year 2026: wages above 350 000 to 600 000 at 25 %, above 600 000 at 30 %; dividends above 350 000 at 25 %,
counted apart (ст. 214 п. 1.2, 1.3); the rest at 13 %, the deductions taken from the 13 % part as in 2025. -/
def out26 (c : Canon) : Out :=
  let kids := c.childrenUnder 18
  let n := c.adults.length
  let share (x : Int) (i : Nat) : Int := if n = 1 then x else if i = 0 then half1 x else half2 x
  let rows := (c.adults.zip (List.range n)).map fun (a, i) =>
    let w := pos a.wages
    -- 2 Dec 2026: art. 210 п. 1.2, 1.3 (pravo.by text as amended by Law 127-З): premiums under
    -- voluntary life / supplementary pension insurance contracts and the supplementary funded pension insurance are a
    -- social deduction with no yearly limit; `pensionContributions` is read as such premiums of the first adult.
    let pen := if i = 0 then pos c.pensionContributions else 0
    let ded := min w (deductions26 w kids + pen)
    let dv := share (pos c.dividends) i
    let ex25 := pos (min w band30From26 - band25From26)
    let ex30 := pos (w - band30From26)
    let exd := pos (dv - band25From26)
    -- 2 Dec 2026: art. 209 п. 2 with art. 199 п. 4: the child deductions of п. 1.2 (2026 amounts: 63, 120 for
    -- two or more children or a single parent) against the entrepreneurial income of a person with no main place of
    -- work; п. 1.1 (216 a month) while the income net of art. 205 expenses is at most 3 930 a calendar quarter (п. 2 last
    -- sentence, pravo.by text as amended by Law 127-З, read 2 Dec 2026), read as 15 720 a year.
    let ipDed := if w > 0 || a.selfEmployment ≤ 0 then 0 else
      12 * ((if a.selfEmployment ≤ 4 * 3930 then stdMonth26 else 0) +
        (if kids ≥ 2 || (!c.married && n = 1) then childMonth2b26 else childMonth26) * kids) + pen
    let tax := pct rate (pos (w + dv - ex25 - ex30 - exd - ded)) + pct highRate (ex25 + exd) + pct rate30 ex30 + pct ipRate (pos (pos a.selfEmployment - ipDed))
    (tax, ded)
  let earnTax := sumInts (rows.map (·.1))
  let cgTax := pct rate (pos c.capitalGains)
  Out.make c "BY" "BYN" (earnTax + cgTax) (employeeSocial := 0)
    (detail := [Out.d "deductions" (sumInts (rows.map (·.2))), Out.d "earningsAndDividendTax" earnTax,
      Out.d "capitalGainsTax" cgTax,
      Out.dStr "note" "2026 (Law 127-Z, from 1.1.2026): 13 % (TC SP art. 214(1.1)); 25 % on wages above 350 000 to 600 000 and on dividends above 350 000 (counted apart), 30 % on wages above 600 000 (214(1.2), (1.3)); 216 a month if the month's income <= 1 308, 63/120 a child (209)"])
    (unsupported := ["employee pension contribution to the FSZN (Law 138-XIII, 1 %): text not reached; employeeSocial 0",
       "wages assumed paid evenly over 12 months at the main employer",
       "rent of dwellings is taxed in fixed sums set by regional councils (art. 214(2)): not modelled (rent ignored)",
       "dividends at 13 %, 25 % above 350 000 (214(1.2)); other dividend rates not modelled",
       "interest assumed exempt bank-deposit interest (art. 208(36))",
       "pensions assumed exempt (art. 208(3))",
       "capital gains taxed at 13 %; exemptions for one dwelling every five years etc. not modelled",
       "contractor income (art. 199 (8²)) is not in the input; the deduction for listed categories (306 a month, 209(1.3)) not modelled"])

-- Y2026
def out (c : Canon) : Out := if c.year == 2026 then out26 c else out25 c

def country : Country := { code := "BY", name := "Belarus (income tax)", currency := "BYN", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- 1 100 a month: 192 a month off, 13 % of 12 x 908 = 1 416.48 -> 1 416. 1 200 a month: no deduction, 1 872. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "b", adults := [{ wages := 13200 }] }).incomeTax = 1416
#guard (out { id := "b", adults := [{ wages := 14400 }] }).incomeTax = 1872

end ByTax26
