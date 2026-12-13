import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

/-!
# Ukraine: personal income tax (Tax Code 2755-VI, Section IV), military levy (Section XX subsection 10 item 16-1) and
the single social contribution (Law 2464-VI), tax year 2025

zakon.rada.gov.ua did not answer from the build server or the laptop (time-outs, not a refusal); the texts were read from the
Internet Archive's copies of the official pages (files in `ua/law/`):
* Tax Code, edition of 15.06.2025 (basis 4474-IX), archived 2025-06-20: art. 167.1 "Ставка податку становить 18
  відсотків бази оподаткування" for wages; 167.5.1 passive income 18 %; 167.5.2 "5 відсотків - для доходів у вигляді
  дивідендів" from resident profit-tax payers; art. 169.1.1 tax social benefit "50 відсоткам розміру прожиткового
  мінімуму для працездатної особи ... встановленому законом на 1 січня звітного податкового року"; 169.1.2 "100
  відсоткам" of it per child for a taxpayer keeping two or more children under 18; 169.3.1 only the largest benefit;
  169.4.1: the benefit applies to a month's wage not above that subsistence minimum "помноженого на 1,4 та округленого
  до найближчих 10 гривень", times the number of children for 169.1.2, for "одному з батьків".
* Section XX subsection 10 item 16-1 (as restated by Law 4015-IX of 10.10.2024): 1.2 object = art. 163 income; 1.3(1)
  "5 відсотків від об'єкта оподаткування" during martial law; 1.7 income not in the taxable income is exempt.
* Law 4059-IX on the State Budget 2025 (archived 2025-04-10), art. 7: subsistence minimum from 1 January 2025 for
  "працездатних осіб - 3028 гривень"; art. 8: minimum wage 8 000 a month.
* Law 2464-VI on the single contribution (archived 2025-03-14): art. 4(1)(1) payers are the employers; art. 8(5) "22
  відсотки" of the art. 7 base: the employee pays nothing on wages. Self-employed persons (art. 4 payers) pay 22 % on
  their net income with the yearly Budget maximum; minimum in positive-profit months; special exemptions not modelled.
-/

namespace UaTax
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

def rate : Int := 1800          -- art. 167.1
def sched : Schedule := Schedule.flat rate

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def divRate : Int := 500        -- art. 167.5.2
def levyRate : Int := 500       -- XX/10/16-1 item 1.3(1)
def esvRate : Int := 2200       -- Law 2464-VI art. 8(5)
/-- Budget 4059-IX arts. 8/39, from 1 January 2025: "8000 гривень" and
"двадцяти розмірам мінімальної заробітної плати"; maximum income per insured
person per month. Sources, native words and scope: owners/UA/LAW_SE_CEILING.md. -/
def esvMonthlyMax : Int := 20 * 8000

/-- Budget law 2025 art. 7. -/
def pmAble : Int := 3028
/-- art. 169.1.1: 50 % of the subsistence minimum (monthly). -/
def pspBase : Int := divR .halfUp pmAble 2
/-- art. 169.4.1: subsistence minimum x 1.4 rounded to the nearest 10 hryvnias. -/
def pspLimit : Int := 10 * divR .halfUp (pmAble * 14) 100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pspBase = 1514 ∧ pspLimit = 4240

/-- Annual PSP for wages paid evenly over twelve months. ПКУ 169.1.1-169.1.2:
"50 відсоткам" of the January subsistence minimum, "у розрахунку на кожну таку дитину"
for a taxpayer supporting at least two children under 18. Under 169.4.1 only the
extended income limit is elected by "одному з батьків"; both eligible parents may
receive the per-child amount, the other within the ordinary limit.
Official editions 15.06.2025 / 17.09.2026 and yearly amount evidence:
`global/owners/UA/law/sources.json`, `global/owners/UA/LAW_PSP.md`. -/
def psp (w : Int) (kids : Nat) (extended : Bool := true) : Int :=
  let general := if w ≤ 12 * pspLimit then 12 * pspBase else 0
  let limit := 12 * pspLimit * (if extended then (kids : Int) else 1)
  let child := if kids ≥ 2 && w ≤ limit then 12 * pspBase * kids else 0
  max general child

/-- ПКУ 169.2.1-169.2.2: one workplace; application and supporting documents.
The `uaPsp` input declares employer receipt of the application and documents (default false).
ПКУ 169.2.2: "з дня отримання роботодавцем заяви платника податку про застосування
пільги та документів, що підтверджують таке право". Held official editions
2025-06-15 and 2026-09-17: global/owners/UA/law/sources.json.
Compare the exact evenly paid wage with the monthly limit before rounding tax. -/
def wageTax (claim : Bool) (w : Int) (kids : Nat) (extended : Bool := true) : Int × Int :=
  let b := if w > 0 && claim then min w (psp w kids extended) else 0
  (sched.tax Rule.unitHalfUp (pos (w - b)), b)

def out (c : HouseholdLine) : Out :=
  let claim := (c.bool? "uaPsp").getD false -- ПКУ 169.2.2: application and documents received.
  let kids := c.childrenUnder 18
  let ws := c.adults.map (fun a => pos a.wages)
  -- art. 169.4.1: elect the extended income limit for one parent; each retains the per-child amount.
  let opt (j : Nat) : List (Int × Int) := (ws.zip (List.range ws.length)).map fun (w, i) => wageTax claim w kids (i = j)
  let rowsA := opt 0
  let rowsB := opt 1
  let taxA := sumInts (rowsA.map (·.1))
  let taxB := sumInts (rowsB.map (·.1))
  let rows := if c.adults.length = 2 && taxB < taxA then rowsB else rowsA
  let wTax := sumInts (rows.map (·.1))
  let psps := sumInts (rows.map (·.2))
  let se := sumInts (c.adults.map fun a => pos a.selfEmployment)
  let seTax := pct rate se
  let passive := pos c.interest + pos c.rentalIncome + pos c.capitalGains
  let pTax := pct rate passive
  let divTax := pct divRate (pos c.dividends)
  let levyBase := sumInts ws + se + passive + pos c.dividends
  let levy := pct levyRate levyBase
  -- 2 Dec 2026: ПКУ ст. 166 (податкова знижка): пп. 166.3.2 gifts to non-profit
  -- bodies "у розмірі, що не перевищує 4 відсотки суми його загального оподатковуваного доходу такого звітного року";
  -- пп. 166.3.5 pension and long-term insurance contributions up to the monthly amount of пп. 169.4.1 (the PSP income
  -- limit) for each month; п. 166.4.2: the rebate is given against the year's wage income only.
  let rebate := min (pos (sumInts ws - psps))
    (min (pos c.charitable) (pct 400 levyBase) + min (pos c.pensionContributions) (12 * pspLimit))
  let rebateTax := pct rate rebate
  -- Law 2464-VI arts. 4(6), 7(1)(2)-(3): per-person status and twelve equal months.
  -- Budget 4059-IX art. 8 / 4695-IX art. 8 supply the year's minimum wage.
  let rawAdults := ((c.raw.getObjVal? TaxKernel.K.«adults».name).bind Lean.Json.getArr?).toOption.getD #[]
  let esvBase := sumInts (c.adults.zipIdx.map fun (a, i) =>
    let ac : HouseholdLine := { c with raw := rawAdults.toList.getD i Lean.Json.null }
    -- Law 2464-VI art. 4(6), art. 8(5): under twelve equal months of primary employment,
    -- ordinary wages (and non-fixed wages at least minAnnual) carry employer ESV >= minimum;
    -- non-fixed primary wages below minAnnual carry positive employer ESV below minimum.
    let explicitMin := ac.bool? "uaPrimaryEmployerPaidMinimum"
    let explicitBelow := (ac.bool? "uaPrimaryEmployerPaidBelowMinimum").getD false
    let nonPrimary := (ac.bool? "uaNonPrimaryEmployment").getD false
    let nonFixed := (ac.bool? "uaNonFixedWorkingHours").getD false
    let minAnnual := 12 * (esvMonthlyMax / 20)
    let inferredPrimaryMin := explicitMin.isNone && !explicitBelow && a.wages > 0 &&
      !nonPrimary && (!nonFixed || a.wages >= minAnnual)
    let inferredPrimaryBelow := explicitMin.isNone && !explicitBelow && a.wages > 0 &&
      !nonPrimary && nonFixed && a.wages < minAnnual
    if explicitMin == some true || inferredPrimaryMin then 0 else
    let revenue := ac.int? "businessRevenue"
    let single := (ac.bool? "simplifiedRegime").getD false && revenue.isSome &&
      0 <= revenue.getD 0 && 3 * revenue.getD 0 <= 4 * 1167 * (esvMonthlyMax / 20) && a.selfEmployment <= 0 -- п. 293.4: an excess reached in the last quarter stays in the single tax (see HouseholdConcepts.uaSingle)
    -- Law 2464-VI art. 4(6): eligible own activity and actual employer payments
    -- below the minimum in all twelve months; an own-payment base is elective.
    -- 2025: primary employer; 2026: Act 4536-IX II(2)(3) includes other employers.
    let ownActivity := a.selfEmployment != 0 || (revenue.isSome && 0 <= revenue.getD 0)
    let belowMinimum := explicitBelow || inferredPrimaryBelow
    if ownActivity && belowMinimum then
      match ac.int? "uaSelfSocialMonthlyBase" with
      | none => 0
      | some base => 12 * min esvMonthlyMax (max (esvMonthlyMax / 20) base)
    else
    -- Art. 7(1)(3): registered simplified payer chooses the base, at least the minimum.
    if single then 12 * min esvMonthlyMax
      (max (esvMonthlyMax / 20) ((ac.int? "uaSelfSocialMonthlyBase").getD (esvMonthlyMax / 20)))
    else if a.selfEmployment <= 0 then 0 else
      min (max a.selfEmployment (12 * (esvMonthlyMax / 20))) (12 * esvMonthlyMax))
  let esv := pct esvRate esvBase
  Out.make c "UA" "UAH" (wTax - rebateTax + seTax + pTax + divTax) (surtaxes := [("militaryLevy", levy)]) (employeeSocial := esv)
    (detail := [Out.d "taxBenefitPSP" psps, Out.d "wageTax" wTax, Out.d "passiveTax" pTax, Out.d "dividendTax" divTax,
      Out.d "militaryLevyBase" levyBase,
      Out.dStr "note" s!"PIT 18 % (art. 167.1), dividends 5 %; tax social benefit {pspBase} a month if the month's wage <= {pspLimit} (art. 169); military levy 5 % (XX/10/16-1); no employee ESV on wages (Law 2464-VI art. 4, 8)"])
    (unsupported := (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled: art. 167.4 taxes the excess over an amount 'defined in 164.2.19', a subparagraph deleted by Law 466-IX (see FINDINGS)"] else []) ++
      ["wages assumed paid evenly over 12 months at the employer where the benefit is claimed",
       "PSP: household children are declared supported eligible children of each adult; uaPsp declares the claim and documents; child status changes and exclusion for concurrent budget-funded allowances are not modelled",
       s!"self-employment: twelve equal months; ESV 22 % with monthly base capped at {esvMonthlyMax} UAH per adult and minimum {esvMonthlyMax / 20} UAH in each positive-profit month; declared businessRevenue plus simplifiedRegime uses uaSelfSocialMonthlyBase, default minimum, for twelve registered months; positive wages with ordinary primary employment (or non-fixed primary wages at least the annual minimum) apply the art4(6) exemption unless overridden by uaPrimaryEmployerPaidMinimum: false or uaPrimaryEmployerPaidBelowMinimum: true; uaPrimaryEmployerPaidMinimum declares or overrides the art4(6) exemption for every month; uaPrimaryEmployerPaidBelowMinimum declares an eligible art4(1)(4)/(5) payer with actual positive employer payments below minimum in every month; when own activity is represented by nonzero selfEmployment or nonnegative declared businessRevenue, absent uaSelfSocialMonthlyBase elects no own payment and a present base elects payment bounded by the statutory minimum and maximum; other-employer eligibility during2025, mixed general/simplified income, partial-year or unequal months, pension/disability and other employment exemptions not modelled",
       "interest, rent and capital gains taxed as passive/other income at 18 % + 5 %; deposit-interest and once-a-year property-sale rules (art. 172, 173) not modelled",
       "special 150 %/200 % benefits (art. 169.1.3-169.1.4) not modelled"])

def country : Country := { code := "UA", name := "Ukraine (PIT + military levy)", currency := "UAH", year := "2025", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- ПКУ 169.2.2: employer has received the application and documents in these guards. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "u", adults := [{ wages := 48000 }], raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool true)] }).incomeTax = 5370
/- Annual wages tested against the applicable year’s monthly income limit, with an explicit claim. -/
#guard (out { id := "u", adults := [{ wages := 50892 }], raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool true)] }).incomeTax = 9161

/- Law 2464-VI art. 4(6), art. 8(5): ordinary primary wages carry employer ESV >= minimum, exempting own ESV. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "u", adults := [{ wages := 27153, selfEmployment := 271528 }] }).employeeSocial = 0
#guard (out { id := "u", adults := [{ wages := 0, selfEmployment := 271528 }] }).employeeSocial = 59736
#guard (out { id := "u", adults := [{ wages := 27153, selfEmployment := 271528 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("uaPrimaryEmployerPaidMinimum", Lean.Json.bool false)]])] }).employeeSocial = 59736
#guard (out { id := "u", adults := [{ wages := 120000, selfEmployment := 271528 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("uaNonPrimaryEmployment", Lean.Json.bool true)]])] }).employeeSocial = 59736

end UaTax
