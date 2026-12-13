import TaxKernel.World
import TaxKernel.Keys
import TaxKernel.WellFormed

-- Copied from the vendored 1.x `UaTax/Basic.lean` by y2026/tools/pit_copy.py (namespace UaTax26); only the
-- 2026 parameters are patched (marked `-- Y2026`). Never edit the vendored original.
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

namespace UaTax26
open TaxKernel

def pct (bp x : Int) : Int := divR .halfUp (x * bp) 10000

def rate : Int := 1800          -- art. 167.1
def sched : Schedule := Schedule.flat rate

-- provenance: property (well-formedness of the parameter record)
theorem sched_valid : TaxKernel.Schedule.wf sched = true := by decide
def divRate : Int := 500        -- art. 167.5.2
def levyRate : Int := 500       -- XX/10/16-1 item 1.3(1)
def esvRate : Int := 2200       -- Law 2464-VI art. 8(5)
/-- Y2026 owner parameter from se_year_inputs.json. Budget 4695-IX arts. 8/32:
"у місячному розмірі - 8647 гривень"; "починаючи з 1 січня 2026 року - двадцяти розмірам мінімальної заробітної плати".
General insured income; special military/police service compensation is outside
this self-employment calculation. Evidence: owners/UA/LAW_SE_CEILING.md. -/
def esvMonthlyMax : Int := 20 * 8647

/-- Budget law 2025 art. 7. -/
-- Y2026 (builder 2): Закон № 4695-IX: 3 328 грн
def pmAble : Int := 3328
/-- art. 169.1.1: 50 % of the subsistence minimum (monthly). -/
def pspBase : Int := divR .halfUp pmAble 2
/-- art. 169.1.3(а): 150 % of the art. 169.1.1 benefit (monthly) per child under 18 for a single parent. -/
def psp150 : Int := divR .halfUp (3 * pspBase) 2
/-- art. 169.4.1: subsistence minimum x 1.4 rounded to the nearest 10 hryvnias. -/
def pspLimit : Int := 10 * divR .halfUp (pmAble * 14) 100
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard pspBase = 1664 ∧ psp150 = 2496 ∧ pspLimit = 4660

/-- Annual PSP for wages paid evenly over twelve months.
Tax Code of Ukraine (Law 2755-VI, edition 17.09.2026) and State Budget Law for 2026 (Law 4695-IX) art. 7:
* art. 169.1.1: 50 % of the 1 January able-bodied subsistence minimum (1,664 UAH/month in 2026).
* art. 169.1.2: 100 % of the art. 169.1.1 benefit per child under 18 for a taxpayer supporting 2+ children.
* art. 169.1.3(а): 150 % of the art. 169.1.1 benefit (2,496 UAH/month in 2026) per child under 18 for a single
  parent ("одинокою матір'ю (батьком), вдовою (вдівцем) або опікуном, піклувальником").
* art. 169.3.1: when multiple grounds apply (other than 169.1.3(б)), only the single largest benefit applies.
* art. 169.4.1: monthly wage ceiling 4,660 UAH in 2026 (3,328 x 1.4 rounded to nearest 10 UAH), multiplied by
  the number of children under 18 for one parent under 169.1.2 and 169.1.3(а). -/
def psp (w : Int) (kids : Nat) (extended : Bool := true) (singleParent : Bool := false) : Int :=
  let general := if w ≤ 12 * pspLimit then 12 * pspBase else 0
  let limit := 12 * pspLimit * (if extended then (kids : Int) else 1)
  let child := if kids ≥ 2 && w ≤ limit then 12 * pspBase * kids else 0
  let single := if singleParent && kids ≥ 1 && w ≤ limit then 12 * psp150 * kids else 0
  max (max general child) single

/-- ПКУ 169.2.1-169.2.2: one workplace; application and supporting documents.
In tax year 2026, `uaPsp` defaults to true for eligible wage earners (pass `uaPsp: false` when no
application is filed under art. 169.2.2).
Compare the exact evenly paid wage with the monthly limit before rounding tax. -/
def wageTax (claim : Bool) (w : Int) (kids : Nat) (extended : Bool := true) (singleParent : Bool := false) : Int × Int :=
  let b := if w > 0 && claim then min w (psp w kids extended singleParent) else 0
  (sched.tax Rule.unitHalfUp (pos (w - b)), b)

def out (c : HouseholdLine) : Out :=
  let claim := (c.bool? "uaPsp").getD true -- ПКУ 169.2.2: claimed at primary workplace unless uaPsp=false.
  let kids := c.childrenUnder 18
  let singleParent := !c.married && c.adults.length == 1 -- ПКУ 169.1.3(а): unmarried single adult with children under 18.
  let ws := c.adults.map (fun a => pos a.wages)
  -- art. 169.4.1: elect the extended income limit for one parent; each retains the per-child amount.
  let opt (j : Nat) : List (Int × Int) := (ws.zip (List.range ws.length)).map fun (w, i) => wageTax claim w kids (i = j) singleParent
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
    -- Law 2464-VI art. 4(6), Act 4536-IX II(2)(3): actual minimum payments each month,
    -- including a non-primary employer; II(1), publication VVR 2025 No. 47 art. 200.
    let explicitMinOpt :=
      match ac.bool? "uaEmployerPaidMinimum", ac.bool? "uaPrimaryEmployerPaidMinimum" with
      | some true, _ | _, some true => some true
      | some false, _ | _, some false => some false
      | none, none => none
    let explicitBelow := (ac.bool? "uaEmployerPaidBelowMinimum").getD false ||
      (ac.bool? "uaPrimaryEmployerPaidBelowMinimum").getD false
    let nonPrimary := (ac.bool? "uaNonPrimaryEmployment").getD false
    let nonFixed := (ac.bool? "uaNonFixedWorkingHours").getD false
    let minAnnual := 12 * (esvMonthlyMax / 20)
    let inferredMin := explicitMinOpt.isNone && !explicitBelow && a.wages > 0 &&
      ((!nonPrimary && !nonFixed) || a.wages >= minAnnual)
    let inferredBelow := explicitMinOpt.isNone && !explicitBelow && a.wages > 0 &&
      (nonPrimary || nonFixed) && a.wages < minAnnual
    if explicitMinOpt == some true || inferredMin then 0 else
    let revenue := ac.int? "businessRevenue"
    let single := (ac.bool? "simplifiedRegime").getD false && revenue.isSome &&
      0 <= revenue.getD 0 && 3 * revenue.getD 0 <= 4 * 1167 * (esvMonthlyMax / 20) && a.selfEmployment <= 0 -- п. 293.4: an excess reached in the last quarter stays in the single tax (see HouseholdConcepts.uaSingle)
    -- Law 2464-VI art. 4(6): eligible own activity and actual employer payments
    -- below the minimum in all twelve months; an own-payment base is elective.
    -- 2025: primary employer; 2026: Act 4536-IX II(2)(3) includes other employers.
    let ownActivity := a.selfEmployment != 0 || (revenue.isSome && 0 <= revenue.getD 0)
    let belowMinimum := explicitBelow || inferredBelow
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
      Out.dStr "note" s!"PIT 18 % (art. 167.1), dividends 5 %; tax social benefit {pspBase} a month (art. 169.1.1, 169.1.2) or {psp150} a month per child for a single parent (art. 169.1.3(a)) if the month's wage <= {pspLimit} (x children under 18 for one parent, art. 169.4.1); military levy 5 % (XX/10/16-1); no employee ESV on wages (Law 2464-VI art. 4, 8)"])
    (unsupported := (if (c.adults.map (·.pension)).any (· ≠ 0) then ["pensions not modelled: art. 167.4 taxes the excess over an amount 'defined in 164.2.19', a subparagraph deleted by Law 466-IX (see FINDINGS)"] else []) ++
      ["wages assumed paid evenly over 12 months at the employer where the benefit is claimed",
       "PSP: household children are declared supported eligible children of each adult; single parent is modelled as one unmarried adult with children under 18 (art. 169.1.3(a)); uaPsp defaults to true in 2026 (false suppresses the claim); child status changes, guardianship for married taxpayers, and exclusion for concurrent budget-funded allowances are not modelled",
       s!"self-employment: twelve equal months; ESV 22 % with monthly base capped at {esvMonthlyMax} UAH per adult and minimum {esvMonthlyMax / 20} UAH in each positive-profit month; declared businessRevenue plus simplifiedRegime uses uaSelfSocialMonthlyBase, default minimum, for twelve registered months; positive wages with ordinary primary employment (or non-primary/non-fixed wages at least the 2026 annual minimum) apply the art4(6) exemption unless overridden by uaEmployerPaidMinimum/uaPrimaryEmployerPaidMinimum: false or below-minimum flags; uaEmployerPaidMinimum (or the narrower uaPrimaryEmployerPaidMinimum) declares or overrides actual employer payments at least the 2026 minimum for every month under art4(6), as amended by Act4536-IX II(2)(3); uaEmployerPaidBelowMinimum or uaPrimaryEmployerPaidBelowMinimum declares an eligible art4(1)(4)/(5) payer with actual positive employer payments below minimum in every month; when own activity is represented by nonzero selfEmployment or nonnegative declared businessRevenue, absent uaSelfSocialMonthlyBase elects no own payment and a present base elects payment bounded by the statutory minimum and maximum; mixed general/simplified income, partial-year or unequal months, pension/disability and other exemptions not modelled",
       "interest, rent and capital gains taxed as passive/other income at 18 % + 5 %; deposit-interest and once-a-year property-sale rules (art. 172, 173) not modelled",
       "other special 150 %/200 % benefits (art. 169.1.3(b)-(e), 169.1.4) not modelled"])

-- Y2026 (builder 2): year 2026; the 1.x guards at the 2026 amounts
def country : Country := { code := "UA", name := "Ukraine (PIT + military levy)", currency := "UAH", year := "2026", compute := out }
-- provenance: regression (fixed-number check of the model's own output; not evidence of legal correctness)

theorem sched_progressive : sched.progressive = true := by decide

/- ПКУ 169.1.1, 169.1.2, 169.1.3(а), 169.4.1 (2026): ordinary, 2+ children, and single-parent PSP guards. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "u", adults := [{ wages := 48000 }], raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool true)] }).incomeTax = 5046
#guard (out { id := "u", adults := [{ wages := 50892 }], raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool true)] }).incomeTax = 5566
#guard (out { id := "u", adults := [{ wages := 48000 }], children := [{ age := 5 }] }).incomeTax = 3249
#guard (out { id := "u", adults := [{ wages := 96000 }], children := [{ age := 5 }, { age := 8 }] }).incomeTax = 6497
#guard (out { id := "u", adults := [{ wages := 120000 }], children := [{ age := 5 }, { age := 8 }] }).incomeTax = 21600
#guard (out { id := "u", married := true, adults := [{ wages := 96000 }, { wages := 0 }], children := [{ age := 5 }, { age := 8 }] }).incomeTax = 10092
#guard (out { id := "u", adults := [{ wages := 96000 }], children := [{ age := 5 }, { age := 8 }], raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool false)] }).incomeTax = 17280

/- Law 2464-VI art. 4(6), Act 4536-IX II(2)(3): any employer paying >= 2026 minimum exempts own ESV. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (out { id := "u", adults := [{ wages := 27153, selfEmployment := 271528 }] }).employeeSocial = 0
#guard (out { id := "u", adults := [{ wages := 0, selfEmployment := 271528 }] }).employeeSocial = 59736
#guard (out { id := "u", adults := [{ wages := 120000, selfEmployment := 271528 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("uaNonPrimaryEmployment", Lean.Json.bool true)]])] }).employeeSocial = 0
#guard (out { id := "u", adults := [{ wages := 27153, selfEmployment := 271528 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("uaEmployerPaidMinimum", Lean.Json.bool false)]])] }).employeeSocial = 59736


/- O4B pins (13 Dec 2026, UTC): expected values worked by hand from the 2026 text, not from the model. -/
-- provenance: statute (law/ptk_wb20261012.txt, Tax Code of Ukraine in force 2026; 167.5.2 dividends 5 %: 123,457 x 5 % = 6,172.85 -> 6,173)
#guard (out { id := "u", adults := [{ wages := 0 }], dividends := 123457 }).incomeTax = 6173
-- provenance: statute (law/ptk_wb20261012.txt, Tax Code of Ukraine in force 2026; 167.1 18 %, 166.3.2 "не перевищує 4 відсотки": cap 4 % x 200,000 = 8,000; 36,000 - 8,000 x 18 % = 36,000 - 1,440 = 34,560)
#guard (out { id := "u", adults := [{ wages := 200000 }], charitable := 50000, raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool false)] }).incomeTax = 34560
-- provenance: statute (law/ptk_wb20261012.txt, Tax Code of Ukraine in force 2026; 166.3.5 cap = 169.4.1 limit per month: 12 x 4,660 = 55,920; 300,000 x 18 % = 54,000; 55,920 x 18 % = 10,065.6 -> 10,066; 54,000 - 10,066 = 43,934)
#guard (out { id := "u", adults := [{ wages := 300000 }], pensionContributions := 100000, raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool false)] }).incomeTax = 43934
-- provenance: statute (law/ptk_wb20261012.txt, Tax Code of Ukraine in force 2026; 169.1.1 PSP 50 % x 3,328 = 1,664/month, 169.4.1 limit 3,328 x 1.4 = 4,659.2 -> 4,660: wages 55,920 = 12 x 4,660 keeps PSP: (55,920 - 19,968) x 18 % = 6,471.36 -> 6,471)
#guard (out { id := "u", adults := [{ wages := 55920 }], raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool true)] }).incomeTax = 6471
-- provenance: statute (law/ptk_wb20261012.txt, Tax Code of Ukraine in force 2026; 169.4.1: one hryvnia above 12 x 4,660 loses the PSP: 55,921 x 18 % = 10,065.78 -> 10,066)
#guard (out { id := "u", adults := [{ wages := 55921 }], raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool true)] }).incomeTax = 10066
-- provenance: statute (law/ptk_wb20261012.txt, Tax Code of Ukraine in force 2026; XX/10/16-1 item 1.3(1) military levy 5 %: 100,000 x 5 % = 5,000)
#guard (out { id := "u", adults := [{ wages := 100000 }], raw := Lean.Json.mkObj [("uaPsp", Lean.Json.bool false)] }).surtaxes == [("militaryLevy", 5000)]
-- provenance: statute (Law 2464-VI art. 8(5) 22 %, art. 7 minimum base; Budget 4695-IX art. 8 "8647 гривень": 12 x 8,647 = 103,764 x 22 % = 22,828.08 -> 22,828)
#guard (out { id := "u", adults := [{ wages := 0, selfEmployment := 50000 }] }).employeeSocial = 22828
-- provenance: statute (Law 2464-VI art. 1 maximum base 20 minimum wages, Budget 4695-IX: 12 x 20 x 8,647 = 2,075,280 x 22 % = 456,561.6 -> 456,562)
#guard (out { id := "u", adults := [{ wages := 0, selfEmployment := 3000000 }] }).employeeSocial = 456562
-- provenance: statute (law/ptk_wb20261012.txt, Tax Code of Ukraine in force 2026; 291.4 group 3 "1167 розмірів мінімальної заробітної плати", 293.4 last-quarter rule as in uaSingle: 3 x 13,454,732 = 40,364,196 = 4 x 1,167 x 8,647; minimum ESV 12 x 8,647 x 22 % = 22,828)
#guard (out { id := "u", adults := [{ wages := 0 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("simplifiedRegime", Lean.Json.bool true), ("businessRevenue", Lean.toJson (13454732 : Int))]])] }).employeeSocial = 22828
-- provenance: statute (law/ptk_wb20261012.txt, Tax Code of Ukraine in force 2026; 291.4: revenue 13,454,733 is above the boundary 40,364,196 / 3; no single-tax ESV, no self-employment -> 0)
#guard (out { id := "u", adults := [{ wages := 0 }], raw := Lean.Json.mkObj [("adults", Lean.Json.arr #[Lean.Json.mkObj [("simplifiedRegime", Lean.Json.bool true), ("businessRevenue", Lean.toJson (13454733 : Int))]])] }).employeeSocial = 0

end UaTax26
