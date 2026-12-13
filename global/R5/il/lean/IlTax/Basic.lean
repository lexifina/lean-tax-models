import IlTax.Params
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Israel 2025: income tax with credit points, surtax, national and health insurance (employee)

Unit: each spouse is computed separately ("חישוב נפרד", ITO s. 66(ג); separate computation is the default when both
have personal-exertion income, and either may ask for it, (1א)). Per person:
* personal-exertion income (wages, self-employment; pensions on the same scale, flagged) on the s. 121 scale;
* less credit points × 2.904 NIS (non-refundable): 2 (s. 34) + ¼ (s. 36) + ½ for a woman (s. 36א) + children
  (s. 66(ג)(4) for the mother, (5) for the father; a single adult with children gets the mother's schedule, s. 40(ב)(1));
* capital income: dividends 25 % (s. 125ב(1)); unindexed interest 15 % (s. 125ג(ג)(1), assessed on the registered spouse under s. 65); real capital gains capped at 25 % (s. 91(ב)(1));
* surtax s. 121ב: 3 % of taxable income above 721.560, and 2 % of capital income above it.
Optional per-adult `adults[k].sex` ("F"/"M"/"female"/"male"), with fallback to legacy `adult1Sex` / `adult2Sex`;
when no sex is stated, follows the OECD Taxing Wages convention: a single adult "M", a couple "M" then "F" (detail.sexes).
-/

namespace IlTax
open TaxKernel

def quartersValue (q : Int) : Int := divR .halfUp (q * creditPoint) 4

def childQuarters (female single : Bool) (ages : List Nat) : Int :=
  sumInts (ages.map fun a => if female || single then motherChildQuarters a else fatherChildQuarters a)

structure Person where
  exertion : Int
  capital : Int
  taxBefore : Int
  quarters : Int
  credit : Int
  capitalTax : Int
  surtax : Int
  tax : Int
  ni : Int
  health : Int
  deriving Repr

/-- Employee national + health insurance on a year's wage paid in 12 equal months (ticks summed, rounded at the end). -/
def employeeContrib (wage : Int) : Int × Int :=
  if wage ≤ 0 then (0, 0) else
  let ms : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let m := fun (i : Nat) => min (wage * ((i : Int) + 1) / 12 - wage * (i : Int) / 12) niCeilingMonth
  let ni := sumInts (ms.map fun i => let x := m i; min x reducedBandMonth * niLowcBp + pos (x - reducedBandMonth) * niHighcBp)
  let he := sumInts (ms.map fun i => let x := m i
    min x reducedBandMonth * healthLowcBp + pos (x - reducedBandMonth) * (if i == 0 then healthHighJancBp else healthHighcBp))
  (divR .halfUp ni (BP * 100), divR .halfUp he (BP * 100))

/-- ITO s. 28(a),(c): a current-year business or profession loss (`se < 0`) may be set off against
    the same person's total taxable income from other sources in the same tax year, allocated from
    highest marginal rate to lowest so tax is minimised. -/
def offsetBusinessLoss (exertion0 int0 divGains0 loss0 : Int) : Int × Int × Int :=
  if loss0 <= 0 then (exertion0, int0, divGains0) else
  let eHigh := pos (exertion0 - 193800)
  let u1 := min loss0 eHigh
  let r1 := loss0 - u1
  let u2 := min r1 divGains0
  let r2 := r1 - u2
  let eMid := min (pos (exertion0 - 120720)) (193800 - 120720)
  let u3 := min r2 eMid
  let r3 := r2 - u3
  let u4 := min r3 int0
  let r4 := r3 - u4
  let eLow := min exertion0 120720
  let u5 := min r4 eLow
  (exertion0 - u1 - u3 - u5, int0 - u4, divGains0 - u2)

def person (female single : Bool) (kids : List Nat) (wage se pension interest dividends gains : Int)
    (additionalQuarters : Int := 0) : Person :=
  let exertion0 := pos wage + pos se + pos pension
  let loss0 := pos (-se)
  let (exertion, netInt, netDivGains) := offsetBusinessLoss exertion0 (pos interest) (pos dividends + pos gains) loss0
  let capital := netInt + netDivGains
  let t0 := exertionScale.tax Rule.unitHalfUp exertion
  let q := residentQuarters + (if female then womanQuarters else 0) + childQuarters female single kids + additionalQuarters
  let cr := quartersValue q
  let capTax := divR .halfUp (netInt * interestRate) BP + divR .halfUp (netDivGains * dividendRate) BP
  let grossTax := t0 + capTax
  -- ITO ss. 33א, 34, 36: resident credit points offset annual tax including capital income tax.
  let netCapTax := pos (capTax - pos (cr - t0))
  let sur := divR .halfUp (pos (exertion + capital - surtaxThreshold) * surtaxRate) BP +
    divR .halfUp (pos (capital - surtaxThreshold) * surtaxCapitalRate) BP
  let (ni, he) := employeeContrib wage
  { exertion, capital, taxBefore := t0, quarters := q, credit := min cr grossTax, capitalTax := netCapTax, surtax := sur,
    tax := pos (grossTax - cr), ni, health := he }

/-- Parse an optional sex string (`"F"`/`"female"` -> `some true`, `"M"`/`"male"` -> `some false`;
empty or unrecognized -> `none`). Used for ITO s. 36א (woman's 1/2 credit point), s. 66(ג)(3)-(4),
and National Insurance Law ss. 241(א), 351(ט)-(י). -/
def parseSex (s : String) : Option Bool :=
  match s.trimAscii.toString.toLower with
  | "f" | "female" => some true
  | "m" | "male" => some false
  | _ => none

/-- Read adult `k`'s stated sex from the per-adult `adults[k].sex` field first, falling back to the
legacy top-level `adult1Sex` / `adult2Sex` keys when `k < 2`. Returns `some true` for female,
`some false` for male, or `none` if unspecified. -/
def adultSex? (c : HouseholdLine) (k : Nat) : Option Bool :=
  let a := (TaxKernel.K.«adults».arr c.raw).getD k Lean.Json.null
  let fromAdult := match a.getObjVal? TaxKernel.K.«sex».name with
    | .ok (.str s) => parseSex s
    | _ => none
  match fromAdult with
  | some b => some b
  | none =>
    if k < 2 then (c.str? (if k == 0 then "adult1Sex" else "adult2Sex")).bind parseSex else none

/-- Effective female indicator for adult `k` of an `n`-adult household (ITO s. 36א, s. 66(ג)(3)-(4);
National Insurance Law ss. 241(א), 351(ט)-(י)). Uses the adult's stated sex (`adults[k].sex`, or
legacy `adult1Sex`/`adult2Sex`) whenever present. When no sex is stated, follows the OECD Taxing
Wages convention (first adult male, second female for a 2-adult household; single adult male). -/
def sexOf (c : HouseholdLine) (k : Nat) (n : Nat) : Bool :=
  match adultSex? c k with
  | some f => f
  | none => n == 2 && k == 1

/-- 2025 qualifying compulsory employee pension credit, for an explicitly declared full year
of equal monthly wages and compulsory contributions. Official OECD, Israel2025, sections7.3/8.1.4:
6% employee contribution; credit35% of contributions up to679ILS/month. ITO45A.
https://www.oecd.org/content/dam/oecd/en/topics/policy-sub-issues/income-support-redistribution-and-work-incentives/TaxBEN-Israel-latest.pdf
The household flag declares that each wage earner satisfies the employment-duration requirement
and paid the compulsory contribution for all12months. It does not classify general voluntary payments. -/
def compulsoryCredit2025 (wage : Int) : Int :=
  divR .halfUp (min (pos wage * 6) (679 * 12 * 100) * 35) 10000

def out (c : HouseholdLine) : Out :=
  let n := c.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  -- ITO ss. 64ב, 65, 66(א)-(ב) (Amendment 147 ss. 12-13, Sefer HaChukim 2023, 10 Aug 2005, p. 773): non-exertion
  -- interest is assessed on the registered spouse (s. 66(ב) separate-property attribution not an input flag).
  -- The same attribution applies to every income that is not from personal exertion (s. 66(ב)): dividends and
  -- capital gains go to the same spouse as interest, not half each.
  let reg := fun (x : Int) => match c.adults with
    | [a0, a1] =>
      let e0 := pos a0.wages + pos a0.selfEmployment + pos a0.pension
      let e1 := pos a1.wages + pos a1.selfEmployment + pos a1.pension
      if e0 >= e1 then [x, 0] else [0, x]
    | _ => sh x
  let ish := reg c.interest
  let ages := c.children.map (·.age)
  let rows := (((c.adults.zip ish).zip (reg c.dividends)).zip (reg c.capitalGains))
  -- OECD Israel2025 section8.1.4: one additional non-refundable point for a single parent.
  -- The canonical household states an unmarried sole adult with a resident minor child.
  let singleParent := c.year == 2025 && n == 1 && !c.married && ages.any (fun age => age < 18)
  let ps0 := rows.zipIdx.map fun ((((a, i), d), g), k) =>
    person (sexOf c k n) (n == 1) ages a.wages a.selfEmployment a.pension i d g
      (if singleParent then 4 else 0)
  let compulsory := c.year == 2025 && (c.bool? "ilFullYearCompulsoryPension").getD false
  let reductions := (ps0.zip c.adults).map fun (p, a) =>
    if compulsory then min p.tax (compulsoryCredit2025 a.wages) else 0
  let ps := (ps0.zip reductions).map fun (p, reduction) =>
    { p with tax := p.tax - reduction, credit := p.credit + reduction, capitalTax := min p.capitalTax (p.tax - reduction) }
  -- NII: "סכום המענק היה - 1,176 ש"ח לכל ילד" (אוגוסט 2025).
  let schoolChildren := (c.children.filter (fun child => child.age >= 6 && child.age <= 16)).length
  let schoolGrant := if c.year == 2025 && n == 1 && !c.married then schoolChildren * 1176 else 0
  let unsup :=
    [(if schoolGrant > 0 then "child allowance: residents' children under 18 (NI Law s. 65-68), the household's children counted in age order; NII school grant included for dependent children aged 6-16; other eligibility categories and means-tested additions not modelled" else "child allowance: residents' children under 18 (NI Law s. 65-68), the household's children counted in age order; the study grant (מענק לימודים) and other means-tested additions not modelled")] ++
    (if c.interest != 0 then ["interest: taxed at 15 % unindexed rate (ITO s. 125ג(ג)(1)); CPI-linked 25 % track (s. 125ג(ב)), s. 125ג(ד) exceptions, s. 125ד-125ה deductions and s. 66(ב) separate-property attribution not modelled"] else []) ++
    (if c.capitalGains != 0 then ["capitalGains: taxed at 25 % real capital gain cap (ITO s. 91(ב)(1)); 30 % substantial-shareholder rate (s. 91(ב)(2)), inflationary split, and age-60+ s. 121 brackets not modelled"] else []) ++
    (if c.rentalIncome != 0 then ["rentalIncome: residential rent tracks (exemption / 10 %) not modelled; not taxed"] else []) ++
    (if c.adults.any (·.pension != 0) then ["pension: s. 9א exemption not modelled; taxed on the exertion scale; NI/health on pensions not modelled"] else []) ++
    (if c.adults.any (·.selfEmployment != 0) then ["selfEmployment: taken as net personal-exertion income; NI/health of the self-employed not modelled"] else []) ++
    (if c.pensionContributions != 0 || c.charitable != 0 then ["pensionContributions/charitable: s. 45א and 46 credits not modelled"] else []) ++
    []
  let kidsU18 := (c.children.filter (·.age < 18)).length
  let allowance := 12 * sumInts ((List.range kidsU18).map childAllowance) + schoolGrant
  Out.make c "IL" "ILS" (sumInts (ps.map (·.tax))) (surtaxes := [("s121b", sumInts (ps.map (·.surtax)))])
    (benefits := allowance)
    (employeeSocial := sumInts (ps.map fun p => p.ni + p.health))
    (detail := [Out.d "taxableIncome" (sumInts (ps.map fun p => p.exertion + p.capital)),
                Out.d "taxBeforeCredits" (sumInts (ps.map (·.taxBefore))),
                Out.d "creditPointsQuarters" (sumInts (ps.map (·.quarters))),
                Out.d "creditsUsed" (sumInts (ps.map (·.credit))),
                Out.d "capitalTax" (sumInts (ps.map (·.capitalTax))),
                Out.d "nationalInsurance" (sumInts (ps.map (·.ni))), Out.d "healthInsurance" (sumInts (ps.map (·.health))),
                Out.dStr "sexes" (String.intercalate "," ((List.range n).map fun k => if sexOf c k n then "F" else "M"))] ++
                (if compulsory then [Out.d "compulsoryPensionCreditUsed" (sumInts reductions),
                  Out.dStr "compulsoryPensionScope" "2025; all12months; qualifying employee6%; credit35% with679monthly contribution cap; private pension cashflow excluded from employeeSocial"] else []))
    (unsupported := unsup)

/- NI ceiling: on 1,000,000 a year (83,333 a month) the employee pays on 50,695 a month only. -/
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (employeeContrib 1000000).1 = (employeeContrib (12 * niCeilingMonth)).1
/- Two children: (169 + 214) x 12 = 4,596 a year. -/
#guard 12 * sumInts ((List.range 2).map childAllowance) = 4596

def country : Country :=
  { code := "IL", name := "Israel (income tax, national and health insurance)", currency := "ILS", year := "2025",
    compute := out }

end IlTax
