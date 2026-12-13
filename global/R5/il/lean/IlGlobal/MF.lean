import IlGlobal.Model
import IlGlobal.CxxConcepts
import IlGlobal.Y2026.Model
import IlGlobal.Cover
import IlGlobal.CxeConcepts
import IlGlobal.HouseholdConcepts
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import IlGlobal.ChargeIds

/-!
# IL: statutory corrections to the household and company lines (cover/MF, cover/MF2), 2025 and the 2026 key

Israel, Income Tax Ordinance (New Version) and the Income Tax (Exemption on Residential Rental Income) Law 5750-1990.

* Household `rentalIncome` (residential): rent up to the exemption ceiling (NIS 5,654 a month, NIS 67,848 a year in 2025 and 2026, the ceiling frozen) is exempt; above it the individual may pay 10 % of the gross rent (Ordinance s. 122 (a)), or keep the exemption up to the adjusted ceiling (the ceiling less the excess: law 5750-1990 s. 2 (b), (c)) and pay the s. 121 rates on the rest (from 31 % below age 60; unused credit points are not set against it); the cheaper of the two is charged (NVG, 2026-11-25).

* Self-employed contributions (MF2): a self-employed person (עובד עצמאי) pays national insurance and health insurance on his income from self-employment at the reduced rate up to 60 % of the average wage and the regular rate above it, up to the maximum insurable income, on at least the minimum income for a self-employed person (חוק הביטוח הלאומי סעיפים 342, 345, לוח י'; חוק ביטוח בריאות ממלכתי סעיף 14). 2025 (BTL notice for the self-employed 2025): national insurance 4.47 % / 12.83 %, health 3.23 % / 5.17 % (5.16 % in January), reduced band ILS 7,522 a month, maximum 50,695 a month, minimum 37,608 a year. 2026 (BTL notice 2026): reduced band ILS 7,703, maximum 51,910 a month; the rates are unchanged; the minimum (a quarter of the average wage) is ILS 41,304. For a person who also has wages the reduced band and the maximum are used first by the wages; the minimum is applied only to a person without wages. Rates for persons above pension age are not distinguished here. For ordinary self-employed persons without wages, NI Law s. 345(b)(1)(a) and NII "52% מסכום דמי הביטוח הלאומי" reduce the contribution base by the deductible national-insurance portion, excluding health; ilSmallBusinessDeduction true excludes this adjustment.
* Income tax deduction of these contributions (MF2): 52 % of the national insurance part (not health) is deducted from income (Income Tax Ordinance s. 47A); computed with the year's own income tax on the self-employment income less the deductible amount.

Every rule below reads the year's own model (`m.pit` is the PIT line of that tax year) and applies to the years listed
with it. Lines without the heads named below compute exactly as before.
-/

namespace IlGlobal.MF
open TaxKernel TaxKernel.Global Lean

def pct (bp x : Int) : Int := divR .down (bp * x) BP

/-- An adult's wages raised by `d` (the year's own PIT then taxes the amount at its scale). -/
def addWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }

/-- An adult's self-employment income raised by `d` (for models whose PIT taxes it at the scale). -/
def addSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }

/-- Income tax (the 1100 charges of the year's PIT line) with `prev ++ adds` added to the adults' wages, less with
`prev` alone: the amounts taxed at the scale on top of the income already there. -/
def stackedFrom (m : GlobalModel) (args : List String) (g : CanonGlobal) (fld : String) (prev adds : List (Nat × Int)) : Int :=
  if adds.all (·.2 == 0) then 0 else
  let add := fun (c : HouseholdLine) (p : Nat × Int) => if fld == "selfEmployment" then addSE c p.1 p.2 else addWages c p.1 p.2
  let c0 := prev.foldl add (m.route g)
  jsonIncomeTax (m.pit args (adds.foldl add c0)) - jsonIncomeTax (m.pit args c0)

/-- A household total split between the adults as the kernel splits investment income (half each for a couple). -/
def split (g : CanonGlobal) (x : Int) : List (Nat × Int) :=
  if 2 ≤ g.household.adults.length then [(0, half1 (pos x)), (1, half2 (pos x))] else [(0, pos x)]

/-- Each adult's self-employment income. -/
def seOf (g : CanonGlobal) : List (Nat × Int) := g.household.adults.zipIdx.map fun (a, i) => (i, pos a.selfEmployment)

/-- Who pays a household aggregate (`incomePayers.<k>.payer`: bank, company, government, fund, individual, other;
"" when not given). -/
def payerOf (g : CanonGlobal) (k : String) : String :=
  match g.raw.getObjVal? TaxKernel.K.«incomePayers».name with
  | .ok o => (match o.getObjVal? k with
      | .ok f => (match f.getObjVal? TaxKernel.K.«payer».name with | .ok (.str s) => s | _ => "")
      | _ => "")
  | _ => ""

/-- The aggregate is paid by someone other than a bank or the government (a company, an individual, a fund). -/
def otherPayer (g : CanonGlobal) (k : String) : Bool :=
  let p := payerOf g k
  p == "company" || p == "individual" || p == "fund" || p == "other"

/-- The year's own family of that name run on a household aggregate as one more `incomes` record of the kind: the
charges of that record (rates, bands and dates as the family applies them), booked under `event`. -/
def viaRecord (m : GlobalModel) (args : List String) (g : CanonGlobal) (name : String) (k : IncomeKind) (x : Int)
    (event : String) : List Charge :=
  if x ≤ 0 then [] else
  match m.families.find? (·.name == name) with
  | none => []
  | some f =>
    let n := g.incomes.length
    let g' : CanonGlobal := { g with incomes := g.incomes ++ [{ kind := k, amount := x }] }
    -- L057 (reviewer D10): the record's charges by the index the making rule tags (`Charge.record`), not by the event text
    ((f.run args g' []).filter (fun c => c.record == some n)).map fun c => { c with event := event, record := none }

set_option linter.unusedVariables false in
def charges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly then [] else
  let h := g.household
  (if true then ((let x := h.rentalIncome; let c : Int := 67848; if x ≤ c then [] else (let t := min x (2 * (x - c)); let sc := (if m.year == 2026 then IlTax26.otherScale else IlTax.otherScale); let trackA := sumInts ((split g t).map fun (i, ti) => match h.adults[i]? with | some a => (if a.age ≥ 60 then stackedFrom m args g "wages" [] [(i, ti)] else (let w := pos a.wages + pos a.selfEmployment + pos a.pension; sc.tax Rule.unitHalfUp (w + ti) - sc.tax Rule.unitHalfUp w)) | none => 0); if trackA < pct 1000 x then [flatCharge .pit "מס על הכנסה מהשכרת דירת מגורים (פטור עד התקרה המתואמת)" trackA (eventTag := some .householdRent) (statute := "Income Tax (Exemption from Tax on Income from Rental of a Residential Apartment) Law 5750-1990 s. 2 (b), (c): above the ceiling the exemption runs to the adjusted ceiling = the ceiling less the excess (ceiling NIS 5,654 a month in 2025 and 2026), the rest taxed at the rates of Ordinance s. 121 (from 31 % for income not from personal exertion below age 60); or Ordinance s. 122 (a): 10 % of the gross rent; the cheaper track") (base := t)] else [charge .pit "מס על הכנסה מהשכרת דירת מגורים (10 %)" x (fun y => pct 10000 (pos y)) (fun y => pct 1000 y) (eventTag := some .householdRent) (chargeId := some IlGlobal.ChargeIds.RentTenPercentTrack) (statute := "Income Tax Ordinance s. 122 (a) (10 % of the gross residential rent); exemption law 5750-1990 ceiling NIS 5,654 a month")]))) else [])
  ++ (if true then ((h.adults.zipIdx.map fun (a, i) => if 0 < a.selfEmployment then (let w := pos a.wages; let s := pos a.selfEmployment; let band : Int := (if m.year == 2026 then 92436 else 90264); let ceil : Int := (if m.year == 2026 then 622920 else 608340); let mn : Int := (if m.year == 2026 then 41304 else 37608); let x := (if w ≤ 0 && !(TaxKernel.K.«ilSmallBusinessDeduction».bool g.household.raw) then IlGlobal.Cover.seAssessedBase s band mn else if w ≤ 0 then max mn s else s); let top := min x (pos (ceil - w)); let red := min top (pos (band - w)); let full := top - red; if top ≤ 0 then [] else [flatCharge .sscSelf "דמי ביטוח לאומי לעובד עצמאי" (pct 447 red + pct 1283 full) (event := s!"adult {i + 1}") (level := .social) (statute := "חוק הביטוח הלאומי סעיפים 342, 345, לוח י' (4.47 % עד 60 % מהשכר הממוצע, 12.83 % עד ההכנסה המרבית)") (base := top), flatCharge .sscSelf "דמי ביטוח בריאות לעובד עצמאי" (pct 323 red + (if m.year == 2026 then pct 517 full else divR .down (full * (516 + 11 * 517)) (12 * BP))) (event := s!"adult {i + 1}") (level := .social) (statute := "חוק ביטוח בריאות ממלכתי סעיף 14 (3.23 %; שיעור מלא 5.16 % בינואר 2025, 5.17 % מפברואר 2025 ובשנת 2026)") (base := top)]) else []).flatten) else [])
  ++ (if true then (h.adults.zipIdx.filterMap fun (a, i) => if 0 < a.selfEmployment then (let w := pos a.wages; let s := pos a.selfEmployment; let band : Int := (if m.year == 2026 then 92436 else 90264); let ceil : Int := (if m.year == 2026 then 622920 else 608340); let mn : Int := (if m.year == 2026 then 41304 else 37608); let x := (if w ≤ 0 && !(TaxKernel.K.«ilSmallBusinessDeduction».bool g.household.raw) then IlGlobal.Cover.seAssessedBase s band mn else if w ≤ 0 then max mn s else s); let top := min x (pos (ceil - w)); let red := min top (pos (band - w)); let full := top - red; let c := pct 5200 (pct 447 red + pct 1283 full); let d := stackedFrom m args g "selfEmployment" [] [(i, -(min c (pos a.selfEmployment)))]; if d != 0 then some (flatCharge .pit "ניכוי 52% מדמי הביטוח הלאומי של עובד עצמאי" d (event := s!"adult {i + 1}") (statute := "פקודת מס הכנסה סעיף 47א (52 % מדמי הביטוח הלאומי, ללא דמי ביטוח בריאות)") (base := c)) else none) else none) else [])

set_option linter.unusedVariables false in
def coCharges (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.entity == .company then [] else []

/-- ITO125B(2), as replaced by Amendment147(2005)s40 and raised by the
2011 tax-burden amendment:30% rather than25% for a substantial shareholder.
The flag asserts that all dividends here come from issuers in which the person
held at least10% of a means of control, directly/indirectly/with qualifying others,
at receipt or during the preceding12months (ITO88). Existing121B surcharges
remain in the dated PIT; this charge supplies only the missing5percentagepoints.
Official sources: https://fs.knesset.gov.il/16/law/16_lsr_299994.pdf ;
https://fs.knesset.gov.il/18/law/18_lsr_301335.pdf . -/
def substantialDividend (g : CanonGlobal) : List Charge :=
  if g.companyOnly || !(TaxKernel.K.«substantialShareholder».bool g.household.raw) then [] else
  let amount := pos g.household.dividends +
    sumInts ((g.incomes.filter (fun i => i.kind == .dividend)).map (fun i => pos i.amount))
  if amount == 0 then [] else
    [charge .pit "Income tax on dividends of a substantial shareholder: additional five percentage points"
      amount id (pct 500) (event := "household dividends")
      (statute := "ITO125B(2)/88; Amendment147s40 and2011tax-burden amendment:30% rather than25%, substantial ownership at receipt or in preceding12months;121B additions computed separately")]

/-- 2026-11-30: ITO s. 121ב (א1) (Amendment 276, ס"ח 3342 p. 150, from tax year 2025): "נוסף על האמור בסעיף קטן (א),
יחיד אשר הכנסתו החייבת ממקורות הוניים בשנת המס עלתה על הסכום הקבוע באותו סעיף קטן, יהיה חייב במס נוסף ... בשיעור של 2%";
"הכנסה חייבת ממקור הוני" = taxable income other than s. 2(1)-(2) and other personal-exertion income. Taxable residential
rent (s. 2(6); the gross rent on the s. 122 (a) 10 % track, or the taxable part under the exemption law) is such income and
is taxable income for s. 121ב (א) (3 %) too. The PIT line's s. 121ב reads exertion, interest, dividends and gains only, so the
surtax the rent adds (threshold 721,560, frozen by s. 120ב (ה)) is booked here, each adult's share stacked on his income. -/
def rentSurtax (m : GlobalModel) (args : List String) (g : CanonGlobal) : List Charge :=
  if g.companyOnly || m.year != 2026 then [] else
  let h := g.household
  let rc := (charges m args g).filter (fun c => (c.isEvent .householdRent) && c.oecd == .pit)
  if rc.isEmpty then [] else
  let r : Int := if rc.any (fun c => c.isId IlGlobal.ChargeIds.RentTenPercentTrack) then pos h.rentalIncome else sumInts (rc.map (·.base))
  if r ≤ 0 then [] else
  let n := h.adults.length
  let sh := fun (x : Int) => if n == 2 then [half1 x, half2 x] else [x]
  let ish : List Int := match h.adults with
    | [a0, a1] =>
      if pos a0.wages + pos a0.selfEmployment + pos a0.pension >= pos a1.wages + pos a1.selfEmployment + pos a1.pension
      then [h.interest, 0] else [0, h.interest]
    | _ => sh h.interest
  let caps : List Int := ((ish.zip (sh h.dividends)).zip (sh h.capitalGains)).map fun ((i, d), k) => pos i + pos d + pos k
  let thr : Int := IlTax26.surtaxThreshold
  let rd := fun (x rate : Int) => divR .halfUp (pos x * rate) BP
  let add := sumInts ((split g r).map fun (i, ri) =>
    match h.adults[i]? with
    | some a =>
      let e := pos a.wages + pos a.selfEmployment + pos a.pension
      let k := caps.getD i 0
      (rd (e + k + ri - thr) IlTax26.surtaxRate - rd (e + k - thr) IlTax26.surtaxRate) +
      (rd (k + ri - thr) IlTax26.surtaxCapitalRate - rd (k - thr) IlTax26.surtaxCapitalRate)
    | none => 0)
  if add == 0 then [] else
  [flatCharge .pit "Surtax s. 121ב (א), (א1) on residential rent" add (eventTag := some .householdRent) (base := r)
    (statute := "ITO s. 121ב (א) 3 % and (א1) 2 % (Amendment 276, ס\"ח 3342 p. 150) above 721,560 (s. 120ב (ה)); rent is income from a capital source")]

/-- 2026-11-30: National Health Insurance Law s. 14 (ה1) (Economic Policy Law 2004 s. 24(2), ס"ח התשס"ד p. 92): "מבוטח
שמשתלמת לו פנסיה מוקדמת כהגדרתה בסעיף 345ב לחוק הביטוח הלאומי, חייב לשלם למוסד דמי ביטוח בריאות, בשיעורים המשתלמים
מהכנסת עובד"; NI Law s. 345ב (א): an early pension is one paid under an enactment or employment agreement to an employee or
former employee before retirement age after full or partial retirement; (ה): for one who also works, the reduced rate covers
the pension only up to the band his work income leaves. So health insurance on the pension at the employee rates (3.23 % to
7,703 a month, 5.17 % above, to the maximum), stacked on the person's wages. Below retirement age = under 62, or a man
(adult sex "M") under 67. The national-insurance part (s. 345ב (ב): Table 10 column 4 without item 6) is not computed. -/
def earlyPensionHealth (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if g.companyOnly || m.year != 2026 then [] else
  let h := g.household
  h.adults.zipIdx.filterMap fun (a, i) =>
    let man := IlTax26.adultSex? h i == some false
    if a.pension ≤ 0 || a.age < 18 || !(a.age < 62 || (man && a.age < 67)) then none else
    let w := pos a.wages
    let he := (IlTax26.employeeContrib (w + a.pension)).2 - (IlTax26.employeeContrib w).2
    -- NI Law s. 345ב (ב): "מבוטח ... שמשתלמת לו פנסיה מוקדמת, חייב בתשלום דמי ביטוח ממלוא סכום הפנסיה המוקדמת";
    -- National Insurance Institute, early-pension rates from 1 January 2026: national insurance 1.02 % of the part
    -- of the pension up to 7,703 a month and 6.79 % above it up to 51,910 a month; (ה): for one who also works the
    -- reduced band is only what the work income leaves.
    let lo : Int := 12 * 7703
    let hi : Int := 12 * 51910
    let a0 := min w hi
    let b0 := min (w + a.pension) hi
    let red := pos (min b0 lo - min a0 lo)
    let ni := divR .halfUp (102 * red + 679 * (b0 - a0 - red)) 10000
    if he + ni ≤ 0 then none else
    some (flatCharge .sscEmployee "דמי ביטוח בריאות מפנסיה מוקדמת" (he + ni) (event := s!"adult {i + 1} pension") (level := .social)
      (base := a.pension) (statute := s!"National Health Insurance Law s. 14 (ה1) (health {he}); NI Law s. 345ב (א), (ב), (ה) (national insurance {ni}: 1.02 % / 6.79 %) (Economic Policy Law 2004 ss. 24(2), 27(5)); National Insurance Institute early-pension rates from 1 January 2026"))

/-- National Insurance Law s. 348 (ב): "מבוטח שאין לו הכנסה או שהכנסתו אינה מגיעה לסכום המזערי האמור לגביו בלוח י״א,
ישתלמו בעדו דמי הביטוח כאילו היתה הכנסתו הסכום המזערי האמור". National Insurance Institute, rates from 1 January 2026
(btl.gov.il, read 3 December 2026): "מי שאינו עובד ואין לו הכנסות חייבות בדמי ביטוח, חייב לשלם דמי ביטוח לאומי
מינימליים: דמי ביטוח לאומי בסך 143 ש״ח לחודש דמי ביטוח בריאות בסך 123 ש״ח לחודש": 266 a month, 3,192 a year.
Charged for an adult of 18 up to retirement age (under 62, a man under 67) who has no wage, business income, pension
or employment benefit in the year. A married woman who does not work is not charged (the homemaker exemption), nor a
person stated exempt (`ilNationalInsuranceExempt` on the adult: soldier, student arrangements, benefit recipients).
One who has income not from work pays percentages of it "ולא פחות מהמינימום": only this minimum is booked here. -/
def nonWorkerMinimum (m : GlobalModel) (g : CanonGlobal) : List Charge :=
  if g.companyOnly || m.year != 2026 then [] else
  let h := g.household
  let raws := (TaxKernel.K.«adults».arr h.raw).toList
  h.adults.zipIdx.filterMap fun (a, i) =>
    let j := raws.getD i Lean.Json.null
    let woman := IlTax26.sexOf h i h.adults.length
    let works := a.wages != 0 || a.selfEmployment != 0 || a.pension != 0 ||
      TaxKernel.K.«employeeShareBenefit».int j != 0 || TaxKernel.K.«studyFundEmployer».int j != 0
    if works || a.age < 18 || !(a.age < 62 || (!woman && a.age < 67)) || (woman && h.married) ||
        TaxKernel.K.«ilNationalInsuranceExempt».bool j then none else
    some (flatCharge .sscEmployee "דמי ביטוח לאומי ובריאות מינימליים (מי שאינו עובד)" 3192 (event := s!"adult {i + 1} non-worker") (level := .social)
      (statute := "National Insurance Law s. 348 (ב), Schedule 11; National Health Insurance Law s. 14; National Insurance Institute rates from 1 January 2026: 143 a month national insurance and 123 a month health insurance for one who does not work; percentages on income not from work are not computed"))

def family (m : GlobalModel) : Family :=
  { name := "statutory corrections (household heads)", covers := [.sscSelf],
     run := fun args g _ => charges m args g ++ coCharges m args g ++ substantialDividend g ++ rentSurtax m args g ++ earlyPensionHealth m g ++ nonWorkerMinimum m g }


def withMF (m : GlobalModel) : GlobalModel := { m with families := m.families ++ [family m] }

-- base: IlGlobal.Cover.dated
def before : DatedModel := IlGlobal.Cover.dated

def dated : DatedModel := { before with base := withMF before.base, years := before.years.map withMF }

end IlGlobal.MF
