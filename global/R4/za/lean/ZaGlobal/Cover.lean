import ZaGlobal.ChargeIds
import ZaGlobal.Y2026.Model
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# South Africa: optional statutory inputs (absent by default)

A line without these keys computes exactly as before: the corporate family runs on the unchanged entity and the added
family books nothing.

Income Tax Act 58 of 1962:
* **s. 10 (1) (o) (ii)**: remuneration for services abroad of a qualifying resident is exempt up to R1,250,000
  (from 1 March 2020; `lawDate` before: in full). Adult `daysAbroad` (alias `daysOutsideCountry`) and
  `continuousDaysAbroad` give aggregate and continuous full days in the same relevant 12 months. The qualifying
  foreign services must have been rendered for an employer during those periods. If either day test is not met
  or substantiated by the inputs, a resident's `wagesForWorkAbroad` and
  `foreignEmploymentIncome` may report distinct payments; do not enter the same payment in both fields.
* **s. 8EA**: dividends on preference shares secured by a third party, not used for a qualifying purpose, are income
  (company `preferenceDividends`, `thirdPartyBacked`, `qualifyingPurpose`); otherwise exempt (s. 10 (1) (k)).
* **s. 7C**: an interest-free or low-interest loan by a connected natural person to a trust: the interest forgone at the
  official rate (`officialRateBp`) is a donation on the last day of the year (from 1 March 2017), taxed under s. 54 at
  20 % (25 % above R30 million) after the R100,000 annual exemption (s. 56 (2) (b)) (`incomes[]` kind `loanToTrust`).
* **s. 12J**: investments in a venture capital company were deductible to 30 June 2021 (`incomes[]` kind
  `vccInvestment`; `lawDate` before that date).
* **s. 10 (1) (k) (i) proviso (ii)/(jj)**: dividends from restricted equity instruments or employee share trusts for
  services are income (from 1 March 2017; `lawDate` before: exempt, dividends tax 20 %, s. 64E) (`incomes[]` kind
  `employeeShareTrustDividend`).
* **Employment Tax Incentive Act 26 of 2013, s. 7** (from 1 March 2022): per qualifying employee and month in the first
  12 months: 75 % of remuneration under R2,000; R1,500 to R4,500; R1,500 less half the excess to R7,500; half in the
  second 12 months (`etiEmployees`, `etiMonthlyRemuneration`, `etiSecondYear`); it reduces employees' tax.
-/

namespace ZaGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def jArr (j : Json) (k : String) : List Json := (arrField j k).toList
def has (j : Json) (k : String) : Bool := match j.getObjVal? k with | .ok _ => true | _ => false
def coRaw (g : CanonGlobal) : Json := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Json.null
def ci (g : CanonGlobal) (k : String) (d : Int := 0) : Int := intField (coRaw g) k d
def cb (g : CanonGlobal) (k : String) : Bool := boolField (coRaw g) k
def flag (g : CanonGlobal) (k : TaxKernel.InputKey) (_h : k.kind ∈ TaxKernel.boolKinds := by decide) : Bool :=
  g.company.flags.contains k.name
def incomesOf (g : CanonGlobal) (k : String) : List Json := (jArr g.raw "incomes").filter (strField · "kind" == k)
def sumI (l : List Json) (f : Json → Int) : Int := l.foldl (fun a x => a + f x) 0
def mulBp (x bp : Int) : Int := (x * bp + 5000) / 10000
def setProfit (g : CanonGlobal) (p : Int) : CanonGlobal := { g with company := { g.company with profit := p } }
def withWages (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with wages := a.wages + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«wages».name (toJson (TaxKernel.K.«wages».int a + d)))) else c.raw }
def withSE (c : HouseholdLine) (i : Nat) (d : Int) : HouseholdLine :=
  { c with adults := c.adults.zipIdx.map (fun (a, k) => if k == i then { a with selfEmployment := a.selfEmployment + d } else a),
           raw := let as := TaxKernel.K.«adults».arr c.raw
                  if i < as.size then c.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr (as.modify i fun a => a.setObjVal! TaxKernel.K.«selfEmployment».name (toJson (TaxKernel.K.«selfEmployment».int a + d)))) else c.raw }
def wageCharge (pit : List String → HouseholdLine → Json) (args : List String) (base : HouseholdLine) (g : CanonGlobal) (adds : List (Nat × Int)) (name statute : String) : List Charge :=
  if g.companyOnly || adds.all (·.2 == 0) then [] else
  let c' := adds.foldl (fun c (i, d) => withWages c i d) base
  [flatCharge .pit name (jsonIncomeTax (pit args c') - jsonIncomeTax (pit args base)) (statute := statute)]
def adultsJ (g : CanonGlobal) : List Json := (TaxKernel.K.«adults».arr g.household.raw).toList
def isCit (f : Family) : Bool := f.covers.any (· == .cit)

/-- concept `lawAsOf` (CXX): the date whose law applies, read on the line, the household or the company; `lawDate` is its alias -/
def lawDate (g : CanonGlobal) : String :=
  TaxKernel.K.«lawAsOf».str g.raw (TaxKernel.K.«lawAsOf».str g.household.raw (TaxKernel.K.«lawAsOf».str (g.raw.getObjValD TaxKernel.K.«company».name) (TaxKernel.K.«lawDate».str g.raw "9999-12-31")))
def keyed (g : CanonGlobal) : Bool := TaxKernel.K.«preferenceDividends».hasEntry (coRaw g)
def adjust (g : CanonGlobal) : CanonGlobal :=
  if cb g "thirdPartyBacked" && !(cb g "qualifyingPurpose") then setProfit g (g.company.profit + pos (ci g "preferenceDividends")) else g
private def fullDaysAbroad (adult : Json) : Int :=
  TaxKernel.K.«daysOutsideCountry».int adult (TaxKernel.K.«daysAbroad».int adult 0)
private def exceedsForeignEmploymentDays (adult : Json) : Bool :=
  decide (fullDaysAbroad adult > 183) -- s. 10 (1) (o) (ii) (aa) (a): "exceeding 183 full days"
private def qualifiesForeignEmploymentDays (adult : Json) : Bool :=
  let continuous := TaxKernel.K.«continuousDaysAbroad».int adult 0
  exceedsForeignEmploymentDays adult &&
    decide (continuous > 60 ∧ continuous ≤ fullDaysAbroad adult) -- s. 10 (1) (o) (ii) (bb): "exceeding 60 full days"
def feiTaxable (g : CanonGlobal) (a : Json) : Int :=
  let f := pos (TaxKernel.K.«wagesForWorkAbroad».int a (TaxKernel.K.«foreignEmploymentIncome».int a))
  if qualifiesForeignEmploymentDays a then
    if lawDate g < "2020-03-01" then 0 else pos (f - 1250000)
  else if a.getObjValD TaxKernel.K.«taxResident».name == toJson false then f
  else pos (TaxKernel.K.«wagesForWorkAbroad».int a) + pos (TaxKernel.K.«foreignEmploymentIncome».int a) -- Income Tax Act s. 1, gross income
/-- `terminationPayment` is an employer or associated-institution lump sum in respect of the end or change of
employment, excluding retirement lump sums and s. 23(p) amounts. `zaSeveranceAlternativeEligible` declares that the
facts satisfy s. 1(1) definition of severance benefit para. (b) or (c), including the applicable shareholding restriction. -/
def zaSeveranceEligible (adult : Json) : Bool :=
  decide (TaxKernel.K.«age».int adult ≥ 55) || TaxKernel.K.«zaSeveranceAlternativeEligible».bool adult -- s. 1 (1): "attained the age of 55 years"
def ordinaryTerminationTaxable (adult : Json) : Int :=
  if zaSeveranceEligible adult then 0 else pos (TaxKernel.K.«terminationPayment».int adult) -- Income Tax Act s. 1 (1) gross income para. (d)
/-- Route taxable foreign employment remuneration and nonqualifying termination remuneration into
the adult's ordinary-income base (`selfEmployment` in the 1.x model, so normal tax and taxable
income include them without creating UIF salary charges; Income Tax Act s. 1 (1) gross income
para. (d), definition of severance benefit, and s. 10 (1) (o) (ii); Rates Act 19 of 2023 Schedule I para. 1). -/
def route (m : GlobalModel) (g : CanonGlobal) : HouseholdLine :=
  let c := m.route g
  if g.companyOnly then c else
  let adds := (adultsJ g).zipIdx.map (fun (a, i) => (i, feiTaxable g a + ordinaryTerminationTaxable a))
  if adds.all (·.2 == 0) then c else
  adds.foldl (fun acc (i, d) => if d == 0 then acc else withSE acc i d) c
def wageAdds (g : CanonGlobal) : List (Nat × Int) :=
  (incomesOf g "employeeShareTrustDividend").map (fun j => (TaxKernel.K.«person».nat j, if lawDate g < "2017-03-01" then 0 else pos (TaxKernel.K.«amount».int j)))
  ++ (incomesOf g "vccInvestment").map (fun j => (TaxKernel.K.«person».nat j, if lawDate g < "2021-07-01" then -(pos (TaxKernel.K.«amount».int j)) else 0))
def eti (g : CanonGlobal) : Int :=
  let r := ci g "etiMonthlyRemuneration"
  let m := if r < 2000 then r * 75 / 100 else if r < 4500 then 1500 else if r < 7500 then 1500 - (r - 4500) / 2 else 0
  let m2 := if cb g "etiSecondYear" then m / 2 else m
  -- qualifying employees are employees of the employer (s. 6): at most the line's `employees` when it gives them
  let n := pos (ci g "etiEmployees")
  let n := if ci g "employees" > 0 then min n (ci g "employees") else n
  m2 * 12 * n
def donTax (x : Int) : Int := let t := pos (x - 100000); if t ≤ 30000000 then t / 5 else 6000000 + (t - 30000000) / 4
def extra (pit : List String → HouseholdLine → Json) (base : HouseholdLine) (args : List String) (g : CanonGlobal) : List Charge :=
  wageCharge pit args base g (wageAdds g) "Income tax: share-trust dividends, s. 12J"
    "Income Tax Act s. 10 (1) (k) (i), s. 12J; rates: 1.x model"
  ++ (let pre := sumI (incomesOf g "employeeShareTrustDividend") (fun j => pos (TaxKernel.K.«amount».int j))
      if lawDate g < "2017-03-01" && pre > 0 then [flatCharge .pit "Dividends tax" (pre / 5) (bearer := .withheld) (statute := "Income Tax Act s. 64E (20 %)") (chargeId := some ZaGlobal.ChargeIds.DwtPre2017)] else [])
  ++ (let don := if lawDate g < "2017-03-01" then 0 else sumI (incomesOf g "loanToTrust") (fun j => pos (mulBp (pos (TaxKernel.K.«amount».int j)) (TaxKernel.K.«officialRateBp».int j) - TaxKernel.K.«interestCharged».int j))
      if (incomesOf g "loanToTrust").isEmpty then [] else [flatCharge .estate "Donations tax (s. 7C deemed donation)" (donTax don) (base := don) (statute := "Income Tax Act s. 7C, s. 54, s. 56 (2) (b) (R100,000), s. 64 (20 %; 25 % above R30 million)")])
  ++ (if g.entity == .company && TaxKernel.K.«etiEmployees».hasEntry (coRaw g) then [flatCharge .pit "Employment tax incentive (reduces employees' tax)" (-(eti g)) (bearer := .employer)
        (statute := "Employment Tax Incentive Act 26 of 2013 s. 7 (from 1 March 2022)")] else [])

/-- `companyCarListPrice` gives the determined value for ordinary full-year private use, without a
maintenance plan, an operating lease or employee consideration (Income Tax Act Seventh Schedule para. 7(4)(a)(i)). -/
def ordinaryCompanyCarBenefit (adult : Json) : Int :=
  TaxKernel.K.«companyCarListPrice».int adult * 350 * 12 / 10000

/-- With a declared `employerPayroll`, `wagesForWorkAbroad` may give separate cash salary for a short assignment
by that same employer. `foreignEmploymentIncome` does not identify the payer and is not added to this payroll. -/
private def sdlRemunerationHousehold (g : CanonGlobal) : HouseholdLine :=
  (adultsJ g).zipIdx.foldl (fun household (adult, idx) =>
    let assignmentPay :=
      if exceedsForeignEmploymentDays adult || (employerOf g idx).payroll < 0 then 0
      else pos (TaxKernel.K.«wagesForWorkAbroad».int adult)
    let carRemuneration := pos (ordinaryCompanyCarBenefit adult) * 80 / 100 -- ITA Fourth Schedule para. 1(cB); SDL Act s. 3(4)
    let extraPay := assignmentPay + carRemuneration
    if extraPay == 0 then household else withWages household idx extraPay) g.household

/-- The household with the amounts this layer routes into ordinary income added to each adult (as `route` does). -/
def routedHousehold (g : CanonGlobal) : HouseholdLine :=
  let adds : List (Nat × Int) := (adultsJ g).zipIdx.map (fun (a, i) => (i, feiTaxable g a + ordinaryTerminationTaxable a))
  adds.foldl (fun acc (p : Nat × Int) => if p.2 == 0 then acc else withSE acc p.1 p.2) g.household

def wrap (f : Family) : Family :=
  if isCit f then { f with run := fun a g p => if g.entity == .company && keyed g then f.run a (adjust g) p else f.run a g p }
  else if f.isFamily ZaGlobal.sdl then
    { f with run := fun args g prev =>
      if g.entity == .company then f.run args g prev
      else f.run args { g with household := sdlRemunerationHousehold g } prev }
  else if (f.id == some TaxKernel.Global.stackFamilyId) then
    -- stackedOnRouted (2 Dec 2026): the taxable capital gain is «included in the taxable income» of the person
    -- (Income Tax Act s. 26A), so it stacks on the whole ordinary income: the amounts this layer routes into
    -- ordinary income (a termination payment that is not a severance benefit, s. 1 (1) gross income para. (d);
    -- taxable foreign employment income, s. 10 (1) (o) (ii)) are part of the income the gain stands on.
    { f with run := fun args g prev =>
      if g.entity == .company then f.run args g prev
      else f.run args { g with household := routedHousehold g } prev }
  else f

def family (m : GlobalModel) : Family :=
  { name := "optional statutory inputs (ZA)", covers := [], run := fun args g _ => extra m.pit (route m g) args g }

def withCover (m : GlobalModel) : GlobalModel :=
  { m with route := route m, families := m.families.map wrap ++ [family m] }

def dated : DatedModel := { ZaGlobal.dated with base := withCover ZaGlobal.dated.base, years := ZaGlobal.dated.years.map withCover }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard donTax 1100000 == 200000

end ZaGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : ZaGlobal.Cover.mulBp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : ZaGlobal.Cover.mulBp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : ZaGlobal.Cover.mulBp 10000 1 = 1 := by decide
-- provenance: property (independent expected value: rounding to the nearest unit, 1 x 0.4999 = 0.4999 -> 0 and 1 x 0.5001 = 0.5001 -> 1)
example : ZaGlobal.Cover.mulBp 1 4999 = 0 := by decide
example : ZaGlobal.Cover.mulBp 1 5001 = 1 := by decide
-- B1 helper tests: end
