import AdGlobal.SecuritiesGains
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! National Andorra IRPF22(3)(a)-(c),23,32,37 and43,2025/2026.
Private investment-insurance receipts retain nominal cash resources. The taxable
return enters the actual resident holder's savings in cents. Article4(4) covers
life-policy beneficiaries other than the policyholder. Historic contracts use
DA4; deferred contracts have a separate complete-calendar-year scope. The exact
age70 table boundary remains unresolved.
Sources, operative words, years and all conditions: owners/AD/INSURANCE_REVIEW.md. -/
namespace AdGlobal.InsuranceIncome
open Lean TaxKernel TaxKernel.Global

def tagged (j : Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«adInsuranceIncomeClass».name with
  | .error _ => false
  | .ok .null => false
  | _ => true

def items (g : CanonGlobal) : List (Income × Json) :=
  g.incomes.zipIdx.filterMap fun (x,i) =>
    let j := (TaxKernel.K.«incomes».arr g.raw).getD i Json.null
    if tagged j then some (x,j) else none

def paymentDate (g : CanonGlobal) (j : Json) : Option PropertyGains.CivilDate :=
  PropertyGains.dateOf (TaxKernel.K.«date».str j (TaxKernel.K.«date».str g.raw s!"{g.year}-12-31"))

/-- DA4(2): actual contract date determines the historic branch. -/
def contractKnown (g : CanonGlobal) (j : Json) : Bool :=
  match PropertyGains.dateOf (TaxKernel.K.«adInsuranceStartDate».str j), paymentDate g j with
  | some a, some d => d.year == g.year && PropertyGains.dateValue a <= PropertyGains.dateValue d
  | _,_ => false

def historicContract (j : Json) : Bool :=
  match PropertyGains.dateOf (TaxKernel.K.«adInsuranceStartDate».str j) with
  | some a => PropertyGains.dateValue a < 20150101
  | none => false

/-- Immediate annuities still require post2014 constitution. Historic age and
remaining-term computations are not inferred from current receipt facts. -/
def currentContract (g : CanonGlobal) (j : Json) : Bool :=
  match PropertyGains.dateOf (TaxKernel.K.«adInsuranceStartDate».str j), paymentDate g j with
  | some a, some d =>
    d.year == g.year && 20150101 <= PropertyGains.dateValue a &&
    PropertyGains.dateValue a <= PropertyGains.dateValue d
  | _,_ => false

/-- The literal table has69 followed by "mes de70"; exactly70 is unresolved.
The supplied age is at constitution, not the recipient's current age. -/
def lifePercent (j : Json) : Option Int :=
  if !AdTax.relativeWhole j "adAnnuityAgeAtStart" true then none else
  let a := TaxKernel.K.«adAnnuityAgeAtStart».int j
  if a < 40 then some 40 else if a < 50 then some 35 else if a < 60 then some 28
  else if a <= 65 then some 24 else if a <= 69 then some 20
  else if a == 70 then none else some 8

/-- Actual contractual duration expressed in whole months, not months elapsed.
Article22(3)(c): at most5years12%; >5to10:16%; >10to15:20%; >15:25%. -/
def termPercent (j : Json) : Option Int :=
  if !AdTax.relativeWhole j "adAnnuityDurationMonths" true then none else
  let n := TaxKernel.K.«adAnnuityDurationMonths».int j
  if n <= 0 then none else if n <= 60 then some 12 else if n <= 120 then some 16
  else if n <= 180 then some 20 else some 25

def coreKnown (c : Canon) (x : Income) (j : Json) : Bool :=
  TaxKernel.K.«kind».str j == "other" && x.kind == .other &&
  AdTax.relativeWhole j "amount" true && FamilyReceipts.personKnown c j &&
  SavingsRecords.optionalBool ((TaxKernel.K.«adults».arr c.raw).getD x.person Json.null) "taxResident" &&
  SavingsRecords.resident c j && SavingsRecords.consistentSource x j &&
  SavingsRecords.expensesKnown j && !FamilyReceipts.tagged j &&
  SavingsRecords.optionalBool j "adSavingsUnresolved" && !TaxKernel.K.«adSavingsUnresolved».bool j

/-- IRPF DA4(2)(a),(4),(5): first full capital settlement of a pre2015 contract.
Subtract reserve less premiums at31December2014, then bound the result by the
positive/negative general-law return. Earlier/current partial settlements and
separate expenses require allocation/interaction facts not computed here.
National2025/2026; owners/AD/HISTORIC_INSURANCE_REVIEW.md. -/
def capitalC (g : CanonGlobal) (x : Income) (j : Json) : Option Int :=
  if !contractKnown g j || !AdTax.relativeWhole j "adInsurancePremiums" true then none else
  let ordinary := x.amount - TaxKernel.K.«adInsurancePremiums».int j
  if historicContract j then
    if !["adInsuranceReserve2014", "adInsurancePremiums2014"].all (fun k => AdTax.relativeWhole j k true) ||
        TaxKernel.K.«adInsurancePremiums2014».int j > TaxKernel.K.«adInsurancePremiums».int j ||
        !SavingsRecords.optionalBool j "adInsurancePriorOrPartialRedemption" ||
        TaxKernel.K.«adInsurancePriorOrPartialRedemption».bool j || TaxKernel.K.«adSavingsExpenses».int j != 0
    then none else
    let transition := ordinary - TaxKernel.K.«adInsuranceReserve2014».int j + TaxKernel.K.«adInsurancePremiums2014».int j
    some (max (min ordinary 0) (min (max ordinary 0) transition) * 100)
  else
    if !["adInsuranceReserve2014", "adInsurancePremiums2014"].all (fun k =>
      PropertyGains.optionalWhole j k && intField j k == 0) then none else
    some (ordinary * 100 - TaxKernel.K.«adSavingsExpenses».int j * 100)

/-- DA4(2)(b)(i): the actual age at1January2015 selects the historic life
percentage. Original age remains required to determine the general-law cap.
The two declared completed ages must be possible over the elapsed dates. -/
def historicLifePercent (j : Json) : Option Int := do
  let a <- PropertyGains.dateOf (TaxKernel.K.«adInsuranceStartDate».str j)
  if !AdTax.relativeWhole j "adAnnuityAge2015" true ||
      !AdTax.relativeWhole j "adAnnuityAgeAtStart" true then none else
  let age := TaxKernel.K.«adAnnuityAge2015».int j
  let initial := TaxKernel.K.«adAnnuityAgeAtStart».int j
  let elapsed : Int := Int.ofNat (2015 - a.year)
  let lowest := initial + elapsed - (if a.month == 1 && a.day == 1 then 0 else 1)
  if age < lowest || age > initial + elapsed then none else
  lifePercent (j.setObjVal! TaxKernel.K.«adAnnuityAgeAtStart».name (toJson age))

/-- DA4(2)(b)(ii): remaining duration starts1January2015, not at the
receipt. Full contractual months plus the actual constitution date determine
the contractual end. Ambiguous month-end/leap-day adjustments are not inferred.
The actual payment date cannot be later than the calculated contract end. -/
def historicTermPercent (g : CanonGlobal) (j : Json) : Option Int := do
  let a <- PropertyGains.dateOf (TaxKernel.K.«adInsuranceStartDate».str j)
  let d <- paymentDate g j
  if !AdTax.relativeWhole j "adAnnuityDurationMonths" true ||
      TaxKernel.K.«adAnnuityDurationMonths».int j <= 0 || (a.month == 2 && a.day == 29) then none else
  let months := a.year * 12 + (a.month - 1) + (TaxKernel.K.«adAnnuityDurationMonths».nat j)
  let y := months / 12
  let m := months % 12 + 1
  let e : PropertyGains.CivilDate := {year := y, month := m, day := a.day}
  let endValue := PropertyGains.dateValue e
  if y > 9999 || a.day > daysInMonth y m || endValue <= 20150101 ||
      PropertyGains.dateValue d > endValue then none else
  if endValue <= 20200101 then some 12 else if endValue <= 20250101 then some 16
  else if endValue <= 20300101 then some 20 else some 25

/-- National2025/2026 DA4(2)(b),(4),(5): immediate historic annuity only,
without separate expenses or a partial-redemption history. General and historic
gross returns are calculated separately before applying both signed limits.
Sources/conditions: owners/AD/HISTORIC_ANNUITY_REVIEW.md. -/
def historicAnnuityC (g : CanonGlobal) (x : Income) (j : Json) : Option Int := do
  if !contractKnown g j || !historicContract j || TaxKernel.K.«adSavingsExpenses».int j != 0 ||
      !SavingsRecords.optionalBool j "adInsurancePriorOrPartialRedemption" ||
      TaxKernel.K.«adInsurancePriorOrPartialRedemption».bool j then none else
  let cl := TaxKernel.K.«adInsuranceIncomeClass».str j
  let ordinaryRate <- if cl == "immediateLife" then lifePercent j
    else if cl == "immediateTerm" then termPercent j else none
  let historicRate <- if cl == "immediateLife" then historicLifePercent j
    else historicTermPercent g j
  let ordinary := x.amount * ordinaryRate
  let transition := x.amount * historicRate
  some (max (min ordinary 0) (min (max ordinary 0) transition))

/-- IRPF22(3)(d),40,42: post2014 deferred private annuity, one annual
record per contract/holder for a complete calendar year. Actual accumulation
contract and annuity constitution are distinct dates. Constitution is1January;
temporary terms are whole years. The actual actuarial value less actual premiums
is included linearly for10years, or the shorter term, without a positive floor.
Partial periods, capital redemptions and fractional-cent annual allocations are
not inferred. National2025/2026; owners/AD/DEFERRED_ANNUITY_REVIEW.md. -/
def deferredAnnuityC (g : CanonGlobal) (x : Income) (j : Json) : Option Int := do
  if !currentContract g j ||
      !["adAnnuityActuarialValue", "adAnnuityPremiumsAtConstitution"].all (fun k => AdTax.relativeWhole j k true) ||
      !SavingsRecords.optionalBool j "adInsurancePriorOrPartialRedemption" ||
      TaxKernel.K.«adInsurancePriorOrPartialRedemption».bool j ||
      !["adInsuranceReserve2014", "adInsurancePremiums2014"].all (fun k =>
        PropertyGains.optionalWhole j k && intField j k == 0) then none else
  let original <- PropertyGains.dateOf (TaxKernel.K.«adInsuranceStartDate».str j)
  let constituted <- PropertyGains.dateOf (TaxKernel.K.«adAnnuityConstitutionDate».str j)
  let payment <- paymentDate g j
  if constituted.month != 1 || constituted.day != 1 ||
      PropertyGains.dateValue original >= PropertyGains.dateValue constituted ||
      constituted.year > g.year || payment.month != 12 || payment.day != 31 then none else
  let life := TaxKernel.K.«adInsuranceIncomeClass».str j == "deferredLife"
  let rate <- if life then lifePercent j else termPercent j
  let term := TaxKernel.K.«adAnnuityDurationMonths».int j
  if !life && (term % 12 != 0 || term <= 0 ||
      Int.ofNat g.year >= Int.ofNat constituted.year + term / 12) then none else
  let years : Int := if life then 10 else min 10 (term / 12)
  let poolC := (TaxKernel.K.«adAnnuityActuarialValue».int j - TaxKernel.K.«adAnnuityPremiumsAtConstitution».int j) * 100
  if poolC % years != 0 then none else
  let annualC := if Int.ofNat g.year < Int.ofNat constituted.year + years then poolC / years else 0
  some (x.amount * rate + annualC - TaxKernel.K.«adSavingsExpenses».int j * 100)

def taxableC (g : CanonGlobal) (c : Canon) (x : Income) (j : Json) : Option Int :=
  if !coreKnown c x j then none else
  let cl := TaxKernel.K.«adInsuranceIncomeClass».str j
  if cl == "thirdPartyLife" then some 0 else
  if cl == "capital" then capitalC g x j else
  if ["deferredLife", "deferredTerm"].contains cl then deferredAnnuityC g x j else
  if historicContract j then historicAnnuityC g x j else
  if !currentContract g j then none else
  let expenseC := TaxKernel.K.«adSavingsExpenses».int j * 100
  if cl == "immediateLife" then
    (lifePercent j).map fun rate => x.amount * rate - expenseC
  else if cl == "immediateTerm" then
    (termPercent j).map fun rate => x.amount * rate - expenseC
  else none

def route (m : GlobalModel) (g : CanonGlobal) : Canon :=
  let c := m.route g
  if !SavingsRecords.current g || g.entity == .company || (items g).isEmpty then c else
  let projected := c.adults.zipIdx.map fun (_,i) =>
    Json.mkObj [("amountC",toJson (isum ((items g).map fun (x,j) =>
      if x.person == i then (taxableC g c x j).getD 0 else 0)))]
  { c with raw := c.raw.setObjVal! TaxKernel.K.«_adInsuranceSavingsC».name (Json.arr projected.toArray) }

def notes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !SavingsRecords.current g || g.entity == .company then [] else
  let c := m.route g
  (items g).zipIdx.flatMap fun ((x,j),i) =>
    match taxableC g c x j with
    | none => [s!"1100 IRPF insurance receipt {i+1}: class, recipient/residence, contract date, premiums, initial age or duration unresolved; not computed. Pre2015 contracts, deferred annuities, work-income products and exact initial age70 require separate treatment"]
    | some _ =>
      [if TaxKernel.K.«adInsuranceIncomeClass».str j == "thirdPartyLife" then
        s!"IRPF insurance receipt {i+1}: article4(4) life-policy beneficiary differs from policyholder; receipt outside IRPF"
       else s!"IRPF insurance receipt {i+1}: articles22(3)/23 private investment-insurance return enters actual holder's savings; nominal received cash retained; historic premiums are not current cash expenses"] ++
      (if TaxKernel.K.«adInsuranceIncomeClass».str j == "capital" && historicContract j then
        [s!"IRPF insurance receipt {i+1}: DA4(2)(a),(4),(5) uses declared31December2014 reserve/premiums and both general-return limits; first full settlement, no separate expenses; partial-settlement histories are not computed"] else []) ++
      (if ["immediateLife", "immediateTerm"].contains (TaxKernel.K.«adInsuranceIncomeClass».str j) && historicContract j then
        [s!"IRPF insurance receipt {i+1}: DA4(2)(b),(4),(5) uses age or remaining contractual duration at1January2015, fixed across payment years and bounded by the general return; no separate expenses or partial-redemption history"] else []) ++
      (if ["deferredLife", "deferredTerm"].contains (TaxKernel.K.«adInsuranceIncomeClass».str j) then
        [s!"IRPF insurance receipt {i+1}: article22(3)(d) adds actual constitution value less premiums linearly over10years or the shorter whole-year term; complete calendar-year record, unchanged post2014 contract; partial periods and fractional-cent allocations are not computed"] else []) ++
      (if TaxKernel.K.«adInsuranceIncomeClass».str j != "thirdPartyLife" && TaxKernel.K.«adSavingsExpenses».int j != 0 then
        [s!"IRPF insurance receipt {i+1}: declared eligible administration/custody/intermediary expense reduces taxable return; separate expense cash outlay is not deducted from gross/net"] else []) ++
      (if x.withheld != 0 then
        [s!"IRPF insurance receipt {i+1}: withholding settlement and foreign-tax credit are not computed"] else [])

def model (m : GlobalModel) : GlobalModel :=
  { m with route := route m, unsupported := fun args g => m.unsupported args g ++ notes m g }
def dated (d : DatedModel) : DatedModel :=
  { base := model d.base, years := d.years.map model }
end AdGlobal.InsuranceIncome
