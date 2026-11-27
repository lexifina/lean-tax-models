import AdGlobal.SecuritiesGains

/-! National Andorra IRPF22(3)(a)-(c),23,32,37 and43,2025/2026.
Private investment-insurance receipts retain nominal cash resources. The taxable
return enters the actual resident holder's savings in cents. Article4(4) covers
life-policy beneficiaries other than the policyholder. Pre2015 contracts,
deferred annuities and the unresolved exact-age70 table boundary are separate.
Sources, operative words, years and all conditions-/
namespace AdGlobal.InsuranceIncome
open Lean TaxKernel TaxKernel.Global

def tagged (j : Json) : Bool :=
  match j.getObjVal? "adInsuranceIncomeClass" with
  | .error _ => false
  | .ok .null => false
  | _ => true

def items (g : CanonGlobal) : List (Income × Json) :=
  g.incomes.zipIdx.filterMap fun (x,i) =>
    let j := (arrField g.raw "incomes").getD i Json.null
    if tagged j then some (x,j) else none

def paymentDate (g : CanonGlobal) (j : Json) : Option PropertyGains.CivilDate :=
  PropertyGains.dateOf (strField j "date" (strField g.raw "date" s!"{g.year}-12-31"))

/-- DA4(2) distinguishes contracts constituted before2015. Those historic
mathematical-reserve/age/remaining-term computations are not inferred here. -/
def currentContract (g : CanonGlobal) (j : Json) : Bool :=
  match PropertyGains.dateOf (strField j "adInsuranceStartDate"), paymentDate g j with
  | some a, some d =>
    d.year == g.year && 20150101 <= PropertyGains.dateValue a &&
    PropertyGains.dateValue a <= PropertyGains.dateValue d
  | _,_ => false

/-- The literal table has69 followed by "mes de70"; exactly70 is unresolved.
The supplied age is at constitution, not the recipient's current age. -/
def lifePercent (j : Json) : Option Int :=
  if !AdTax.relativeWhole j "adAnnuityAgeAtStart" true then none else
  let a := intField j "adAnnuityAgeAtStart"
  if a < 40 then some 40 else if a < 50 then some 35 else if a < 60 then some 28
  else if a <= 65 then some 24 else if a <= 69 then some 20
  else if a == 70 then none else some 8

/-- Actual contractual duration expressed in whole months, not months elapsed.
Article22(3)(c): at most5years12%; >5to10:16%; >10to15:20%; >15:25%. -/
def termPercent (j : Json) : Option Int :=
  if !AdTax.relativeWhole j "adAnnuityDurationMonths" true then none else
  let n := intField j "adAnnuityDurationMonths"
  if n <= 0 then none else if n <= 60 then some 12 else if n <= 120 then some 16
  else if n <= 180 then some 20 else some 25

def coreKnown (c : Canon) (x : Income) (j : Json) : Bool :=
  strField j "kind" == "other" && x.kind == .other &&
  AdTax.relativeWhole j "amount" true && FamilyReceipts.personKnown c j &&
  SavingsRecords.optionalBool ((arrField c.raw "adults").getD x.person Json.null) "taxResident" &&
  SavingsRecords.resident c j && SavingsRecords.consistentSource x j &&
  SavingsRecords.expensesKnown j && !FamilyReceipts.tagged j &&
  SavingsRecords.optionalBool j "adSavingsUnresolved" && !boolField j "adSavingsUnresolved"

def taxableC (g : CanonGlobal) (c : Canon) (x : Income) (j : Json) : Option Int :=
  if !coreKnown c x j then none else
  let cl := strField j "adInsuranceIncomeClass"
  if cl == "thirdPartyLife" then some 0 else
  if !currentContract g j then none else
  let expenseC := intField j "adSavingsExpenses" * 100
  if cl == "capital" then
    if AdTax.relativeWhole j "adInsurancePremiums" true
    then some ((x.amount - intField j "adInsurancePremiums") * 100 - expenseC) else none
  else if cl == "immediateLife" then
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
  { c with raw := c.raw.setObjVal! "_adInsuranceSavingsC" (Json.arr projected.toArray) }

def notes (m : GlobalModel) (g : CanonGlobal) : List String :=
  if !SavingsRecords.current g || g.entity == .company then [] else
  let c := m.route g
  (items g).zipIdx.flatMap fun ((x,j),i) =>
    match taxableC g c x j with
    | none => [s!"1100 IRPF insurance receipt {i+1}: class, recipient/residence, contract date, premiums, initial age or duration unresolved; not computed. Pre2015 contracts, deferred annuities, work-income products and exact initial age70 require separate treatment"]
    | some _ =>
      [if strField j "adInsuranceIncomeClass" == "thirdPartyLife" then
        s!"IRPF insurance receipt {i+1}: article4(4) life-policy beneficiary differs from policyholder; receipt outside IRPF"
       else s!"IRPF insurance receipt {i+1}: articles22(3)/23 private investment-insurance return enters actual holder's savings; nominal received cash retained; historic premiums are not current cash expenses"] ++
      (if strField j "adInsuranceIncomeClass" != "thirdPartyLife" && intField j "adSavingsExpenses" != 0 then
        [s!"IRPF insurance receipt {i+1}: declared eligible administration/custody/intermediary expense reduces taxable return; separate expense cash outlay is not deducted from gross/net"] else []) ++
      (if x.withheld != 0 then
        [s!"IRPF insurance receipt {i+1}: withholding settlement and foreign-tax credit are not computed"] else [])

def model (m : GlobalModel) : GlobalModel :=
  { m with route := route m, unsupported := fun args g => m.unsupported args g ++ notes m g }
def dated (d : DatedModel) : DatedModel :=
  { base := model d.base, years := d.years.map model }
end AdGlobal.InsuranceIncome
