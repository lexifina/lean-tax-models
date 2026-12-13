import BgGlobal.Y2026.Pit.Params
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace BgRentHealth
open TaxKernel TaxKernel.Global Lean

/-- ЗЗО чл. 33, ал. 1, т. 1 и 2: Bulgarian nationals permanently living in Bulgaria.
An annual coverage history only determines the residual months for an inactive adult in this scope. -/
private def inactiveHealthResident (adult : Json) : Bool :=
  TaxKernel.K.«nationality».str adult == "BG" && TaxKernel.K.«permanentResidence».str adult == "BG" &&
    (adult.getObjVal? TaxKernel.K.«resident».name).toOption == some (.bool true) &&
    ((adult.getObjVal? TaxKernel.K.«national».name).toOption.all (· == .bool true)) &&
    (((adult.getObjVal? TaxKernel.K.«age».name).toOption.bind (fun age => age.getNat?.toOption)).any (· ≥ 18)) &&
    ["wages", "pension", "selfEmployment"].all (fun key => match adult.getObjVal? key with
      | .error _ => true
      | .ok (.num amount) => amount.mantissa == 0
      | _ => false)

/-- ЗЗО чл. 33, ал. 2 и чл. 40, ал. 5, т. 1: `bgOtherHealthCoverageMonths` records all months
with coverage abroad or another domestic basis under ал. 1–3. An absent list is not an empty history.
Explicit `bgSelfPaidHealthMonths` still selects individual months; no covered month is charged twice. -/
def selfPaidMonths? (adult : Json) : Option (List Nat) := do
  let months := (List.range 12).map (· + 1)
  let other := (adult.getObjVal? TaxKernel.K.«bgOtherHealthCoverageMonths».name).toOption
  let covered ← match other with
    | none => some #[]
    | some raw => do
      let values ← raw.getArr?.toOption
      guard (values.all fun value => months.any fun month => value == toJson month)
      pure values
  let remaining := months.filter fun month => !covered.contains (toJson month)
  if let some raw := (adult.getObjVal? TaxKernel.K.«bgSelfPaidHealthMonths».name).toOption then
    let declared ← raw.getArr?.toOption
    return remaining.filter fun month => declared.contains (toJson month)
  guard (other.isSome && inactiveHealthResident adult)
  return remaining

/-- ЗЗО чл. 40, ал. 5, т. 1: months without another coverage basis for an adult declaring ordinary rent.
Canonical household inputs represent resident adults; explicit non-resident/non-national flags,
sole-trader accounts (insured under чл. 40, ал. 1, т. 2), or `bgRentPaidEvenlyAllYear = false` opt out. -/
private def rentLiableMonths? (adult : Json) : Option (List Nat) := do
  guard ((adult.getObjVal? TaxKernel.K.«bgRentPaidEvenlyAllYear».name).toOption != some (.bool false))
  guard ((adult.getObjVal? TaxKernel.K.«resident».name).toOption != some (.bool false))
  guard ((adult.getObjVal? TaxKernel.K.«national».name).toOption != some (.bool false))
  guard ((adult.getObjVal? TaxKernel.K.«soleTrader».name).toOption.isNone)
  let months := (List.range 12).map (· + 1)
  let covered ← match (adult.getObjVal? TaxKernel.K.«bgOtherHealthCoverageMonths».name).toOption with
    | none => some #[]
    | some raw => do
      let values ← raw.getArr?.toOption
      guard (values.all fun value => months.any fun month => value == toJson month)
      pure values
  let remaining := months.filter fun month => !covered.contains (toJson month)
  if let some raw := (adult.getObjVal? TaxKernel.K.«bgSelfPaidHealthMonths».name).toOption then
    let declared ← raw.getArr?.toOption
    return remaining.filter fun month => declared.contains (toJson month)
  return remaining

def minimumFor (year : Nat) (months : List Nat) : Int × Int :=
  months.foldl (fun (base, due) month =>
    let part := BgTax26.minSelfInsuredY year (month - 1) / 2
    (base + part, due + (part * 8 + 50) / 100)) (0, 0)

/-- ЗЗО чл. 40, ал. 5, т. 1 и ал. 7; ЗДДФЛ чл. 31, ал. 1 и чл. 32; ЗБДОО чл. 9; ЗБНЗОК чл. 2. -/
def rentAssessmentAdult? (year : Nat) (owner : Adult) (adult : Json) (rentWhole : Int) : Option (Int × Int) := do
  guard (year == 2025 || year == 2026)
  guard (owner.age ≥ 18 && owner.wages == 0 && owner.pension == 0 && owner.selfEmployment == 0 && rentWhole > 0)
  let months ← rentLiableMonths? adult
  guard (!months.isEmpty)
  -- ЗДДФЛ чл. 31, ал. 1: „придобитият доход се намалява с 10 на сто разходи“.
  let taxable := rentWhole * (10000 - BgTax26.rentExpenseRate) / 100
  let (advanceBase, advances) := minimumFor year months
  let nMonths : Int := months.length
  -- ЗЗО чл. 40, ал. 5, т. 1: „годишно изравняване ... съгласно данните от данъчната декларация“;
  -- ал. 7: „максималният доход, определен със Закона за бюджета на държавното обществено осигуряване“.
  let finalBase := months.zipIdx.foldl (fun sum (month, k) =>
    let index : Nat := month - 1
    let rent := taxable / nMonths + (if (k : Int) < taxable % nMonths then 1 else 0)
    sum + min (BgTax26.maxInsurableY year index) (max (BgTax26.minSelfInsuredY year index / 2) rent)) 0
  -- ЗБНЗОК 2025 и 2026 чл. 2: „е 8 на сто“. Довнася се върху разликата, не върху целия доход втори път.
  return (finalBase, advances + ((finalBase - advanceBase) * 8 + 50) / 100)

def rentShares (c : HouseholdLine) : List Int :=
  match c.adults with
  | [_] => [c.rentalIncome]
  | _ :: _ :: _ => [half1 c.rentalIncome, half2 c.rentalIncome]
  | [] => []

def rentAssessmentsByAdult (c : HouseholdLine) : List (Option (Int × Int)) :=
  let rawAdults := (TaxKernel.K.«adults».arr c.raw).toList
  ((c.adults.take 2).zip (rentShares c)).zipIdx.map fun ((owner, rentWhole), index) =>
    rentAssessmentAdult? c.year owner (rawAdults[index]?.getD .null) rentWhole

def rentAssessment? (c : HouseholdLine) : Option (Int × Int) :=
  let assessed := (rentAssessmentsByAdult c).filterMap id
  if assessed.isEmpty then none else
    some (assessed.foldl (fun (base, due) (b, d) => (base + b, due + d)) (0, 0))

def selfPaidHealth (c : HouseholdLine) : Int × Int :=
  if c.year != 2025 && c.year != 2026 then (0, 0) else
  let assessments := rentAssessmentsByAdult c
  (TaxKernel.K.«adults».arr c.raw).toList.zipIdx.foldl (fun (base, due) (adult, index) =>
    let part := (assessments[index]?.bind id).getD (minimumFor c.year ((selfPaidMonths? adult).getD []))
    (base + part.1, due + part.2)) (0, 0)

end BgRentHealth
