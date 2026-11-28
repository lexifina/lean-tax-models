import BgGlobal.Y2026.Pit.Params
import TaxKernel.Global

namespace BgRentHealth
open TaxKernel TaxKernel.Global Lean

/-- ЗЗО чл. 33, ал. 1, т. 1 и 2: Bulgarian nationals permanently living in Bulgaria.
An annual coverage history only determines the residual months for an inactive adult in this scope. -/
private def inactiveHealthResident (adult : Json) : Bool :=
  strField adult "nationality" == "BG" && strField adult "permanentResidence" == "BG" &&
    (adult.getObjVal? "resident").toOption == some (.bool true) &&
    ((adult.getObjVal? "national").toOption.all (· == .bool true)) &&
    (((adult.getObjVal? "age").toOption.bind (fun age => age.getNat?.toOption)).any (· ≥ 18)) &&
    ["wages", "pension", "selfEmployment"].all (fun key => match adult.getObjVal? key with
      | .error _ => true
      | .ok (.num amount) => amount.mantissa == 0
      | _ => false)

/-- ЗЗО чл. 33, ал. 2 и чл. 40, ал. 5, т. 1: `bgOtherHealthCoverageMonths` records all months
with coverage abroad or another domestic basis under ал. 1–3. An absent list is not an empty history.
Explicit `bgSelfPaidHealthMonths` still selects individual months; no covered month is charged twice. -/
def selfPaidMonths? (adult : Json) : Option (List Nat) := do
  let months := (List.range 12).map (· + 1)
  let other := (adult.getObjVal? "bgOtherHealthCoverageMonths").toOption
  let covered ← match other with
    | none => some #[]
    | some raw => do
      let values ← raw.getArr?.toOption
      guard (values.all fun value => months.any fun month => value == toJson month)
      pure values
  let remaining := months.filter fun month => !covered.contains (toJson month)
  if let some raw := (adult.getObjVal? "bgSelfPaidHealthMonths").toOption then
    let declared ← raw.getArr?.toOption
    return remaining.filter fun month => declared.contains (toJson month)
  guard (other.isSome && inactiveHealthResident adult)
  return remaining

def minimumFor (year : Nat) (months : List Nat) : Int × Int :=
  months.foldl (fun (base, due) month =>
    let part := BgTax26.minSelfInsuredY year (month - 1) / 2
    (base + part, due + (part * 8 + 50) / 100)) (0, 0)

def rentAssessment? (c : Canon) : Option (Int × Int) := do
  guard (c.year == 2025 || c.year == 2026)
  let [owner] := c.adults | none
  let #[adult] := arrField c.raw "adults" | none
  guard (owner.age ≥ 18 && owner.wages == 0 && owner.pension == 0 && owner.selfEmployment == 0 &&
    c.rentalIncome > 0 && c.dividends == 0 && c.capitalGains == 0 &&
    (adult.getObjVal? "resident").toOption == some (.bool true) &&
    (adult.getObjVal? "bgRentPaidEvenlyAllYear").toOption == some (.bool true))
  let months ← selfPaidMonths? adult
  guard (months.length == 12)
  -- ЗДДФЛ чл. 31, ал. 1: „придобитият доход се намалява с 10 на сто разходи“.
  let taxable := c.rentalIncome * (10000 - BgTax26.rentExpenseRate) / 100
  let (advanceBase, advances) := minimumFor c.year months
  -- ЗЗО чл. 40, ал. 5, т. 1: „годишно изравняване ... съгласно данните от данъчната декларация“;
  -- ал. 7: „максималният доход, определен със Закона за бюджета на държавното обществено осигуряване“.
  let finalBase := months.foldl (fun sum month =>
    let index : Nat := month - 1
    let rent := taxable / 12 + (if (index : Int) < taxable % 12 then 1 else 0)
    sum + min (BgTax26.maxInsurableY c.year index) (max (BgTax26.minSelfInsuredY c.year index / 2) rent)) 0
  -- ЗБНЗОК 2025 и 2026 чл. 2: „е 8 на сто“. Довнася се върху разликата, не върху целия доход втори път.
  return (finalBase, advances + ((finalBase - advanceBase) * 8 + 50) / 100)

def selfPaidHealth (c : Canon) : Int × Int :=
  if c.year != 2025 && c.year != 2026 then (0, 0) else
  (rentAssessment? c).getD <| (arrField c.raw "adults").toList.foldl (fun (base, due) adult =>
    let part := minimumFor c.year ((selfPaidMonths? adult).getD [])
    (base + part.1, due + part.2)) (0, 0)

end BgRentHealth
