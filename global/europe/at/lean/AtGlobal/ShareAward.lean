import AtGlobal.TerminationAssessment

namespace AtGlobal.ShareAward
open TaxKernel TaxKernel.Global Lean

private def onlyFields (record : Json) (names : List String) : Bool :=
  match record.getObj? with
  | .ok fields => fields.toList.all (fun field => names.contains field.1)
  | .error _ => false

private structure Split where
  recipient : Json
  wages : Int
  sixth : Int
  within : Int
  excess : Int

private def split? (modelYear : String) (args : List String) (g : CanonGlobal) : Option Split := do
  let home := g.raw.getObjValD "household"
  guard (g.entity == .household && (g.year == 2025 || g.year == 2026) && modelYear.toNat? == some g.year &&
    (g.raw.getObjValD "year").getInt?.toOption == some (g.year : Int) &&
    (home.getObjValD "year").getInt?.toOption == some (g.year : Int) &&
    (home.getObjValD "atPayments").getInt?.toOption == some 12 &&
    args.all (fun arg => ["--global", "--payments=12"].contains arg))
  guard (onlyFields g.raw ["schema", "country", "id", "entity", "year", "household"] &&
    onlyFields home ["id", "year", "adults", "children", "married", "atPayments", "interest"] &&
    [Json.null, Json.arr #[]].contains (home.getObjValD "children") &&
    [Json.null, Json.bool false].contains (home.getObjValD "married") &&
    (home.getObjValD "interest" == Json.null || (home.getObjValD "interest").getInt?.toOption.any (· ≥ 0)))
  let adults := arrField home "adults"
  guard (adults.size == 1)
  let adult ← adults[0]?
  guard (onlyFields adult ["age", "wages", "employeeShareBenefit", "atShareSpecialConfirmed", "employeeShareScheme",
    "atRegelbesteuerung", "atShareDecemberPayrollConfirmed", "atShareRegularSvCents", "atShareExcessSvCents"] &&
    adult.getObjValD "atShareSpecialConfirmed" == Json.bool true &&
    [Json.null, Json.bool false].contains (adult.getObjValD "employeeShareScheme") &&
    (adult.getObjValD "age" == Json.null || (adult.getObjValD "age").getInt?.toOption.any (· ≥ 0)) &&
    (adult.getObjValD "atRegelbesteuerung" == Json.null || (adult.getObjValD "atRegelbesteuerung").getBool?.isOk))
  let wages ← (adult.getObjValD "wages").getInt?.toOption
  let award ← (adult.getObjValD "employeeShareBenefit").getInt?.toOption
  guard (wages > 0 && award > 0 && 100 * wages % 12 == 0)
  let sixth := 100 * wages / 6 -- EStG § 67 Abs. 2: „ein Sechstel der ... auf das Kalenderjahr umgerechneten laufenden Bezüge“.
  let within := min sixth (100 * award)
  return ⟨adult, 100 * wages, sixth, within, 100 * award - within⟩

private def correction? (g : CanonGlobal) (split : Split) : Option Int := do
  -- EStG § 67 Abs. 2, 10 und 12: sole December award, twelve equal wages, and payroll-attributed deductible contributions.
  guard (split.recipient.getObjValD "atShareDecemberPayrollConfirmed" == Json.bool true && split.excess > 0 &&
    split.sixth ≤ (AtTax26.ypOf g.year).szFreigrenze)
  let regularSv ← (split.recipient.getObjValD "atShareRegularSvCents").getInt?.toOption
  let excessSv ← (split.recipient.getObjValD "atShareExcessSvCents").getInt?.toOption
  guard (0 ≤ regularSv && regularSv ≤ split.wages && 0 ≤ excessSv && excessSv ≤ split.excess)
  let ordinary := split.wages + split.excess - regularSv - excessSv
  if g.year == 2026 then
    let person ← (AtTax26.personsOf g.household {})[0]?
    let (before, base, elected) := AtTax26.bestTax person {}
    let income := max 0 (ordinary - AtTax26.wkPauschale) + (if elected then person.interest else 0)
    let after := AtTax26.taxOf { base with einkommen := income } {} elected person
    guard (after.t2 ≥ 0) -- EStG § 33 Abs. 8: a contribution-dependent refund needs additional payroll facts.
    return AtTax26.toEur after.total - AtTax26.toEur before.total
  else
    let person ← (AtTax.personsOf g.household {})[0]?
    let (before, base, elected) := AtTax.bestTax person {}
    let income := max 0 (ordinary - AtTax.wkPauschale) + (if elected then person.interest else 0)
    let after := AtTax.taxOf { base with einkommen := income } {} elected person
    guard (after.t2 ≥ 0)
    return AtTax.toEur after.total - AtTax.toEur before.total

def charges (modelYear : String) (args : List String) (g : CanonGlobal) : List Charge :=
  (do
    let split ← split? modelYear args g
    let due ← correction? g split
    guard (due != 0)
    return flatCharge .pit "Steuer auf den Sechstelüberhang der Mitarbeiterbeteiligung" due
      (statute := "EStG §§ 16 Abs. 3, 27a Abs. 1 und 5, 33, 39 Abs. 3, 67 Abs. 1, 2, 10 und 12")).toList

def notice (modelYear : String) (args : List String) (g : CanonGlobal) : List String :=
  match split? modelYear args g with
  | none => ["EStG § 67: income tax on a confirmed special share benefit is not computed; the employeeShareBenefit input is not added to gross or net"]
  | some split =>
    let amounts := s!"EStG § 67: for twelve equal regular payments and one wholly taxable December award, {split.within} cents are within the annual sixth and {split.excess} cents are tariff income. "
    if (correction? g split).isSome then
      [amounts ++ "Annual assessment on payroll-confirmed deductions is included in OECD 1100; the nested PIT, gross and net lines exclude the award."]
    else [amounts ++ "OECD 1100 is partial, not the annual liability. The payment schedule and attributable deductions must be confirmed and the assessment within scope; the nested PIT, gross and net lines exclude the award."]

end AtGlobal.ShareAward
