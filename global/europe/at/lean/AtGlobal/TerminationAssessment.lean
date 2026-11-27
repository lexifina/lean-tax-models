import TaxKernel.Global
import AtGlobal.Y2026.Pit.Household

namespace AtGlobal.TerminationAssessment
open TaxKernel TaxKernel.Global Lean

private def onlyFields (record : Json) (names : List String) : Bool :=
  match record.getObj? with
  | .ok fields => fields.toList.all (fun field => names.contains field.1)
  | .error _ => false

/-- EStG § 67 Abs. 3, 6 und 10; ASVG § 49 Abs. 3 Z 7: the whole amount is
a genuine employer termination payment subject to ordinary annual assessment,
not a fund distribution, settlement, social plan, or payment already in wages. -/
def amount (modelYear : String) (args : List String) (g : CanonGlobal) : Option Int := do
  let home := g.raw.getObjValD "household"
  let [adult] := (arrField home "adults").toList | none
  guard (adult.getObjValD "atTerminationOrdinaryAssessmentConfirmed" == Json.bool true)
  guard (g.entity == .household && (g.year == 2025 || g.year == 2026) && modelYear.toNat? == some g.year &&
    (g.raw.getObjValD "year").getInt?.toOption == some (g.year : Int) &&
    (home.getObjValD "year").getInt?.toOption == some (g.year : Int) &&
    (home.getObjValD "atPayments").getInt?.toOption == some 12 &&
    args.all (fun arg => ["--global", "--payments=12"].contains arg))
  guard (onlyFields g.raw ["schema", "country", "id", "entity", "year", "household"] &&
    onlyFields home ["id", "year", "adults", "children", "married", "atPayments"] &&
    (home.getObjValD "children" == Json.null || home.getObjValD "children" == Json.arr #[]) &&
    onlyFields adult ["age", "wages", "employeeShareBenefit", "employeeShareScheme", "terminationPayment",
      "atTerminationOrdinaryAssessmentConfirmed", "atTerminationSixPercentAllConfirmed"])
  guard ((adult.getObjValD "atTerminationSixPercentAllConfirmed" == Json.null ||
          adult.getObjValD "atTerminationSixPercentAllConfirmed" == Json.bool false) &&
    (adult.getObjValD "employeeShareScheme" == Json.null || (adult.getObjValD "employeeShareScheme").getBool?.isOk) &&
    ["wages", "employeeShareBenefit"].all (fun key => adult.getObjValD key == Json.null ||
      ((adult.getObjValD key).getInt?.toOption.any (fun value => value >= 0))))
  let age ← (adult.getObjValD "age").getInt?.toOption
  let payment ← (adult.getObjValD "terminationPayment").getInt?.toOption
  guard (18 ≤ age && age < 60 && payment > 0)
  return payment

/-- EStG §§ 16 Abs. 3, 25, 33, 67 Abs. 10: only the unused part of the
annual employment expense allowance reduces this additional employment income. -/
private def increase (payment allowance netWage : Int) : Int :=
  max 0 (100 * payment - max 0 (allowance - max 0 netWage))

def charges (payment : Int) (current : CanonGlobal) : List Charge := Id.run do
  let due := if current.year == 2026 then Id.run do
      let person := (AtTax26.personsOf current.household {}).headD default
      let base := AtTax26.base person false
      let extra := increase payment AtTax26.wkPauschale (base.wageL - base.sv.total)
      let after := AtTax26.taxOf { base with einkommen := base.einkommen + extra } {} false person
      return AtTax26.toEur (after.total - (AtTax26.taxOf base {} false person).total)
    else Id.run do
      let person := (AtTax.personsOf current.household {}).headD default
      let base := AtTax.base person false
      let extra := increase payment AtTax.wkPauschale (base.wageL - base.sv.total)
      let after := AtTax.taxOf { base with einkommen := base.einkommen + extra } {} false person
      return AtTax.toEur (after.total - (AtTax.taxOf base {} false person).total)
  return if due == 0 then [] else [flatCharge .pit "Regulär veranlagter Beendigungsbezug" due
    (statute := "EStG §§ 16, 25, 33, 67 Abs. 3, 6 und 10; ASVG § 49 Abs. 3 Z 7") (base := payment)]

end AtGlobal.TerminationAssessment
