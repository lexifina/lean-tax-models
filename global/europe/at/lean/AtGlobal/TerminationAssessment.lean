import TaxKernel.Global
import AtGlobal.Y2026.Pit.Household
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace AtGlobal.TerminationAssessment
open TaxKernel TaxKernel.Global Lean

private def onlyFields (record : Json) (names : List String) : Bool :=
  match record.getObj? with
  | .ok fields => fields.toList.all (fun field => names.contains field.1)
  | .error _ => false

/-- EStG § 67 Abs. 3, 6 und 10; ASVG § 49 Abs. 3 Z 7: the whole amount is
a genuine employer termination payment subject to ordinary annual assessment,
not a fund distribution, settlement, social plan, or payment already in wages. -/
def amount (modelYear : String) (args : List String) (g : CanonGlobal) (adult : Json) : Option Int := do
  let home := g.raw.getObjValD TaxKernel.K.«household».name
  let count := (TaxKernel.K.«adults».arr home).size
  guard (0 < count && count ≤ 2) -- EStG §§ 1, 2: separate assessment of each recipient.
  -- EStG § 67 Abs. 10: "Sonstige Bezüge, die nicht unter Abs. 1 bis 8 fallen, sind wie ein laufender Bezug ... nach
  -- dem Lohnsteuertarif ... der Besteuerung zu unterziehen": the tariff is the residual rule, so a termination payment
  -- without a stated fact for the 6 % rules of Abs. 3 or 6 is assessed here; only an express false keeps it out.
  guard (adult.getObjValD TaxKernel.K.«atTerminationOrdinaryAssessmentConfirmed».name != Json.bool false)
  let payments ← match home.getObjVal? TaxKernel.K.«atPayments».name with
    | .error _ => some (14 : Int)
    | .ok value => value.getInt?.toOption
  let wageFields := ["age", "wages", "terminationPayment", "atTerminationOrdinaryAssessmentConfirmed",
    "atTerminationSixPercentAllConfirmed"]
  -- EStG § 26 Z 7 lit. a: apply § 67 Abs. 10 on top of the restored ordinary wages, not the cash balance.
  let converted := adult.getObjValD TaxKernel.K.«atPensionWageConversionTaxable».name == Json.bool true &&
    (adult.getObjValD TaxKernel.K.«employerPensionContribution».name).getInt?.toOption.any (· > 0)
  let simpleWage := (adult.getObjValD TaxKernel.K.«wages».name).getInt?.toOption.any (· > 0) &&
    onlyFields adult (wageFields ++ (if converted then ["employerPensionContribution", "atPensionWageConversionTaxable"] else []))
  guard (g.entity == .household && (g.year == 2025 || g.year == 2026) && modelYear.toNat? == some g.year &&
    (g.raw.getObjValD TaxKernel.K.«year».name).getInt?.toOption == some (g.year : Int) &&
    (home.getObjValD TaxKernel.K.«year».name == Json.null || (home.getObjValD TaxKernel.K.«year».name).getInt?.toOption == some (g.year : Int)) &&
    12 ≤ payments && payments ≤ 14 && args.all (fun arg => ["--global", s!"--payments={payments}"].contains arg))
  guard (onlyFields g.raw ["schema", "country", "id", "entity", "year", "household"] &&
    onlyFields home ["id", "year", "adults", "children", "married", "atPayments"] &&
    (home.getObjValD TaxKernel.K.«children».name == Json.null || home.getObjValD TaxKernel.K.«children».name == Json.arr #[]) &&
    (simpleWage || (payments == 12 && onlyFields adult (wageFields ++
      ["selfEmployment", "employeeShareBenefit", "employeeShareScheme"]))))
  guard ((adult.getObjValD TaxKernel.K.«atTerminationSixPercentAllConfirmed».name == Json.null ||
          adult.getObjValD TaxKernel.K.«atTerminationSixPercentAllConfirmed».name == Json.bool false) &&
    (adult.getObjValD TaxKernel.K.«employeeShareScheme».name == Json.null || (adult.getObjValD TaxKernel.K.«employeeShareScheme».name).getBool?.isOk) &&
    ["wages", "selfEmployment", "employeeShareBenefit"].all (fun key => adult.getObjValD key == Json.null ||
      ((adult.getObjValD key).getInt?.toOption.any (fun value => value >= 0))))
  let age ← (adult.getObjValD TaxKernel.K.«age».name).getInt?.toOption
  let payment ← (adult.getObjValD TaxKernel.K.«terminationPayment».name).getInt?.toOption
  guard (18 ≤ age && age < 60 && payment > 0)
  return payment

/-- EStG §§ 16 Abs. 3, 25, 33, 67 Abs. 10: only the unused part of the
annual employment expense allowance reduces this additional employment income. -/
private def increase (payment allowance netWage : Int) : Int :=
  max 0 (100 * payment - max 0 (allowance - max 0 netWage))

def charges (modelYear : String) (args : List String) (original current : CanonGlobal) : List Charge :=
  ((TaxKernel.K.«adults».arr (original.raw.getObjValD TaxKernel.K.«household».name)).toList.zipIdx).filterMap fun (adult, index) => do
    let payment ← amount modelYear args original adult
    let due : Int ← if current.year == 2026 then do
      let person ← (AtTax26.personsOf current.household {})[index]?
      let base := AtTax26.base person false
      let extra := increase payment AtTax26.wkPauschale (base.wageL - base.sv.total)
      -- EStG § 39(5): when the payment first supplies net employment income, apply the other-income allowance once.
      let allowance := if base.wageL == 0 && extra > 0 then AtTax26.vfbAmount base.selfE else 0
      let after := AtTax26.taxOf { base with einkommen := base.einkommen + extra - allowance } {} false person
      pure (AtTax26.toEur (after.total - (AtTax26.taxOf base {} false person).total))
    else do
      let person ← (AtTax.personsOf current.household {})[index]?
      let base := AtTax.base person false
      let extra := increase payment AtTax.wkPauschale (base.wageL - base.sv.total)
      -- EStG § 39(5): when the payment first supplies net employment income, apply the other-income allowance once.
      let allowance := if base.wageL == 0 && extra > 0 then AtTax.vfbAmount base.selfE else 0
      let after := AtTax.taxOf { base with einkommen := base.einkommen + extra - allowance } {} false person
      pure (AtTax.toEur (after.total - (AtTax.taxOf base {} false person).total))
    guard (due != 0)
    return flatCharge .pit "Regulär veranlagter Beendigungsbezug" due
      (statute := "EStG §§ 1, 2, 16, 25, 33, 39 Abs. 5, 67 Abs. 3, 6 und 10; ASVG § 49 Abs. 3 Z 7") (base := payment)

end AtGlobal.TerminationAssessment
