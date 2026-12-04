import DeGlobal.CapitalElection
import DeGlobal.HouseholdConcepts
import DeGlobal.PayrollMonth
import DeGlobal.Y2026.PitLine

/-!
# Household assessment years and application

EStG §52(1), current official text (consolidation 15 October 2026):
"Diese Fassung des Gesetzes ist ... erstmals für den Veranlagungszeitraum
2026 anzuwenden." EStG §32a supplies the 2026 tariff. This dispatcher uses
the existing 2026 PIT implementation for a household that states that year;
it changes no financial figure. 2025 retains its existing implementation.
https://www.gesetze-im-internet.de/estg/__52.html
https://www.gesetze-im-internet.de/estg/__32a.html
EStG §32d(6) and official ELSTER 2025 instructions require an application
for all capital income. The same CapitalElection.argsFor setting now applies
to native and legacy household assessments for 2025/2026.
Owner LEGACY_ASSESSMENT26_LAW_READY.json records versions, hashes and scope.

Other-year calculations and the separate PAP interface remain unchanged.
The original household parser, options, output and stream protocol are reused.
-/
namespace DeGlobal.LegacyAssessment
open Lean TaxKernel TaxKernel.Global

private def neutralOutside (record : Json) (keys : List String) : Bool :=
  match record with
  | .obj fields => fields.toList.all fun (key, value) => keys.contains key || value == .null ||
      value == toJson (0 : Int) || value == .bool false || value == .arr #[]
  | _ => false

private def isolatedTermination (year : Int) (args : List String) (home : Json) : Json × Int :=
  let unchanged := (home, 0)
  if !(year == 2025 || year == 2026) || !neutralOutside home ["id", "year", "adults", "rentalIncome", "capitalGains"] then unchanged else
  match Cover.arr home "adults" with
  | [person] =>
    let payment := Cover.num person "terminationPayment"
    let age := Cover.num person "age"
    -- EStG §§19(1) Nr.1,24 Nr.1(a),32a: retain ordinary wages and the separately assessed statutory pension.
    let withPension := HouseholdConcepts.ordinaryPensionTermination person
    let pensionKeys := if withPension then ["wages", "pension", "pensionStartYear", "pensionAnnualTaxFreeCents"] else []
    -- EStG §§34(1),8(2),6(1) Nr.4: car-benefit keys are neutral after ordinaryEmploymentPerson folds them into wages.
    if payment ≤ 0 || (Cover.has person "age" && age < 18) || (age ≥ 65 && !withPension) || !neutralOutside person
        (["id", "age", "wages", "terminationPayment", "terminationPaymentQualifiesForRelief", "terminationPaymentNoRelief",
          "companyCarListPrice", "carListPrice", "carFuelType", "carCommuteKm", "carEmployeeContribution",
          "employeeShareBenefit", "employeeShareRegular"] ++ pensionKeys) then unchanged else
    -- EStG §§19,24 Nr.1,9a,34(1): sole employee payment, employee allowance once, no payroll on compensation.
    let paid := Cover.setI person "deOrdinaryTerminationIncome" payment
    let eligible := Cover.flag person "terminationPaymentQualifiesForRelief" && !Cover.flag person "terminationPaymentNoRelief"
    -- EStG §§19,24 Nr.1(a),32d(1),34(1): retain a separately taxed private gain in the ordinary assessment.
    let gain := (_root_.parseHousehold home).capitalGains
    if gain < 0 || (gain > 0 && (eligible || args.contains "--32d6" || Cover.num home "rentalIncome" != 0)) then unchanged else
    let allowance := if year == 2026 then (DeTax26.ypFor year).arbeitnehmerPausch else (DeTax.ypFor year).arbeitnehmerPausch
    (home.setObjVal! "adults" (.arr #[paid]), if eligible then 100 * max 0 (payment - allowance) else 0)
  | _ => unchanged

private def ordinaryEmploymentPerson (person : Json) : Json :=
  let adjusted := (HouseholdConcepts.ordinaryCarWages? person).getD person
  let benefit := Cover.num person "employeeShareBenefit"
  -- EStG §19(1) Nr.1; SGB IV §14(1): regularly earned, currently taxable shares are remuneration.
  if benefit > 0 && (!Cover.has person "employeeShareRegular" || Cover.flag person "employeeShareRegular") &&
      neutralOutside person ["id", "age", "wages", "employeeShareBenefit", "employeeShareRegular",
        "carListPrice", "companyCarListPrice", "carFuelType", "carCommuteKm", "carEmployeeContribution"] then
    Cover.addI (Cover.setI adjusted "employeeShareBenefit" 0) "wages" benefit
  else adjusted

private def annualAssessment (args : List String) (j : Json) : Json :=
  let year := (_root_.parseHousehold j).year
  let effective := CapitalElection.argsFor year.toNat args
  -- EStG §§8(2),6(1) Nr.4; SGB IV §14(1): ordinary private-use remuneration enters wages once.
  let j := if year == 2025 || year == 2026 then
    match j.getObjValD "adults" with
    | .arr persons => j.setObjVal! "adults" (.arr (persons.map ordinaryEmploymentPerson))
    | _ => j
    else j
  let opts := deOpts effective
  let (j, net) := if opts.g || opts.gTariff then (j, 0) else
    match HouseholdConcepts.ordinarySeparateAssessment year effective j with
    | some (assessed, _) => (assessed, 0)
    | none => isolatedTermination year effective j
  if year == 2026 then DeTax26R.runHousehold { Y2026.opts26 opts with soleCompensationNetC := net } j
  else _root_.runHousehold { opts with soleCompensationNetC := net } j

def assessment (args : List String) (j : Json) : Json :=
  let facts := j.getObjValD "payrollMonth"
  if facts == Json.null then annualAssessment args j else
    PayrollMonth.attach j facts (annualAssessment args (j.setObjVal! "payrollMonth" .null))

partial def loop (args : List String) (input out : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let text := line.trimAscii.toString
  if !text.isEmpty then
    match Json.parse text with
    | .ok j => out.putStrLn (assessment args j).compress
    | .error e => out.putStrLn (Json.mkObj [("error", .str s!"bad JSON: {e}")]).compress
  out.flush
  loop args input out

def main (args : List String) : IO Unit := do
  if args.contains "--pap" then return ← _root_.legacyMain args
  let files := args.filter (fun a => !a.startsWith "--")
  let out ← IO.getStdout
  let input ← match files with
    | f :: _ => do let h ← IO.FS.Handle.mk f .read; pure (IO.FS.Stream.ofHandle h)
    | [] => IO.getStdin
  loop args input out

end DeGlobal.LegacyAssessment
