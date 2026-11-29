import PtGlobal.VehicleUse

namespace PtGlobal.ActivePension
open TaxKernel Lean

def kind (adult : Json) : String :=
  if intField adult "pension" > 0 then
    (adult.getObjValAs? String "pt_pensionKind").toOption.getD (if intField adult "age" ≥ 67 then "oldAge" else "")
  else ""

def rates (adult : Json) : Option (Int × Int) :=
  if (adult.getObjValAs? String "pt_employeeContributionRegime").toOption.getD "general" != "general" then none
  else match kind adult with
    | "oldAge" => some (750, 1640)  -- CRC arts. 89.º e 91.º(2): “16,4% e de 7,5%”.
    | "invalidity" => some (890, 1930)  -- CRC arts. 89.º e 91.º(1): “19,3% e de 8,9%”.
    | _ => none

def independentExempt (adult : Json) : Bool :=
  ["oldAge", "invalidity"].contains (kind adult) &&
    (adult.getObjValAs? Bool "pt_independentWorkCompatibleWithPension").toOption.getD true  -- CRC art. 157.º(1)(b): “a actividade profissional seja legalmente cumulável”.

def carCents (adult : Json) : Int :=
  let cost := max 0 ((adult.getObjValAs? Int "companyCarAcquisitionCost").toOption.getD (intField adult "companyCarListPrice"))
  let months := min 12 (max 0 ((adult.getObjValAs? Int "companyCarMonthsUsed").toOption.getD 12))
  let written := (adult.getObjValAs? Bool "companyCarWrittenPrivateUse").toOption
  let permanent := (adult.getObjValAs? Bool "companyCarPermanentAssignment").toOption
  let expenses := (adult.getObjValAs? Bool "companyCarEmployerPaysExpenses").toOption.getD true
  let restUse := written == some true && permanent == some true && boolField adult "companyCarWeeklyRestUse"
  let excluded := max 0 (intField adult "companyCarRestOvertimeExcludedMonths")
  let eligible := if !written.getD true then 0 else if restUse then max 0 (months - excluded)
    else if permanent.getD true && expenses then months else 0
  (cost * 75 * eligible + 50) / 100  -- CRC art. 46.º-A(1)–(4): “0,75% do custo de aquisição da viatura”.

structure Assessment where
  base : Int
  worker : Int
  employer : Int

def assess (adult : Json) (cashCents : Int) : Option Assessment := do
  let (worker, employer) ← rates adult
  let base := max 0 (cashCents + carCents adult)
  return { base, worker := (base * worker + 5000) / 10000, employer := (base * employer + 5000) / 10000 }

def cash (household : Canon) (index : Nat) (wages : Int) : Int :=
  (household.int? (if index == 0 then "pt_wagesCents1" else "pt_wagesCents2")).getD (100 * wages)

def details (household : Canon) : List (String × Json) :=
  let assessed := household.adults.zipIdx.filterMap fun (person, index) => do
    let adult := (arrField household.raw "adults")[index]?.getD Json.null
    let value ← assess adult (cash household index person.wages)
    return Json.mkObj [("adult", toJson (index + 1)), ("employmentBaseCents", toJson value.base),
      ("employeeCents", toJson value.worker), ("employerCents", toJson value.employer),
      ("compatibleIndependentExemption", toJson (independentExempt adult))]
  if assessed.isEmpty then [] else [("ptActivePensionEmployment", toJson assessed)]

end PtGlobal.ActivePension
