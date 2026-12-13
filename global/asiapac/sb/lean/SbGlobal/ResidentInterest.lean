import SbGlobal.Y3Income5
import TaxKernel.Keys
import TaxKernel.KeyRead
import SbGlobal.FamilyIds

namespace SbGlobal.ResidentInterest
open TaxKernel TaxKernel.Global Lean

private def exemptionStatute (facts : Json) : Option String :=
  match TaxKernel.K.«sbInterestExemption».str facts with
  | "npfMemberCredit" => some "Income Tax Act (Cap. 123) ss. 16 (1), 36B (2)(a), Third Schedule para. 28(2): interest credited to a Solomon Islands National Provident Fund member's account"
  | "centralBankDevelopmentBond" => some "Income Tax Act (Cap. 123) ss. 16 (1), 36B (2)(a), Third Schedule para. 29: interest on Central Bank of Solomon Islands development bonds"
  | _ => none

private def exemptRows (g : CanonGlobal) : List (Nat × Except String Charge) :=
  if g.entity == .company then [] else
  let facts := TaxKernel.K.«incomes».arr g.raw
  g.incomes.zipIdx.filterMap fun (payment, index) => do
    if payment.kind != .interest then none else
    let item := (facts[index]?).getD Json.null
    let statute ← exemptionStatute item
    let event := s!"income {index + 1}"
    let domestic := match item.getObjVal? TaxKernel.K.«foreign».name with
      | .ok (.bool isForeign) => !isForeign
      | .ok _ => false
      | .error _ => true
    let statedForeignPayer := (item.getObjVal? TaxKernel.K.«payerResident».name).toOption == some (Json.bool false)
    let exactAmount := ((item.getObjVal? TaxKernel.K.«amount».name).bind Json.getInt?).toOption == some payment.amount
    let outcome := if domestic && !statedForeignPayer && exactAmount && payment.amount >= 0 then
      Except.ok (charge .pit "Exempt resident interest withholding" payment.amount (fun _ => 0) (fun _ => 0)
        (event := event) (statute := statute))
      else Except.error s!"{event}: classified exempt SB interest needs domestic source and a nonnegative whole-SBD amount (grade C)"
    some (index, outcome)

private def exemptFamily (family : Family) : Family :=
  let run := fun args g previous =>
    let exemptions := exemptRows g
    let ordinary :=
      if exemptions.isEmpty then g else
        { g with incomes := (g.incomes.zipIdx.filter fun (_, index) => !(exemptions.any (·.1 == index))).map Prod.fst }
    family.run args ordinary previous ++ exemptions.filterMap (fun (_, outcome) => outcome.toOption)
  { family with run := run }

def withExemptInterest (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map fun family =>
      if (family.id == some SbGlobal.FamilyIds.fam1100WithholdingOnResidentDividendsAnd) then exemptFamily family else family
    unsupported := fun args g => model.unsupported args g ++ (exemptRows g).filterMap (fun (_, outcome) =>
      match outcome with | .error reason => some reason | .ok _ => none) }

end SbGlobal.ResidentInterest
