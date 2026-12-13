import WsTax.Legacy
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace WsGlobal
open TaxKernel TaxKernel.Global Lean

/-- The 1.x model, unchanged (`ofCountry`). -/
def base : GlobalModel := GlobalModel.ofCountry WsTax.country

/-- The 1.x income tax (income tax + surtaxes + local income tax) of a household: for stacking (`stackedTax`). -/
def pitOf (args : List String) (c : HouseholdLine) : Int := jsonIncomeTax (base.pit args c)

private def unrepresentedBusiness (adult : Json) : Bool :=
  let field := fun key => (adult.getObjVal? key).toOption
  let number := fun (value : Option Json) => value.bind fun item => item.getNum?.toOption.map numToInt
  let revenue := field "businessRevenue"
  let costs := field "businessCosts"
  let active := fun (value : Option Json) => value.any fun item => item != Json.null && number value != some 0
  if !(active revenue || active costs) then false else
  match number revenue, number costs with
  | some gross, some allowed => gross < 0 || allowed < 0 || gross - allowed != TaxKernel.K.«selfEmployment».int adult
  | _, _ => true

def businessAssessmentNotes (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  (if (TaxKernel.K.«adults».arr g.household.raw).any unrepresentedBusiness then
    ["1100 Business accounts are not reconciled to the reported net profit; tax and resources may be incomplete (Income Tax Act 2012 ss 13-15, 18, 47; grade C)"] else []) ++
  (if g.incomes.any (fun item => item.kind == .selfEmployment && item.amount != 0) then
    ["1100 Tax on additional business income records is not assessed (Income Tax Act 2012 ss 13-15, 18, 47; grade C)"] else [])

end WsGlobal
