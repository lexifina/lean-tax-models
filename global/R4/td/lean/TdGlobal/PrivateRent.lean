import TdTax.Basic
import TdGlobal.EventYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.PrivateRent
open Lean TaxKernel TaxKernel.Global

private def netRent (year : Nat) (g : CanonGlobal) (household : HouseholdLine) : Except String (Option Int) := do
  if g.entity != .household then return none
  let rents := (TaxKernel.K.«incomes».arr g.raw).toList.filter (fun row => TaxKernel.K.«kind».str row == "rent")
  if !rents.any (fun row => TaxKernel.K.«basis».str row == "gross" && TaxKernel.K.«propertyUse».str row == "private") then return none
  if household.rentalIncome != 0 then throw "revenu net foncier déjà déclaré ; les recettes détaillées ne sont pas ajoutées."
  let [adult] := (TaxKernel.K.«adults».arr household.raw).toList | throw "bénéficiaire individuel non identifié de manière univoque."
  unless TdTax.ordinaryResident adult && TdTax.ordinaryResident household.raw do throw "résidence ordinaire au Tchad non établie."
  let mut gross := 0
  for row in rents do
    let field := fun key => (row.getObjVal? key).toOption
    let agrees := fun key value => (field key).all (· == value)
    unless TaxKernel.K.«basis».str row == "gross" && TaxKernel.K.«propertyUse».str row == "private" &&
      field "furnished" == some (.bool false) && field "actualExpensesClaimed" == some (.bool false) &&
      TaxKernel.K.«sourceCountry».str row == "TD" && agrees "foreign" (.bool false) && agrees "person" (toJson 0) &&
      EventYear.ofRow year row == some year && agrees "year" (toJson year) do throw "nature, bénéficiaire, exercice ou source du loyer non établi."
    unless agrees "propertyType" (.str "dwelling") && agrees "sub" (.str "unfurnishedDwelling") &&
      agrees "collected" (.bool true) && ["ownerOccupied", "freeUse", "publicOwner", "includedInBusinessProfit"].all (fun key => agrees key (.bool false)) &&
      ["actualExpenses", "tenantPaidOwnerExpenses", "ownerPaidTenantExpenses"].all (fun key => agrees key (toJson 0)) do
      throw "jouissance réservée ou gratuite, recettes spéciales, rattachement professionnel ou charges particulières."
    let some received := (field "amount").bind (·.getNat?.toOption) | throw "montant brut encaissé non établi."
    gross := gross + received
  -- CGI arts. 12–14 II : charges forfaitaires de 30 % du revenu brut encaissé, avant l’IRPP annuel.
  return some (Int.ofNat (gross * 70 / 100))

def attach (year : Nat) (model : GlobalModel) : GlobalModel :=
  { model with
    route := fun g =>
      let household := model.route g
      match netRent year g household with
      | .ok (some net) => { household with rentalIncome := net }
      | _ => household
    unsupported := fun args g =>
      let original := model.unsupported args g
      match netRent year g (model.route g) with
      | .error why => original ++ ["CGI arts. 10–14 : " ++ why]
      | .ok (some _) => original ++ ["CGI arts. 10–14 et 1 : loyers privés bruts encaissés, charges forfaitaires de 30 %, IRPP annuel avant précompte. CGI art. 119 (LF 2026 art. 15) : aucun précompte imputé en l’absence de versement établi."]
      | .ok none => original }

end TdGlobal.PrivateRent
