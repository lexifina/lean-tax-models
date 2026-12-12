import TdTax.Basic
import TdGlobal.EventYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.IndividualRetail
open Lean TaxKernel TaxKernel.Global

private def assess (year : Nat) (g : CanonGlobal) : List Charge × List String := Id.run do
  if g.entity != .household then return ([], [])
  let business := (TaxKernel.K.«incomes».arr g.raw).toList.filter (fun row => TaxKernel.K.«kind».str row == "business")
  if !business.any (fun row => TaxKernel.K.«basis».str row == "annualDeclaredTurnoverExclTax" && TaxKernel.K.«activity».str row == "retail") then return ([], [])
  let note := fun (why : String) => ([], ["CGI arts. 31–33 : IGL non liquidé : " ++ why])
  let [row] := business | return note "ventilation du chiffre d’affaires annuel par exploitant non établie."
  let [adult] := (TaxKernel.K.«adults».arr g.household.raw).toList | return note "exploitant individuel non identifié de manière univoque."
  let field := fun key => (row.getObjVal? key).toOption
  if !TdTax.ordinaryResident adult || !TdTax.ordinaryResident g.household.raw ||
      !(field "person").all (fun val => val.getNat?.toOption == some 0) ||
      TaxKernel.K.«sourceCountry».str row != "TD" || !(field "foreign").all (· == .bool false) ||
      !(field "export").all (· == .bool false) then return note "champ du commerce intérieur d’une personne physique résidente non établi."
  if EventYear.ofRow year row != some year || !(field "year").all (fun val => val.getNat?.toOption == some year) ||
      !(field "filingStatus").all (· == .str "onTime") || !(field "specialStatus").all (· == .bool false) ||
      !(field "regimeElection").all (· == .str "none") then return note "exercice, déclaration ordinaire dans les délais ou régime non établi."
  let some turnover := (field "amount").bind (·.getNat?.toOption) | return note "chiffre d’affaires annuel déclaré hors taxe manquant ou négatif."
  -- CGI art. 31 et art. 33 I, 1°–2° : 5 % du chiffre d’affaires déclaré des catégories A et B.
  if turnover < 20000000 then return note "catégories inférieures : barème par zone et activité non liquidé ici."
  if turnover >= 50000000 then return note "hors du régime IGL ; les impositions du régime ordinaire restent distinctes."
  let band := if turnover < 30000000 then "B" else "A"
  return ([charge .pit ("Impôt général libératoire — commerce de détail, catégorie " ++ band) turnover id (fun amount => amount * 5 / 100)
    (event := "chiffre d’affaires annuel déclaré hors taxe")
    (statute := "CGI art. 31 et art. 33 I, 1°–2° : exploitant individuel, déclaration dans les délais, 5 % du chiffre d’affaires déclaré. CGI art. 229 IV, LF 2026 art. 30 : seuil inférieur à 50 millions FCFA hors taxe.")], [])

def attach (year : Nat) (model : GlobalModel) : GlobalModel :=
  let family : Family := { name := "IGL sur le chiffre d’affaires déclaré du commerçant individuel", covers := [], run := fun _ g _ => (assess year g).1 }
  { model with families := model.families ++ [family], unsupported := fun args g => model.unsupported args g ++ (assess year g).2 }

end TdGlobal.IndividualRetail
