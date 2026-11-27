import MhGlobal.Pit
import MhGlobal.Y2026.Pit.Basic
import TaxKernel.Global2.MultiYear

namespace MhGlobal.WageStatus
open Lean TaxKernel TaxKernel.Global

def personalStatus (record : Json) : Option Bool :=
  (record.getObjVal? "mhUSContractor").toOption.bind (fun value => value.getBool?.toOption)

def taxFor (later : Bool) (household : Canon) (worker : Adult) (qualifies : Bool) : Int :=
  if later then
    (MhTax26.person ((household.str? "mhExemption2026").getD "bandsOnGross") qualifies true worker).tax
  else
    (MhTax.person ((household.str? "mhReading").getD "certification") qualifies true worker).tax

def wageLine (model : GlobalModel) (args : List String) (household : Canon) : Json :=
  let previous := model.pit args household
  let common := (household.bool? "mhUSContractor").getD false
  let later := model.year == "2026"
  let workers := household.adults.zip (arrField household.raw "adults").toList
  let difference := workers.foldl (fun total (worker, record) =>
    match personalStatus record with
    | some qualifies => if qualifies != common then
        total + taxFor later household worker qualifies - taxFor later household worker common else total
    | none => total) 0
  if difference == 0 then previous else
    let detail := (previous.getObjValD "detail").setObjVal! "wagePersonnelStatus"
      (.str "48 MIRC ch. 1 §§102(k)–(l), 103(1)–(3): individual personnel status applies only to that wages; separate treaty relief is not inferred.")
    (previous.setObjVal! "incomeTax" (toJson (intField previous "incomeTax" + difference))).setObjVal! "detail" detail

def wrap (model : GlobalModel) : GlobalModel := { model with pit := wageLine model }

def dated (models : DatedModel) : DatedModel := { base := wrap models.base, years := models.years.map wrap }

end MhGlobal.WageStatus
