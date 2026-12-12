import TdGlobal.EventYear
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.ProduceEntry
open Lean TaxKernel TaxKernel.Global

private def products (code : String) : Option (List String × Bool) :=
  let starts := fun (text : String) => code.startsWith text
  if starts "04072100" then some (["freshEgg", "freshEggs"], true)
  else if starts "08045000" then some (["guava", "mango", "mangosteen"], true)
  else if starts "08072000" then some (["papaya"], true)
  else if starts "0803" then
    if starts "080310" then some (["plantain"], false)
    else if starts "080390" || code == "0803" then some (["banana"], starts "080390") else none
  else if starts "080510" then some (["orange"], true)
  else if starts "080521" then some (["mandarin", "tangerine", "satsuma"], true)
  else if starts "080522" then some (["clementine"], true)
  else if starts "080540" then some (["grapefruit"], false)
  else if starts "080550" then some (["lemon"], false)
  else if code == "0805" then some (["orange", "mandarin", "clementine", "grapefruit", "lemon"], false)
  else if starts "080810" then some (["apple"], true)
  else if starts "080830" then some (["pear"], true)
  else if code == "0808" then some (["apple", "pear"], false)
  else if starts "100111" || starts "100119" then some (["wheat", "durumWheat"], true)
  else if code == "1001" || starts "100191" || starts "100199" then some (["wheat"], false)
  else none

def note (year : Nat) (row : Json) (event : String) : Option String := do
  let code ← hsNormalize (TaxKernel.K.«hs».str row)
  guard (["04072100", "08045000", "08072000", "0803", "0805", "0808", "1001"].any (fun heading => code.startsWith heading))
  let imported := (row.getObjVal? TaxKernel.K.«imported».name).toOption
  let procedure := TaxKernel.K.«customsProcedure».str row
  guard (procedure == "cemacIntroduction" || (imported == some (.bool true) && (row.getObjVal? TaxKernel.K.«customsValue».name).isOk))
  guard ((row.getObjVal? TaxKernel.K.«export».name).toOption.all (· == .bool false) && imported.all (· == .bool true))
  guard (!(row.getObjVal? TaxKernel.K.«destinationCountry».name).isOk || (TaxKernel.K.«destinationCountry».str row).toUpper == "TD")
  guard (EventYear.ofRow year row == some 2026)
  let origin := (TaxKernel.K.«origin».str row).toUpper
  let regional := ["CM", "CF", "CG", "GA", "GQ"].contains origin
  guard (regional || (origin == "" && procedure == "cemacIntroduction"))
  let msg := fun (reason : String) => s!"5123 {event}, HS {code}: {reason} (grade C)."
  if !regional then return msg "LF 2026 art. 65: CEMAC dispatch is not proof of the product’s customs origin; duty not determined"
  if !["", "cemacIntroduction", "releaseForConsumption"].contains procedure then return msg "LF 2026 art. 65: ordinary introduction of regional produce not established for this procedure"
  let some (names, distinct) := products code | return msg "LF 2026 art. 65: this finer classification is not established as one of the named products; no duty determined"
  let item := TaxKernel.K.«sub».str row
  let good := TaxKernel.K.«good».str row
  if !["", "food", "other"].contains good || ((row.getObjVal? TaxKernel.K.«good».name).isOk && (row.getObjVal? TaxKernel.K.«good».name).toOption.bind (·.getStr?.toOption) == none) || (if (row.getObjVal? TaxKernel.K.«sub».name).isOk then !names.contains item else !distinct) || code.startsWith "080310" then
    return msg "LF 2026 art. 65: tariff heading and product description do not establish the particular local produce named in the table"
  if (row.getObjVal? TaxKernel.K.«processed».name).toOption.any (· != .bool false) || ((row.getObjVal? TaxKernel.K.«productionCountry».name).isOk && (TaxKernel.K.«productionCountry».str row).toUpper != origin) then
    return msg "LF 2026 art. 65: processing or production origin inconsistent with the declared regional produce"
  if (row.getObjVal? TaxKernel.K.«customsExempt».name).toOption.any (· != .bool false) || (row.getObjVal? TaxKernel.K.«customsPreference».name).isOk || (row.getObjVal? TaxKernel.K.«customsTreatment».name).isOk then
    return msg "LF 2026 art. 65: separate customs treatment asserted or unresolved; no final charge determined"
  return msg "LF 2026 art. 65 lists a national 5% duty on specified CEMAC produce. UEAC Convention arts. 14(a), 22: regional authorization and applicable base not established; no amount booked, not a zero-rate determination"

end TdGlobal.ProduceEntry
