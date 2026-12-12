import TdGlobal.OutboundDividend
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.ExportScope
open Lean TaxKernel TaxKernel.Global

private def tariff (row : Json) : String :=
  let value := (row.getObjVal? TaxKernel.K.«hs».name).toOption
  let text := (value.bind (·.getStr?.toOption)).getD ((value.bind (·.getNat?.toOption)).map toString |>.getD "")
  (hsNormalize text).getD ""

private def note (year : Nat) (row : Json) (index : Nat) : Option String := do
  let procedure := TaxKernel.K.«customsProcedure».str row
  let direction := (row.getObjVal? TaxKernel.K.«export».name).toOption
  let state := (TaxKernel.K.«destinationCountry».str row).toUpper
  let item := TaxKernel.K.«sub».str row
  let code := tariff row
  let namedGoat := ["rawGoatSkin", "rawKidSkin"].contains item
  let animal := code.startsWith "4101" || code.startsWith "4102"
  let plant := ["120241", "120242", "120740", "1301"].any fun key => code.startsWith key
  guard (animal || plant || namedGoat)
  guard (direction == some (.bool true) || ["permanentExport", "reExport", "temporaryExport"].contains procedure)
  let annual := EventYear.ofRow year row
  guard (annual != some 2025)
  guard (annual.isSome || year == 2026)
  let msg := fun text => s!"LF 2026 art. 63, company sale {index + 1}: {text}"
  if annual.isNone then return msg "date of export outside the verified year or malformed; no export duty determined."
  if (direction.isSome && direction != some (.bool true)) || (row.getObjVal? TaxKernel.K.«imported».name).toOption.any (· != .bool false) || state == "TD" then
    return msg "export direction inconsistent; no export duty determined."
  if !["", "permanentExport"].contains procedure then return msg "ordinary definitive export not established for this customs procedure."
  if !OutboundDividend.foreignState state then return msg "foreign destination not established; export duty not determined."
  if ["CF", "CG", "CM", "GA", "GQ"].contains state then return msg "intra-CEMAC movement: reconcile UEAC Convention art. 14(a) before determining export duty."
  if (row.getObjVal? TaxKernel.K.«processed».name).toOption.any (· != .bool false) then return msg "the national table is limited to unprocessed products; processing and tariff classification must be reconciled."
  if namedGoat then return msg "the national table names goat skins under 41.02; international heading 41.02 covers sheep or lambs. Classification and ministerial valuation unresolved."
  return msg "possible duty on a listed unprocessed product; the taxable value is determined by ministerial order. No amount assessed from the sale price or an unverified customs value."

private def notices (g : CanonGlobal) : List String := Id.run do
  if g.entity != .company then return []
  let year := ((lineDate? g).bind dateYear?).getD g.year
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null
  return (TaxKernel.K.«sales».arr company).toList.zipIdx.filterMap fun (row, index) => note year row index

def attach (model : GlobalModel) : GlobalModel :=
  { model with unsupported := fun args g => model.unsupported args g ++ notices g }

end TdGlobal.ExportScope
