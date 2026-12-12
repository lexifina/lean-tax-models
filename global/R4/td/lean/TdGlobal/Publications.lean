import TdGlobal.InvoiceScope
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.Publications
open Lean TaxKernel TaxKernel.Global

private def tariff (row : Json) : String :=
  let code := match (row.getObjVal? TaxKernel.K.«hs».name).toOption.bind (·.getNat?.toOption) with
    | some digits => toString digits
    | none => TaxKernel.K.«hs».str row
  (hsNormalize code).getD ""

def relevant (good : Good) (row : Json) : Bool :=
  let code := tariff row
  good == .newspapers || good == .books || code.startsWith "4902" || code.startsWith "49019100"

def classify (year : Nat) (good : Good) (row : Json) (importDefault := false) : Option Good := do
  if (EventYear.ofRow year row).isNone then none else
    let code := tariff row
    let hasCode := (row.getObjVal? TaxKernel.K.«hs».name).isOk
    let kind := TaxKernel.K.«publicationKind».str row "unspecified"
    if (row.getObjVal? TaxKernel.K.«publicationKind».name).isOk && !(row.getObjVal? TaxKernel.K.«publicationKind».name >>= Json.getStr?).isOk then none else
      if kind == "advertisingSpace" then
        let imported ← match row.getObjVal? TaxKernel.K.«imported».name with
          | .error _ => some importDefault
          | .ok value => value.getBool?.toOption
        let format ← match row.getObjVal? TaxKernel.K.«publicationFormat».name with
          | .error _ => some "print"
          | .ok value => value.getStr?.toOption
        if hasCode || imported || format != "print" || ![Good.newspapers, .other].contains good then none else some .other
      else if TaxKernel.K.«publicationFormat».str row "print" != "print" || ((row.getObjVal? TaxKernel.K.«publicationFormat».name).isOk && !(row.getObjVal? TaxKernel.K.«publicationFormat».name >>= Json.getStr?).isOk) then none else
        if good == .newspapers || (good == .other && code.startsWith "4902") then
          if (!hasCode || code.startsWith "4902") && ["unspecified", "newspaper", "periodical"].contains kind then some .newspapers else none
        else if good == .books || (good == .other && code.startsWith "49019100") then
          if kind == "schoolBook" && code.startsWith "49019100" then some .newspapers
          else if kind == "generalBook" && (!hasCode || (code.startsWith "4901" && !code.startsWith "49019100" && code.length ≥ 6 && !"49019100".startsWith code)) then some .other else none
        else none

end TdGlobal.Publications
