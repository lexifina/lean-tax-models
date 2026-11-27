import TdGlobal.InvoiceScope

namespace TdGlobal.Publications
open Lean TaxKernel TaxKernel.Global

private def tariff (row : Json) : String :=
  let code := match (row.getObjVal? "hs").toOption.bind (·.getNat?.toOption) with
    | some digits => toString digits
    | none => strField row "hs"
  (hsNormalize code).getD ""

def relevant (good : Good) (row : Json) : Bool :=
  let code := tariff row
  good == .newspapers || good == .books || code.startsWith "4902" || code.startsWith "49019100"

def classify (year : Nat) (good : Good) (row : Json) (importDefault := false) : Option Good := do
  if (EventYear.ofRow year row).isNone then none else
    let code := tariff row
    let hasCode := (row.getObjVal? "hs").isOk
    let kind := strField row "publicationKind" "unspecified"
    if (row.getObjVal? "publicationKind").isOk && !(row.getObjVal? "publicationKind" >>= Json.getStr?).isOk then none else
      if kind == "advertisingSpace" then
        let imported ← match row.getObjVal? "imported" with
          | .error _ => some importDefault
          | .ok value => value.getBool?.toOption
        let format ← match row.getObjVal? "publicationFormat" with
          | .error _ => some "print"
          | .ok value => value.getStr?.toOption
        if hasCode || imported || format != "print" || ![Good.newspapers, .other].contains good then none else some .other
      else if strField row "publicationFormat" "print" != "print" || ((row.getObjVal? "publicationFormat").isOk && !(row.getObjVal? "publicationFormat" >>= Json.getStr?).isOk) then none else
        if good == .newspapers || (good == .other && code.startsWith "4902") then
          if (!hasCode || code.startsWith "4902") && ["unspecified", "newspaper", "periodical"].contains kind then some .newspapers else none
        else if good == .books || (good == .other && code.startsWith "49019100") then
          if kind == "schoolBook" && code.startsWith "49019100" then some .newspapers
          else if kind == "generalBook" && (!hasCode || (code.startsWith "4901" && !code.startsWith "49019100" && code.length ≥ 6 && !"49019100".startsWith code)) then some .other else none
        else none

end TdGlobal.Publications
