import TdGlobal.EventYear
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace TdGlobal.MedicalGoods
open Lean TaxKernel TaxKernel.Global

private def tariff (row : Json) : String :=
  let value := (row.getObjVal? TaxKernel.K.«hs».name).toOption
  let text := (value.bind (·.getStr?.toOption)).getD ((value.bind (·.getNat?.toOption)).map toString |>.getD "")
  (hsNormalize text).getD ""

private def entries : List (String × List String) :=
  [("29379100", ["insulin", "insulinSalt"]), ("2941", ["antibiotic", "antibioticSubstance"]),
   ("84192000", ["medicalLaboratorySterilizer", "surgicalLaboratorySterilizer"]),
   ("8713", ["wheelchair", "manualWheelchair", "poweredWheelchair", "invalidCarriage"]),
   ("87142000", ["wheelchairPart", "invalidCarriagePart"])]

def relevant (row : Json) : Bool :=
  let code := tariff row
  code.startsWith "293712" || entries.any fun (heading, names) => code.startsWith (heading.take 6).toString || names.contains (TaxKernel.K.«sub».str row)

private def supports (heading code : String) : Bool :=
  if code == heading then true else
    let subheads := if heading == "2941" then ["294110", "294120", "294130", "294140", "294150", "294190"]
      else if heading == "8713" then ["871310", "871390"] else []
    subheads.any fun subhead => code == subhead || code == subhead ++ "00"

def classify (year : Nat) (good : Good) (row : Json) : Option Good := do
  let _ ← EventYear.ofRow year row
  let val := fun key => (row.getObjVal? key).toOption
  let text := fun key => strField row key
  guard ([Good.other, .health].contains good && (val "good").all (fun item => item == .str "other" || item == .str "health"))
  guard ((val "export").all (· == .bool false) && (val "imported").all (fun item => item.getBool?.isOk))
  guard (["destinationCountry", "supplyCountry", "saleCountry"].all (fun key => (val key).isNone || (text key).toUpper == "TD"))
  guard ((val "serviceKind").isNone && (val "customsProcedure").all (fun item => ["releaseForConsumption", "externalReleaseForConsumption", "mfnReleaseForConsumption", "cemacIntroduction"].contains (item.getStr?.toOption.getD "")))
  let code := tariff row
  let some (heading, names) := entries.find? (fun (key, _) => supports key code) | none
  if ["84192000", "87142000", "29379100"].contains heading then guard (names.contains (text "sub"))
  if heading == "29379100" then guard ((val "nomenclature").isNone || text "nomenclature" == "TD-CGI-230")
  guard ((val "sub").isNone || names.contains (text "sub"))
  guard (!(code.startsWith "871310" && text "sub" == "poweredWheelchair") && !(code.startsWith "871390" && text "sub" == "manualWheelchair"))
  return .health

end TdGlobal.MedicalGoods
