import TaxKernel.Canon

namespace PtGlobal.NonresidentIncome
open Lean TaxKernel

def residenceFlags (adult : Json) : List Bool :=
  ["taxResident", "resident"].filterMap fun key => (adult.getObjValAs? Bool key).toOption

def isNonresident (adult : Json) : Bool :=
  let flags := residenceFlags adult
  flags.contains false && !flags.contains true  -- CIRS art. 71.º(4): “por não residentes”.

def residenceNotes (household : Canon) : List String :=
  if (household.year == 2025 || household.year == 2026) && (arrField household.raw "adults").any (fun adult =>
      let flags := residenceFlags adult
      flags.contains true && flags.contains false) then
    ["Conflicting resident and taxResident inputs: the ordinary IRS calculation is provisional; nonresident withholding requires consistent residence facts."]
  else []

def quarter (cents : Int) : Int := (max 0 cents + 2) / 4  -- CIRS art. 71.º(4)(a),(c): “taxa liberatória de 25 %”.

def serviceBase (adult : Json) : Int :=
  if isNonresident adult && (adult.getObjValAs? String "businessSourceCountry").toOption == some "PT" &&
      ["services", "profession"].contains ((adult.getObjValAs? String "businessActivity").toOption.getD "") &&
      (adult.getObjValAs? Bool "businessHasPermanentEstablishment").toOption == some false &&
      intField adult "businessPayersRequiredToWithhold" > 1 && !boolField adult "businessTreatyRelief" then
    max 0 (intField adult "businessRevenue")  -- CIRS arts. 18.º(1)(f), 71.º(4)(a),(8), 101.º(1): “incidem sobre os rendimentos ilíquidos”.
  else 0

def domestic (adult : Json) (field : String) : Bool :=
  ((adult.getObjValAs? String field).toOption.getD "PT").toUpper == "PT"  -- CIRS art. 71.º(4): “rendimentos obtidos em território português”.

def monthlyWageTax (year : Nat) (household adult : Json) (annualCents : Int) : Option Int := do
  guard (boolField adult "pt_singlePortugueseWagePayer" && boolField adult "pt_wageWrittenDeclaration")  -- CIRS art. 71.º(5)–(6): “uma única entidade”; “declaração escrita”.
  let region := ((adult.getObjValAs? String "pt_wageRegion").toOption.orElse fun _ =>
    (household.getObjValAs? String "region").toOption).getD "mainland"
  guard (["mainland", "continental", "continente", "portugal continental", "pt-mainland"].contains region.toLower)
  let limit ← match year with
    | 2025 => some (87000 : Int)  -- DL 112/2024 arts. 2.º–3.º: “€ 870,00”, no continente.
    | 2026 => some 92000  -- DL 139/2025 arts. 2.º–3.º: “€ 920,00”, no continente.
    | _ => none
  let payments ← (adult.getObjValAs? (List Int) "pt_monthlyOrdinaryWageCents").toOption
  guard (payments.length == 12 && payments.all (fun payment => payment ≥ 0) && payments.sum == annualCents)
  guard (intField adult "pt_overtimeWageCents" == 0)  -- CIRS art. 71.º(7): separate overtime calculation is not part of ordinary monthly payments.
  return (payments.map fun payment => quarter (payment - limit)).sum  -- CIRS art. 71.º(5): “à parte que exceda esse valor”.

def pensionTax (gross allowance : Int) : Int := quarter (gross - allowance)  -- CIRS arts. 71.º(8), 53.º(1)–(2), 25.º(1)(a): “8,54 vezes o valor do IAS”.

end PtGlobal.NonresidentIncome
