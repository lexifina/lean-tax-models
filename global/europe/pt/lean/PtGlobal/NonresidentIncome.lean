import TaxKernel.Canon
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace PtGlobal.NonresidentIncome
open Lean TaxKernel

def residenceFlags (adult : Json) : List Bool :=
  ["taxResident", "resident"].filterMap fun key => (adult.getObjValAs? Bool key).toOption

def isNonresident (adult : Json) : Bool :=
  let flags := residenceFlags adult
  flags.contains false && !flags.contains true  -- CIRS art. 71.º(4): “por não residentes”.

def residenceNotes (household : HouseholdLine) : List String :=
  if (household.year == 2025 || household.year == 2026) && (TaxKernel.K.«adults».arr household.raw).any (fun adult =>
      let flags := residenceFlags adult
      flags.contains true && flags.contains false) then
    ["Conflicting resident and taxResident inputs: the ordinary IRS calculation is provisional; nonresident withholding requires consistent residence facts."]
  else []

def quarter (cents : Int) : Int := (max 0 cents + 2) / 4  -- CIRS art. 71.º(4)(a),(c): “taxa liberatória de 25 %”.

def serviceBase (adult : Json) : Int :=
  if isNonresident adult && (adult.getObjValAs? String "businessSourceCountry").toOption == some "PT" &&
      ["services", "profession"].contains ((adult.getObjValAs? String "businessActivity").toOption.getD "") &&
      (adult.getObjValAs? Bool "businessHasPermanentEstablishment").toOption == some false &&
      TaxKernel.K.«businessPayersRequiredToWithhold».int adult > 0 && !TaxKernel.K.«businessTreatyRelief».bool adult then
    max 0 (TaxKernel.K.«businessRevenue».int adult)  -- CIRS arts. 18.º(1)(f), 71.º(4)(a),(8), 101.º(1): “incidem sobre os rendimentos ilíquidos”.
  else 0

def domestic (adult : Json) (field : String) : Bool :=
  ((adult.getObjValAs? String field).toOption.getD "PT").toUpper == "PT"  -- CIRS art. 71.º(4): “rendimentos obtidos em território português”.

private def monthlyOrdinaryTax (year : Nat) (household adult : Json) (annualCents : Int)
    (regionField paymentsField : String) : Option Int := do
  let region := ((adult.getObjValAs? String regionField).toOption.orElse fun _ =>
    (household.getObjValAs? String "region").toOption).getD "mainland"
  guard (["mainland", "continental", "continente", "portugal continental", "pt-mainland"].contains region.toLower)
  let limit ← match year with
    | 2025 => some (87000 : Int)  -- DL 112/2024 arts. 2.º–3.º: “€ 870,00”, no continente.
    | 2026 => some 92000  -- DL 139/2025 arts. 2.º–3.º: “€ 920,00”, no continente.
    | _ => none
  let payments ← (adult.getObjValAs? (List Int) paymentsField).toOption
  guard (payments.length == 12 && payments.all (fun payment => payment ≥ 0) && payments.sum == annualCents)
  return (payments.map fun payment => quarter (payment - limit)).sum  -- CIRS art. 71.º(5): “à parte que exceda esse valor”.

def monthlyWageTax (year : Nat) (household adult : Json) (annualCents : Int) : Option Int := do
  guard (TaxKernel.K.«pt_singlePortugueseWagePayer».bool adult && TaxKernel.K.«pt_wageWrittenDeclaration».bool adult)  -- CIRS art. 71.º(5)–(6).
  guard (TaxKernel.K.«pt_overtimeWageCents».int adult == 0)  -- CIRS art. 71.º(7).
  monthlyOrdinaryTax year household adult annualCents "pt_wageRegion" "pt_monthlyOrdinaryWageCents"

def serviceTax (year : Nat) (household adult : Json) : Option Int := do
  let gross := 100 * serviceBase adult
  if gross == 0 || TaxKernel.K.«businessPayersRequiredToWithhold».int adult != 1 then return quarter gross
  if !TaxKernel.K.«pt_serviceWrittenDeclaration».bool adult then return quarter gross  -- CIRS 71.º(4)(a),(6),(8): “à taxa liberatória de 25 %”; “através de declaração escrita”.
  if (adult.getObjValAs? Bool "pt_servicePaidMonthly").toOption == some false then
    guard ((adult.getObjVal? TaxKernel.K.«pt_monthlyOrdinaryServiceCents».name).isOk == false)
    return quarter gross  -- CIRS 71.º(5): “mensalmente pagos ou colocados à disposição”.
  guard ((adult.getObjValAs? String "pt_serviceRegion").isOk || (household.getObjValAs? String "region").isOk)
  guard (TaxKernel.K.«pt_overtimeServiceCents».int adult == 0 && TaxKernel.K.«wages».int adult == 0)  -- CIRS 71.º(5)–(7): ordinary service stream only.
  monthlyOrdinaryTax year household adult gross "pt_serviceRegion" "pt_monthlyOrdinaryServiceCents"

def serviceIncomplete (household : HouseholdLine) : Bool :=
  (household.year == 2025 || household.year == 2026) && (TaxKernel.K.«adults».arr household.raw).any fun adult =>
    (serviceTax household.year household.raw adult).isNone

def serviceNotes (household : HouseholdLine) : List String :=
  if serviceIncomplete household then ["CIRS 71(5)–(7): claimed sole-payer service withholding is unpriced. Establish mainland location and ordinary monthly payments, with twelve nonnegative cent amounts summing to gross receipts. Conflicting frequency, mixed wages and overtime require separate assessment. PIT includes known components only."] else []

def pensionTax (gross allowance : Int) : Int := quarter (gross - allowance)  -- CIRS arts. 71.º(8), 53.º(1)–(2), 25.º(1)(a): “8,54 vezes o valor do IAS”.

end PtGlobal.NonresidentIncome
