import MeGlobal.Pit

/-!
# ME 2025: Property family not reached (incomplete)

* 4400 Real-estate transfer and stamp duties (Zakon o porezu na promet nepokretnosti (3 %)): tried not read; would unlock: the act's 2025 rate articles (and the reference region's rate where regional)
* 4100 Recurrent property tax (Zakon o porezu na nepokretnosti (Podgorica)): tried not read; would unlock: the act and the reference municipality's 2025 rate (registry choice)

* **4100 Recurrent property tax (incomplete)**: Zakon o porezu na nepokretnosti (Podgorica): porez na nepokretnosti: 0,25-1 % of market value as each municipality sets; Podgorica decision not read ((PwC WWTS 2025 captures on disk))

* **4400 Real-estate transfer and stamp duties (incomplete)**: Zakon o porezu na promet nepokretnosti (3 %): porez na promet nepokretnosti: progressive 3-6 % on market value; the band limits are not in the B source and the act was not read ((PwC WWTS 2025 captures on disk))


## 4400 Porez na promet nepokretnosti
Source: Službeni list Crne Gore 28/2023; read from lexifina/montenegro-law `zakon/2023/333502` (commit 4995845c3, in force 1.1.2024).
* čl. 11 (28/2023): 3 % up to 150 000 EUR; 4 500 EUR + 5 % on the excess above 150 000; 22 000 EUR + 6 % on the excess above 500 000
* Hand check: purchase of 200 000: 4 500 + 2 500 = 7 000


National acquisition duty, 2025 and 2026: čl. 9 and 10(1), (4), statutory market assessment on an ordinary undervalued or unpriced acquisition; all consideration for public auction or bankruptcy sale. Čl. 11 tariff unchanged.

National transfer duty, both years, čl. 13(1): ‘kao osnivački ulog ili se povećava osnovni kapital, u skladu sa Zakonom o privrednim društvima’. A completed founding contribution or basic-capital increase is distinct from consideration in shares alone.

National transfer duty, čl. 6: ‘na koje se plaća porez na dodatu vrijednost’; 33/26 čl. 1–2 ‘i građevinskog zemljišta’, ‘od 1. aprila 2026. godine’. Only the whole documented supply; VAT Act čl. 4 and 72b. The purchase date is the statutory acquisition event under čl. 15.
-/

namespace MeGlobal.Property
open TaxKernel TaxKernel.Global

/-- Zakon o porezu na promet nepokretnosti čl. 11 (redakcija Sl. list CG 28/2023, od 1.1.2024) -/
def p6meTransfer : TransferDuty := { name := "Porez na promet nepokretnosti", sched := Schedule.ofList [(0, 300), (150000, 500), (500000, 600)], higherOfAssessed := true, kinds := [.home, .realEstate, .land] }

def acquisitionBases (g : CanonGlobal) : List Purchase :=
  let records := arrField g.raw "purchases"
  g.purchases.zipIdx.map fun (purchase, index) =>
    if boolField (records[index]?.getD Lean.Json.null) "mePublicAuctionOrBankruptcySale" then
      { purchase with assessed := -1 }
    else purchase

inductive CapitalTreatment where
  | ordinary | exempt | unclassified
  deriving BEq

def capitalTreatment (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json) : CapitalTreatment :=
  if g.entity != .company || !p6meTransfer.kinds.contains purchase.kind then .ordinary else
  let general := (record.getObjVal? "contributionInKind").toOption
  let event := (record.getObjVal? "mePropertyCapitalEvent").toOption
  match event with
  | none => if general.isNone || general == some (.bool false) then .ordinary else .unclassified
  | some (.str "formation") | some (.str "increase") =>
    if (general.isSome && general != some (.bool true)) || boolField record "mePublicAuctionOrBankruptcySale" then .unclassified else .exempt
  | _ => .unclassified

inductive AcquisitionTreatment where
  | ordinary | capital | vat | unresolvedCapital | unresolvedVat

def acquisitionTreatment (g : CanonGlobal) (purchase : Purchase) (record : Lean.Json) : AcquisitionTreatment :=
  let capital := capitalTreatment g purchase record
  match (record.getObjVal? "mePropertyVatSupply").toOption with
  | none => match capital with
    | .ordinary => .ordinary
    | .exempt => .capital
    | .unclassified => .unresolvedCapital
  | some supply =>
    if !p6meTransfer.kinds.contains purchase.kind then .ordinary else
    if capital != .ordinary || (record.getObjVal? "mePropertyCapitalEvent").isOk || boolField record "contributionInKind" then .unresolvedVat else
    let day := (record.getObjVal? "date").toOption.orElse fun _ =>
      if g.purchases.length == 1 then (g.raw.getObjVal? "date").toOption else none
    let date := (day.bind fun value => value.getStr?.toOption).getD ""
    if day.isSome && (!validDate date || dateYear? date != some g.year) then .unresolvedVat else
    match supply with
    | .str "firstSupplyNewBuilding" =>
      if purchase.kind == .home || purchase.kind == .realEstate then .vat else .unresolvedVat
    | .str "authorisedBuildingLand" =>
      if purchase.kind != .land then .unresolvedVat else
      if g.year == 2025 then .ordinary else
      if g.year != 2026 || day.isNone then .unresolvedVat else
      if dateKey date < 20260401 then .ordinary else .vat
    | _ => .unresolvedVat

def acquisitionCharges (g : CanonGlobal) (statute : String) : List Charge :=
  let records := arrField g.raw "purchases"
  (acquisitionBases g).zipIdx.filterMap fun (purchase, index) =>
    if !p6meTransfer.kinds.contains purchase.kind then none else
    let event := s!"purchase {index + 1}"
    match acquisitionTreatment g purchase (records[index]?.getD Lean.Json.null) with
    | .ordinary => some (charge .transactions p6meTransfer.name purchase.price (fun _ => p6meTransfer.base purchase)
        (fun _ => p6meTransfer.amount purchase) (event := event) (statute := statute))
    | .capital => some (charge .transactions p6meTransfer.name purchase.price (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 13(1): nepokretnost unosi u privredno društvo kao osnivački ulog ili se povećava osnovni kapital"))
    | .vat => some (charge .transactions p6meTransfer.name purchase.price (fun _ => 0) (fun _ => 0)
        (event := event) (statute := "Zakon o porezu na promet nepokretnosti čl. 6: ne smatra se prometom; VAT-taxed new building or, from 1 April 2026, VAT-taxed building land (Sl. list CG 33/26 čl. 1–2)"))
    | .unresolvedCapital | .unresolvedVat => none

def acquisitionNotes (g : CanonGlobal) : List String :=
  let records := arrField g.raw "purchases"
  g.purchases.zipIdx.filterMap fun (purchase, index) =>
    match acquisitionTreatment g purchase (records[index]?.getD Lean.Json.null) with
    | .unresolvedCapital =>
      some s!"4400 purchase {index + 1}: capital transaction unclassified under čl. 13(1); transfer duty not computed"
    | .unresolvedVat => some s!"4400 purchase {index + 1}: VAT supply, event date or consideration unclassified under čl. 6; transfer duty not computed"
    | _ => none

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4400 Porez na promet nepokretnosti", covers := [.transactions],
     run := fun args g prev =>
       acquisitionCharges g "Zakon o porezu na promet nepokretnosti čl. 9, 10(1), 10(4), 11: assessed market value on an undervalued acquisition; all consideration at public auction or in bankruptcy" }]

def absent : List Absent :=
  []

def notes : List String := ["ME 4400 Porez na promet nepokretnosti: law as published with amendment 28/2023 in force from 1.1.2024; next amendments 33/2026 and 132/2026 (2026): text in force all of 2025 (via lexifina/montenegro-law)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.purchases.isEmpty || g.assets.any (·.kind.isRealEstate) then ["4100 Recurrent property tax: not modelled (incomplete: not read)"] else [])
  ++ (if !g.purchases.isEmpty then ["4400 other personal, capital and gratuitous reliefs under čl. 12–14 not fully modelled"] else [])
  ++ acquisitionNotes g

#guard p6meTransfer.amount { kind := .home, price := 200000 } == 7000
#guard p6meTransfer.amount { kind := .home, price := 2000000 } == 112000
#guard p6meTransfer.amount { kind := .vehicle, price := 100000 } == 0

end MeGlobal.Property
