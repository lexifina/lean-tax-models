import ByGlobal.Pit

/-!
# BY 2025: Налог на добавленную стоимость (5111); excises not modelled

Source: Налоговый кодекс Республики Беларусь, Особенная часть (НК 2009 № 71-З), pravo.by (official) as captured by copy of 2025-06-14 (from the 1.x model's law folder).
* ст. 122 п. 2: "Ставка налога на добавленную стоимость в размере десять (10) процентов устанавливается при: ... 2.2. ввозе ... и (или) реализации продовольственных товаров и товаров для детей" (by the list of the Council of Ministers)
* п. 3: "в размере двадцать (20) процентов"; п. 4: "двадцать пять (25) процентов" (telecommunication services)
-/

namespace ByGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Налог на добавленную стоимость", standard := 2000, reduced := 1000, threshold := 0,
    classOf := fun gd => match gd with
      | .food => .reduced
      | _ => .standard }

def vatStatute : String := "Налоговый кодекс (Особенная часть) ст. 122 п. 2 (10 %), п. 3 (20 %), п. 4 (25 %)"

/-- BelarusTaxCode112/118.1.2-3,6,13,28,40/118.3/122.2-4,8-9;heldPravo14June2025;qualifieddomesticcategories-and-established20percentoptions. Official text archived14June2025; currentURL403.
https://pravo.by/document/?guid=3871&p0=Hk0900071 -/
def byDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0 && date == "2025-06-14"
  | _ => false

def byLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := strField line "date"
  if date == "" then strField g.raw "date" else date

def byRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "byOrdinaryDomestic" => some 2000 -- 122.3
  | .food, "byAnnex26ListedFood" => some 1000 -- 122.2.2
  | .food, "byNonlistedProcessedFood" => some 2000 -- 122.3
  | .other, "byDomesticAgriculturalProduce" => some 1000 -- 122.2.1
  | .medicines, "byRegisteredMedicine" => some 1000 -- 122.2.21
  | .communication, "byTelecommunicationService" => some 2500 -- 122.4
  | .other, "byElectronicService" => some 2000 -- 122.3.5
  | .health, "byMedicalDiagnosticService" => some 0 -- 118.1.2.1
  | .health, "byNontherapeuticCosmeticService" => some 2000 -- 118.1.2exclusion
  | .education, "byRecognisedSchoolUniversityProgramme" => some 0 -- 118.1.28.1
  | .education, "byNonexemptCommercialTraining" => some 2000 -- 122.3/118.1.28.3exclusion
  | .insurance, "byInsurancePremium" => some 0 -- 118.1.40.1
  | .insurance, "byReinsurancePremium" => some 0 -- 118.1.40.1
  | .other, "byGravestoneProduct" => some 0 -- 118.1.13
  | .education, "bySpecialisedSportsStudentTraining" => some 0 -- 118.1.6
  | .health, "byVeterinaryTreatment" => some 0 -- 118.1.3.1
  | _, _ => none

def bySelectedRate (good : Good) (line facts : Lean.Json) : Option Int := do
  let rate ← byRate good (strField line "sub")
  let elected := boolField facts "vatStandardRateOptionEstablished" false
  let noOption := boolField facts "vatNoRateOption" false
  let noWaiver := boolField facts "vatNoExemptionWaiver" false
  if elected then
    if noOption || noWaiver || (rate != 0 && rate != 1000) then none else some 2000
  else if noOption && noWaiver then some rate else none

def byBasketActive (g : CanonGlobal) : Bool :=
  (arrField g.raw "consumption").any (fun line => (strField line "sub").startsWith "by")

def byBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField g.raw "consumption"
  g.consumption.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← bySelectedRate s.good line line
    if !byDate (byLineDate line g) || s.amount < 0 || boolField line "imported" false then none
    else some (divR .down (s.amount * rate) (10000 + rate))

def byBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && byDate (strField g.raw "date") && (byBasketAmounts g).all (·.isSome)

def byBusinessActive (g : CanonGlobal) : Bool :=
  strField (g.raw.getObjValD "company") "vatRegime" == "byRegistered2025"

def byBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let co := g.raw.getObjValD "company"
  let raw := arrField co "sales"
  g.company.sales.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← bySelectedRate s.good line co
    if s.exported || s.net < 0 || !byDate (byLineDate line g) then none
    else some (divR .down (s.net * rate) 10000)

def byBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  g.year == 2025 && byDate (strField g.raw "date")
  && boolField co "vatDomesticResident" false && boolField co "vatLiabilityEstablished" false
  && g.company.inputs.isEmpty && intField co "inputVat" 0 == 0
  && (byBusinessAmounts g).all (·.isSome)

def byStatute : String := "BelarusTaxCode112/118.1.2-3,6,13,28,40/118.3/122.2-4,8-9;heldPravo14June2025;qualifieddomesticcategories-and-established20percentoptions https://pravo.by/document/?guid=3871&p0=Hk0900071"

def byCharges (g : CanonGlobal) : List Charge :=
  (if byBasketReady g && !g.consumption.isEmpty then
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((byBasketAmounts g).map (·.getD 0)))
      (event := "basket") (bearer := .consumer) (statute := byStatute)] else []) ++
  (if g.entity == .company && byBusinessReady g && !g.company.sales.isEmpty then
    [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
      (fun _ => isum ((byBusinessAmounts g).map (·.getD 0)))
      (event := "supplies") (bearer := .consumer) (statute := byStatute)] else [])

set_option linter.unusedVariables false in
def familiesLegacy : List Family :=
  [{ name := "5111 Налог на добавленную стоимость", covers := [.vat],
     run := fun args g prev =>
       (if g.consumption.isEmpty then [] else [vat.basketCharge g.consumption vatStatute])
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vat.businessCharge g.company vatStatute] else []) }]

def families : List Family :=
  familiesLegacy.map fun family =>
    { family with run := fun es g rs =>
      let old := family.run es g rs
      (old.filter (fun c => c.oecd != .vat ||
        (c.event == "basket" && !byBasketActive g) ||
        (c.event == "supplies" && !byBusinessActive g))) ++
      ((byCharges g).filter (fun c => (c.event == "basket" && byBasketActive g) ||
        (c.event == "supplies" && byBusinessActive g))) }

def absent : List Absent :=
  []

def notes : List String := ["BY 5111: pravo.by via copy of 2025-06-14"]

set_option linter.unusedVariables false in
def unsupportedLegacy (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then ["food at 10 % (ст. 122 п. 2.2: only foods on the Government's list; others 20 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .communication) then ["telecommunication services at 20 % (25 % under ст. 122 п. 4 not separated)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exemptions (ст. 118) not read: taken at 20 %"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .cigarettes || s.good == .beer || s.good == .wine || s.good == .spirits) then ["excise (Налоговый кодекс ст. 155 and приложение 1) not modelled"] else [])

#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .food, amount := 11000 } == 1000

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (byBasketActive g && !byBasketReady g) ||
      (byBusinessActive g && !g.company.sales.isEmpty && !byBusinessReady g) then
    ["5111 incomplete: qualified domestic category, exact14June2025 date and established supplier liability required; explicit no rate option/waiver or established valid20percent option required; inputcredits/imports/otherdates unpriced"] else []) ++
  (unsupportedLegacy args g).filter (fun n => !(byBasketActive g && byBasketReady g &&
    (n.startsWith "food at 10" || n.startsWith "telecommunication services at 20" || n.startsWith "exemptions (")))

end ByGlobal.Consumption
