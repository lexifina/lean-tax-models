import ByGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# BY 2025 & 2026: Налог на добавленную стоимость (5111)

Sources:
* 2025: Налоговый кодекс Республики Беларусь, Особенная часть (НК 2009 № 71-З), pravo.by (official) archived 2025-06-14 (`europe/by/law/pravo_tc_sp_wb20250614.txt`, SHA256 `422106e8c25bb21884c65bd4d2c53c17381f745ba519398a878393ba5e801ed7`).
* 2026: Налоговый кодекс Республики Беларусь, Особенная часть (НК 2009 № 71-З, с изм. и доп., включая Закон № 127-З от 30.12.2025), pravo.by official consolidation saved 2026-11-20 (`world/B05-former-ussr/by/law/pravo_tc_sp_20261120.txt`, SHA256 `ec31dbe3f0f35eb1df4e56ec03951982ff1470afef672dc9b8924de6d212799f`).
* ст. 122 п. 2: "Ставка налога на добавленную стоимость в размере десять (10) процентов"; п. 3: "двадцать (20) процентов"; п. 4: "двадцать пять (25) процентов" (услуги электросвязи); ст. 118 п. 1 пп. 1.2, 1.3, 1.6, 1.13, 1.28, 1.40, п. 3; ст. 122 п. 8, п. 9 (в 2026 г. пп. 9.1 не применяется при оплате за счет бюджетных средств).
-/

namespace ByGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Налог на добавленную стоимость", standard := 2000, reduced := 1000, threshold := 0,
    classOf := fun gd => match gd with
      | .food => .reduced
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Налоговый кодекс (Особенная часть) ст. 122 п. 2 (10 %), п. 3 (20 %), п. 4 (25 %)"

def byDate25 (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0 && date == "2025-06-14"
  | _ => false

def byDate26 (date : String) : Bool :=
  if date == "" then true else
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2026" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def byDateOk (yr : Int) (date : String) : Bool :=
  if yr == 2025 then byDate25 date
  else if yr == 2026 then byDate26 date
  else false

def byLineDate (line : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str line
  if date == "" then TaxKernel.K.«date».str g.raw else date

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

def bySelectedRate (yr : Int) (good : Good) (line facts : Lean.Json) : Option Int := do
  let rate ← byRate good (TaxKernel.K.«sub».str line)
  let elected := TaxKernel.K.«vatStandardRateOptionEstablished».bool facts false
  let noOption := TaxKernel.K.«vatNoRateOption».bool facts false
  let noWaiver := TaxKernel.K.«vatNoExemptionWaiver».bool facts false
  let budgetFunded := TaxKernel.K.«vatPaidFromBudgetFunds».bool facts false || TaxKernel.K.«vatPaidFromBudgetFunds».bool line false
  if elected then
    if noOption || noWaiver || (rate != 0 && rate != 1000) || (yr == 2026 && rate == 0 && budgetFunded) then none else some 2000
  else if noOption && noWaiver then some rate else none

def byBasketActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«consumption».arr g.raw).any (fun line => (TaxKernel.K.«sub».str line).startsWith "by")

def byBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← bySelectedRate g.year s.good line line
    if !byDateOk g.year (byLineDate line g) || s.amount < 0 || TaxKernel.K.«imported».bool line false then none
    else some (divR .down (s.amount * rate) (10000 + rate))

def byBasketReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && byDateOk g.year (TaxKernel.K.«date».str g.raw) && (byBasketAmounts g).all (·.isSome)

def byBusinessActive (g : CanonGlobal) : Bool :=
  let reg := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
  reg == "byRegistered2025" || (g.year == 2026 && reg == "byRegistered2026")

def byBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.company.sales.zipIdx.map fun (s,i) => do
    let line := (raw[i]?).getD Lean.Json.null
    let rate ← bySelectedRate g.year s.good line co
    if s.exported || s.net < 0 || !byDateOk g.year (byLineDate line g) then none
    else some (divR .down (s.net * rate) 10000)

def byBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  (g.year == 2025 || g.year == 2026) && byDateOk g.year (TaxKernel.K.«date».str g.raw)
  && TaxKernel.K.«vatDomesticResident».bool co false && TaxKernel.K.«vatLiabilityEstablished».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && (byBusinessAmounts g).all (·.isSome)

def byStatute (yr : Int) : String :=
  if yr == 2026 then
    "BelarusTaxCode112/118.1.2-3,6,13,28,40/118.3/122.2-4,8-9(excl.budget-funded9.1);heldPravo20Nov2026(Law127-Z) https://pravo.by/document/?guid=3871&p0=Hk0900071"
  else
    "BelarusTaxCode112/118.1.2-3,6,13,28,40/118.3/122.2-4,8-9;heldPravo14June2025;qualifieddomesticcategories-and-established20percentoptions https://pravo.by/document/?guid=3871&p0=Hk0900071"

/-- L057 (reviewer D9): the VAT lines of the Tax Code art. 112-122 computation below (`byStatute`), which the 2026 model
keeps without its note; typed, never printed (`Charge.toJson_withIdOpt`). -/
def byCode112VatId : ChargeId := ⟨"by.vat.code112"⟩

def byCharges (g : CanonGlobal) : List Charge :=
  (if byBasketReady g && !g.consumption.isEmpty then
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((byBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := byStatute g.year) |>.withId byCode112VatId] else []) ++
  (if g.entity == .company && byBusinessReady g && !g.company.sales.isEmpty then
    [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
      (fun _ => isum ((byBusinessAmounts g).map (·.getD 0)))
      (eventTag := some .supplies) (bearer := .consumer) (statute := byStatute g.year) |>.withId byCode112VatId] else [])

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
        (c.isEvent .basket && !byBasketActive g) ||
        (c.isEvent .supplies && !byBusinessActive g))) ++
      ((byCharges g).filter (fun c => (c.isEvent .basket && byBasketActive g) ||
        (c.isEvent .supplies && byBusinessActive g))) }

def absent : List Absent := []

def notes : List String := ["BY 5111: pravo.by via Internet Archive 2025-06-14 & official 2026 consolidation 2026-11-20"]

set_option linter.unusedVariables false in
def unsupportedLegacy (args : List String) (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .food) then ["food at 10 % (ст. 122 п. 2.2: only foods on the Government's list; others 20 %)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .communication) then ["telecommunication services at 20 % (25 % under ст. 122 п. 4 not separated)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exemptions (ст. 118) not read: taken at 20 %"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .food, amount := 11000 } == 1000

def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if (byBasketActive g && !byBasketReady g) ||
      (byBusinessActive g && !g.company.sales.isEmpty && !byBusinessReady g) then
    ["5111 grade C: qualified domestic category, valid in-scope date and established supplier liability required; explicit no rate option/waiver or established valid 20 percent option required; input credits/imports/out-of-scope dates unpriced"] else []) ++
  (unsupportedLegacy args g).filter (fun n => !(byBasketActive g && byBasketReady g &&
    (n.startsWith "food at 10" || n.startsWith "telecommunication services at 20" || n.startsWith "exemptions (")))

end ByGlobal.Consumption
