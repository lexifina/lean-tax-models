import MkGlobal.Sub
import MkGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# MK 2025: Данок на додадена вредност (5111), alcohol and cigarette excises (5121)

Source: PwC Worldwide Tax Summaries, North Macedonia, Corporate - Other taxes, accessed 2025-08-10 (an archived copy; `mk/law/pwc_other_wb2025.html`); sha256 in `law/SHA256SUMS`.
* VAT 18 %; preferential 5 % and 10 %
* 5 %: food, public drinking water, medicines and medical equipment, books / newspapers, passenger transport, accommodation; 10 %: restaurant and catering services (alcohol excluded)
* Ordinary electricity, 2025 and 2026: Art. 29: “Општата даночна стапка од 18% се применува врз целокупниот промет и увоз, освен врз прометот и увозот кој се оданочува со повластената даночна стапка.” Gazette 21/2003 Art. 4 substituted 18 for 19, applicable “од 1 април 2003 година” (Art. 25).
* Household electricity: Gazette 163/2021 Art. 4 limited Art. 30-б to “до 30 јуни 2023 година”; Gazette 57/2022 Art. 7 moved its start to “1 јануари 2023 година”. The temporary 10% expired after June. Gazette 199/2023 Art. 11 deleted the old 5% entry: “Точката 20. се брише.” Art. 20 says “ќе започнат да се применуваат од 1 септември 2023 година.” Gazette 3/2025, 247/2025 and 267/2025 do not reinstate the household rate or change Art. 29.
* Ordinary domestic commercial premises leases, 2025 and 2026: Art. 23(2) exempts “Изнајмување на станбени објекти и станови, доколку истите се користат за станбени цели”. A taxable ordinary commercial lease instead uses Art. 29's 18%, not Art. 30(2)(4) accommodation. The existing rent category carries residential rent unless `sub: commercialPremises` identifies an ordinary taxable domestic commercial lease.
* registration: annual turnover > MKD 2 000 000 (PwC page reviewed 18 February 2025)
-/

namespace MkGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Данок на додадена вредност", standard := 1800, reduced := 500, reduced2 := 1000, threshold := 2000000,
    classOf := fun gd => match gd with
      | .health | .education | .financial | .insurance | .rent => .exempt
      | .food | .water | .medicines | .books | .newspapers | .transport | .hotels => .reduced
      | .restaurants => .reduced2
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Закон за данокот на додадена вредност (18 %, 5 %, 10 %; registration above MKD 2 000 000)"

private def vatCitation (hasElectricity hasCommercialRent hasOtherMeat : Bool) : String := vatStatute ++
  (if hasElectricity then "; ordinary electricity: чл. 29 and Службен весник 199/2023 чл. 11" else "") ++
  (if hasCommercialRent then "; ordinary domestic commercial premises lease: чл. 2(1), 23(2), 29" else "") ++
  (if hasOtherMeat then "; meat of subheadings 0204 50 and 0205 00: чл. 30-а(2), Одлука 203/2023 чл. 2(4)" else "")

private def commercialRent (good : Good) (sub : String) : Bool :=
  good == .rent && sub == "commercialPremises"

private def otherMeat (good : Good) (sub : String) : Bool :=
  good == .food && (match sub with
    | "0204501100" | "0204501300" | "0204501500" | "0204501900" | "0204503100" | "0204503900"
    | "0204505100" | "0204505300" | "0204505500" | "0204505900" | "0204507100" | "0204507900"
    | "0205002000" | "0205008000" => true
    | _ => false)

private def vatClassGood (good : Good) (sub : String) : Good :=
  if commercialRent good sub then .other
  else if otherMeat good sub then .restaurants
  else good

private inductive FuelVat where
  | ordinary | autumnGasOil | springPetrol | earlyGasOil | missingUse | missingSpringTime | missingGasOilTime
  deriving BEq

private def motorFuelWindow (date : String) : Bool :=
  match date.splitOn "-" with
  | ["2026", "09", day] => day == "29" || day == "30"
  | ["2026", month, day] => day.length == 2 && (match day.toNat? with
      | some number => 1 ≤ number && ((month == "10" && number ≤ 31) || (month == "11" && number ≤ 30))
      | none => false)
  | _ => false

private def listedGasOil (code : String) : Bool :=
  match code with
  | "2710194200" | "2710194400" | "2710194600" | "2710194700" | "2710194800"
  | "2710201100" | "2710201600" | "2710201900" => true
  | _ => false

private def localMinute (time : String) : Option Nat := do
  let [hour, minute] := time.splitOn ":" | none
  if hour.length != 2 || minute.length != 2 then none else
    let hours ← hour.toNat?
    let minutes ← minute.toNat?
    if hours < 24 && minutes < 60 then some (60 * hours + minutes) else none

private def afterStartMinute (time : String) (reduced missing : FuelVat) : FuelVat :=
  match localMinute time with
  | some 0 => .ordinary
  | some _ => reduced
  | none => missing

private def springPetrolVat (date time : String) : FuelVat :=
  match date.splitOn "-" with
  | ["2026", "03", "24"] => afterStartMinute time .springPetrol .missingSpringTime
  | ["2026", month, day] =>
    if day.length != 2 then .ordinary else
      match day.toNat? with
      | some number =>
        if (month == "03" && 25 ≤ number && number ≤ 31) ||
           (month == "04" && 1 ≤ number && number ≤ 30) ||
           (month == "05" && 1 ≤ number && number ≤ 31) ||
           (month == "06" && number == 1) then .springPetrol else .ordinary
      | none => .ordinary
  | _ => .ordinary

private def earlyGasOilVat (code date time : String) : FuelVat :=
  match code with
  | "2710194200" | "2710194600" | "2710194700" | "2710201100" | "2710201600" =>
    match date.splitOn "-" with
    | ["2026", "03", "24"] | ["2026", "09", "15"] => afterStartMinute time .earlyGasOil .missingGasOilTime
    | ["2026", month, day] =>
      if day.length != 2 then .ordinary else
        match day.toNat? with
        | some number =>
          if (month == "03" && 25 ≤ number && number ≤ 31) ||
             (month == "04" && 1 ≤ number && number ≤ 20) ||
             (month == "09" && 16 ≤ number && number ≤ 28) then .earlyGasOil else .ordinary
        | none => .ordinary
    | _ => .ordinary
  | _ => .ordinary

private def fuelVat (year : Nat) (good : Good) (line : Lean.Json) : FuelVat :=
  let code := TaxKernel.K.«hs».str line
  let date := TaxKernel.K.«date».str line
  if year != 2026 then .ordinary
  else if good == .petrol && (code == "2710124500" || code == "2710124900") then
    springPetrolVat date (TaxKernel.K.«time».str line)
  else if good != .diesel && good != .heatingOil then .ordinary
  else if motorFuelWindow date && listedGasOil code then
    match TaxKernel.K.«use».str line with
    | "motorFuel" => .autumnGasOil
    | "heatingFuel" | "otherNonMotorFuel" => .ordinary
    | _ => .missingUse
  else earlyGasOilVat code date (TaxKernel.K.«time».str line)

private def basketVatLines (g : CanonGlobal) : List (Spend × String × FuelVat) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  (consumptionX g).zipIdx.map fun ((spend, facts), index) =>
    (spend, facts.sub, fuelVat g.year spend.good (raw.getD index Lean.Json.null))

private def vatOnBasket (g : CanonGlobal) : List Charge :=
  let lines := basketVatLines g
  let spends := lines.filterMap fun (spend, sub, fuel) =>
    match fuel with
    | .missingUse | .missingSpringTime | .missingGasOilTime => none
    | .autumnGasOil | .springPetrol | .earlyGasOil => some { spend with good := .restaurants }
    | .ordinary => some { spend with good := vatClassGood spend.good sub }
  if spends.isEmpty then [] else
    let statute := vatCitation (g.consumption.any (·.good == .electricity))
      (lines.any fun (spend, sub, _) => commercialRent spend.good sub)
      (lines.any fun (spend, sub, _) => otherMeat spend.good sub)
    let autumnCitation := if lines.any (fun (_, _, fuel) => fuel == .autumnGasOil) then
      "; temporary motor-fuel rate: чл. 30-в, Одлуки 214/2026, 228/2026 чл. 1–3, 267/2026 чл. 1"
      else ""
    let springCitation := if lines.any (fun (_, _, fuel) => fuel == .springPetrol) then
      "; temporary petrol rate: чл. 30-в, Одлуки 60/2026 чл. 2–3, 73/2026 чл. 1, 82/2026 чл. 1–3, 93/2026 чл. 1, 104/2026 чл. 1"
      else ""
    let earlyGasOilCitation := if lines.any (fun (_, _, fuel) => fuel == .earlyGasOil) then
      "; temporary gas-oil rate: чл. 30-в, Одлуки 60/2026 чл. 2–3, 73/2026 чл. 1, 82/2026 чл. 1–3, 214/2026 чл. 2–3"
      else ""
    [vat.basketCharge spends (statute ++ autumnCitation ++ springCitation ++ earlyGasOilCitation)]

def withFuelVatNotes (model : DatedModel) : DatedModel :=
  { model with years := model.years.map fun yearModel =>
    { yearModel with unsupported := fun args g =>
        let lines := basketVatLines g
        yearModel.unsupported args g ++
          (if lines.any (fun (spend, _, fuel) => 0 < spend.amount && fuel == .missingUse) then
            ["5111 VAT: dated listed gas oil (228/2026): specify motorFuel, heatingFuel or otherNonMotorFuel in use"] else []) ++
          (if lines.any (fun (spend, _, fuel) => 0 < spend.amount && fuel == .missingSpringTime) then
            ["5111 VAT: listed petrol on 2026-03-24 (60/2026): specify the local purchase time as HH:MM in time"] else []) ++
          (if lines.any (fun (spend, _, fuel) => 0 < spend.amount && fuel == .missingGasOilTime) then
            ["5111 VAT: listed gas oil on 2026-03-24 or 2026-09-15 (60/2026 or 214/2026): specify the local purchase time as HH:MM in time"] else []) } }

private def vatSupplies (supplies : List Supply) (raw : Array Lean.Json) : List (Supply × String) :=
  supplies.zipIdx.map fun (supply, index) =>
    (supply, TaxKernel.K.«sub».str (raw.getD index Lean.Json.null))

private def vatOnSupplies (g : CanonGlobal) : Charge :=
  let raw := g.raw.getObjValD TaxKernel.K.«company».name
  let sales := vatSupplies g.company.sales (TaxKernel.K.«sales».arr raw)
  let inputs := vatSupplies g.company.inputs (TaxKernel.K.«inputs».arr raw)
  let classify (entry : Supply × String) : Supply :=
    { entry.1 with good := vatClassGood entry.1.good entry.2 }
  let company := { g.company with sales := sales.map classify, inputs := inputs.map classify }
  vat.businessCharge company (vatCitation ((g.company.sales ++ g.company.inputs).any (·.good == .electricity))
    ((sales ++ inputs).any fun (supply, sub) => commercialRent supply.good sub)
    ((sales ++ inputs).any fun (supply, sub) => otherMeat supply.good sub))

/-! 2025 fix (builder 5, research c2025/mk.json entry 2): excise on cigarettes, Закон за акцизите чл. 84-а (3,253 MKD
a piece, minimum 3,453) plus the yearly steps of чл. 124-а (+0,23 a piece each 1 January from 1.1.2024), and 9 % of the
retail price: 3,713 MKD a piece + 9 %, at least 3,913 MKD a piece in 2025. B: unofficial consolidation (Customs), and
the 209/23 enacting text (whether the base amounts are pre- or post-1.1.2024) not read in the original cigarette review. -/
def cig25 : ExciseRule :=
  { good := .cigarettes, name := "Акциза (цигари)", perUnitNum := 3713, perUnitDen := 1000, adValoremBp := 900,
    minNum := 3913, minDen := 1000,
    statute := "Закон за акцизите чл. 84-а и чл. 124-а (2025: 3,713 MKD a piece + 9 % of the retail price, at least 3,913 MKD a piece)" }

/-! Customs-hosted Excise Act, arts. 57-59 (consolidation through 209/2023,
amendment 265/2024 read): standard beer 4 MKD per litre per percent ABV;
wine zero; ethyl alcohol and spirits 340 MKD per litre of pure alcohol.
https://www.customs.gov.mk/content/documents/Акцизи/Закон за акцизите неофицијален пречистен текст.docx
These are 2025 standard releases; producer-specific refunds require further facts. -/
def alcohol25 : List ExciseRule :=
  [{ good := .beer, name := "Акциза (пиво)", perUnitNum := 400, onPureAlcohol := true,
     statute := "Excise Act arts. 57(1)(1),58(1),59(1)(1): 4 MKD/litre/ABV percent; Customs official-hosted consolidation" },
   { good := .wine, name := "Акциза (вино)", perUnitNum := 0,
     statute := "Excise Act arts. 57(1)(2),58(2),59(1)(2): zero MKD/litre for still and sparkling wine" },
   { good := .spirits, name := "Акциза (етил алкохол и жестоки пијалаци)", perUnitNum := 340, onPureAlcohol := true,
     statute := "Excise Act arts. 57(1)(5),58(5),59(1)(5): 340 MKD/litre of pure alcohol at 20C" }]

def cigarClass (sub : String) (year : Nat) : Option (String × Int × String) :=
  match sub with
  | "cigars" => some ("Акциза (пури)", if year == 2026 then 2937 else 2737, "85-а(1), 124-а(2)")
  | "cigarillos" => some ("Акциза (цигарилоси)", if year == 2026 then 1400 else 1300, "85-а(2), 124-а(3)")
  | _ => none

def cigarInput (spend : Spend) (facts : SpendX) (year : Nat) : Option (String × Int × String) :=
  if spend.good == .tobaccoOther && 0 < spend.quantity && 0 < spend.amount then cigarClass facts.sub year else none

def cigarCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (spend, facts) => do
    let (name, specific, articles) ← cigarInput spend facts g.year
    let due := divR .down (spend.quantity * specific + spend.amount * 9000) 100000
    return flatCharge .excise name due (event := "consumption")
      (base := spend.quantity) (statute := s!"Закон за акцизите чл. {articles} ({g.year}), Службен весник 209/2023")

def tobaccoMassClass (spend : Spend) (facts : SpendX) : Option (String × String) :=
  if spend.good != .tobaccoOther || facts.massG <= 0 then none else
    match MkGlobal.MkSub.ofText facts.sub with
    | .«fineCutTobacco» => some ("Акциза (фино сецкан тутун)", "80(2), 85-а(3)")
    | .«otherSmokingTobacco» => some ("Акциза (друг тутун за пушење)", "80(3), 85-а(4)")
    | .«waterpipeTobacco» => some ("Акциза (тутун за водено луле)", "80(1)(3), 85-а(4)")
    | .«snuffTobacco» => some ("Акциза (тутун за шмркање)", "80(4), 85-а(5)")
    | .«chewingTobacco» => some ("Акциза (тутун за џвакање)", "80(5), 85-а(5)")
    | _ => none

def tobaccoSpecificInput (spend : Spend) (facts : SpendX) (year : Nat) : Option (String × Int × Int × Int × String) :=
  if spend.good != .tobaccoOther then none else
    match MkGlobal.MkSub.ofText facts.sub with
    | .«heatedTobacco» =>
      if 0 < facts.massG then
        some ("Акциза (несогорлив тутунски производ)", facts.massG, if year == 2026 then 5050 else 4700, 1000,
          "80(6), 82(8), 85-а(6), 124-а(5)")
      else none
    | .«eLiquid» =>
      if 0 < spend.quantity then
        some ("Акциза (течност за електронска цигара)", spend.quantity, if year == 2026 then 36 else 34, 10,
          "80(7), 82(10), 85-а(7), 124-а(6)")
      else none
    | _ => do
      let (name, articles) ← tobaccoMassClass spend facts
      return (name, facts.massG, if year == 2026 then 2750 else 2600, 1000, articles ++ ", 124-а(4)")

def tobaccoSpecificCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (spend, facts) => do
    let (name, units, numerator, denominator, articles) ← tobaccoSpecificInput spend facts g.year
    let due := divR .down (units * numerator) denominator
    return flatCharge .excise name due (event := "consumption")
      (base := units) (statute := s!"Закон за акцизите чл. {articles} ({g.year}), Службен весник 209/2023")

def lubricantExciseRate (sub : String) : Option (String × Int × String) :=
  match sub with
  | "2710129000" | "2710198100" | "2710198300" | "2710198500" | "2710198700" | "2710199100"
  | "2710209000" | "2710209300" | "2710209900" => some ("Акциза (масла за подмачкување)", 7, "93(1)")
  | "3403191000" | "3403192000" | "3403198000" | "3403990000" => some ("Акциза (препарати за подмачкување)", 22, "93(2)")
  | _ => none

def lubricantExciseCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (spend, facts) => do
    if spend.good != .other || facts.massG <= 0 then none else
      let (name, perKg, article) ← lubricantExciseRate facts.sub
      let due := divR .down (facts.massG * perKg) 1000
      return flatCharge .excise name due (event := "consumption") (base := facts.massG)
        (statute := s!"Закон за акцизите чл. 92(1), {article} ({g.year}), Службен весник 108/2019")

def intermediateAlcoholRules : List ExciseRule :=
  [{ good := .other, sub := MkGlobal.MkSub.«intermediateAlcohol».text, name := "Акциза (меѓупроизводи)", perUnitNum := 33,
     minAbvBp := 120, maxAbvBp := 1499, statute := "Закон за акцизите чл. 56(7), 57(1)(4), 58(4)(1), 59(1)(4), Службен весник 108/2019" },
   { good := .other, sub := MkGlobal.MkSub.«intermediateAlcohol».text, name := "Акциза (меѓупроизводи)", perUnitNum := 55,
     minAbvBp := 1499, maxAbvBp := 2200, statute := "Закон за акцизите чл. 56(7), 57(1)(4), 58(4)(2), 59(1)(4), Службен весник 108/2019" }]

def intermediateAlcoholRule (year : Nat) (spend : Spend) (facts : SpendX) : Option ExciseRule :=
  if spend.quantity <= 0 then none else
    intermediateAlcoholRules.find? (fun rule => rule.appliesTo year spend facts)

def intermediateAlcoholCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).filterMap fun (spend, facts) => do
    let rule ← intermediateAlcoholRule g.year spend facts
    return rule.toCharge g.year spend facts

def excF (rules : List ExciseRule) : Family :=
  { name := "5121 Акциза (цигари)", covers := [.excise], run := fun _ g _ =>
      exciseRuleCharges (rules ++ if g.year == 2025 then alcohol25 else []) g ++ cigarCharges g ++ tobaccoSpecificCharges g ++
        lubricantExciseCharges g ++ intermediateAlcoholCharges g }

private def hasPetroleumCoke (g : CanonGlobal) : Bool :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  ((consumptionX g).zipIdx).any fun ((spend, facts), index) =>
    let hs := TaxKernel.K.«hs».str (raw.getD index Lean.Json.null)
    let code := if hs.isEmpty then facts.sub else hs
    (code == "2713110000" || code == "2713120000") &&
      (0 < spend.amount || 0 < spend.quantity || 0 < facts.massG)

def excNotes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 excise on cigarettes: чл. 84-а + yearly steps of чл. 124-а from an unofficial consolidation (B)"] else [])
  ++ (if (consumptionX g).any (fun (spend, facts) => spend.good == .tobaccoOther &&
      (cigarInput spend facts g.year).isNone && (tobaccoSpecificInput spend facts g.year).isNone) then
      ["5121 other tobacco excise (чл. 85-а): supply an eligible product class and net weight (tobacco mixture for heated tobacco), liquid volume, or pieces and registered retail value for cigars and cigarillos"] else [])
  ++ (if (consumptionX g).any (fun (spend, facts) => spend.good == .other && facts.massG <= 0 &&
      (lubricantExciseRate facts.sub).isSome) then
      ["5121 lubricant excise (чл. 93): supply positive net mass in grams for the declared tariff code"] else [])
  ++ (if (consumptionX g).any (fun (spend, facts) => MkGlobal.MkSub.ofText facts.sub == MkGlobal.MkSub.«intermediateAlcohol» &&
      (intermediateAlcoholRule g.year spend facts).isNone) then
      ["5121 intermediate beverage excise (чл. 56(7), 58(4)): use good other, finished beverage volume and strength above 1.2% through 22%"] else [])
  ++ (if hasPetroleumCoke g then
      ["5121 petroleum coke excise (чл. 92, 111–114): certified gross calorific energy and the liable delivery, own use or import are not modelled"] else [])

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Данок на додадена вредност", covers := [.vat],
     run := fun args g prev =>
       vatOnBasket g
       ++ (if g.entity == .company && !g.company.sales.isEmpty then [vatOnSupplies g] else []) }, excF [cig25]]

def absent : List Absent :=
  []

def notes : List String := ["MK 5111: PwC, last reviewed 18 February 2025"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let legacy := (consumptionX g).filterMap fun (spend, facts) =>
    if commercialRent spend.good facts.sub then none else some spend
  (if legacy.any (fun s => s.good == .health || s.good == .education || s.good == .rent || s.good == .financial || s.good == .insurance) then ["exempt supplies taken from the EU-style structure the source describes (health, education, finance, insurance, residential rent), not quoted item by item"] else [])
  ++ (if legacy.any (·.good != .electricity) then ["the act's own text not reached: rates from PwC Worldwide Tax Summaries (reliable secondary host)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then ["excise (Закон за акцизите (not read)) not modelled in this pass"] else [])
  ++ excNotes g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 11800 } == 1800
#guard vat.embedded { good := .food, amount := 10500 } == 500
#guard vat.embedded { good := .restaurants, amount := 11000 } == 1000
#guard vat.net { turnover := 2000000, sales := [{ good := .other, net := 2000000 }] } == 0

-- 2025 fix guards (builder 5): 200 cigarettes for 1 500 MKD: 200 x 3,713 = 742 (rounded down) + 9 % x 1 500 = 135 -> 877;
-- 200 for 300 MKD: 742 + 27 = 769 < minimum 200 x 3,913 = 782 -> 782
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cig25.dutyOn { good := .cigarettes, amount := 1500, quantity := 200000 } {} == 877
#guard cig25.dutyOn { good := .cigarettes, amount := 300, quantity := 200000 } {} == 782

end MkGlobal.Consumption
