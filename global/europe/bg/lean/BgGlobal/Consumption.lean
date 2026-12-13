import BgGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# BG 2025: Данък върху добавената стойност (5111); excises not modelled in this pass

Source: Закон за данък върху добавената стойност, lex.bg (private publisher of the consolidated text with the amendment notes of each provision), `bg/law/zdds.html`; sha256 in `law/SHA256SUMS`.
* чл. 66 (изм. ДВ бр. 52 от 2022 г., в сила от 01.07.2022 г.) "(1) Стандартната ставка на данъка е 20 на сто"
* чл. 66а (в сила от 01.01.2023 г.) "Ставката на данъка е 9 на сто за: 1. доставка на услуга по настаняване, предоставяно в хотели ...; 2. доставка на книги ...; 3. доставки на храни, подходящи за бебета"


## 5121 Excise duties (alcohol, tobacco, motor and heating fuel) (gap pass, grade B)
Source: European Commission, Taxes in Europe Database (TEDB), BG excise records for the situation on 1 July 2025 (tobacco 4053, alcohol 4051, energy 4052; data supplied by the member state; REST service of the TEDB web application, read 2026-11-21, held as `bg/law/tedb_*.json`).
* TEDB BG beer (1.7.2025): 1.5 BGN per hl and degree Plato
* TEDB BG still wine (1.7.2025): 0 BGN per hl of product
* TEDB BG ethyl alcohol (1.7.2025): 1100 BGN per hl of pure alcohol
* TEDB BG energy products (1.7.2025): unleaded petrol 710 BGN per 1 000 l
* TEDB BG energy products (1.7.2025): gas oil used as propellant 646 BGN per 1 000 l
* TEDB BG energy products (1.7.2025): gas oil used as heating fuel (non-business use) 646 BGN per 1 000 l
-/

namespace BgGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Данък върху добавената стойност", standard := 2000, reduced := 900, threshold := 0,
    classOf := fun gd => match gd with
      | .hotels | .books | .newspapers => .reduced
      | .health | .education | .financial | .insurance | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "ЗДДС чл. 66 ал. 1 (20 %), чл. 66а (9 %); чл. 38-50 (освободени доставки); чл. 96 (регистрация)"

-- ЗДДС чл. 66а, т. 2 (vat_dv_102_2022.html, ДВ 102/23.12.2022, § 5; 2025/2026):
-- „Ставката на данъка е 9 на сто“; „вестници и списания, на физически носители или извършвана по електронен път“;
-- „различни от публикации, които са изцяло или основно предназначени за реклама, и различни от публикации,
-- които са изцяло или основно съставени от видеосъдържание или аудио-музикално съдържание“.
def publicationGood (good : Good) (line : Lean.Json) : Good :=
  let publication := if TaxKernel.K.«good».str line == "magazines" then Good.newspapers else good
  if (publication == .books || publication == .newspapers) &&
      ["mainlyAdvertising", "mainlyVideo", "mainlyAudioMusic"].contains (TaxKernel.K.«sub».str line) then .other
  else publication

def publicationSupplies (supplies : List Supply) (lines : Array Lean.Json) : List Supply :=
  supplies.zipIdx.map fun (supply, index) =>
    { supply with good := publicationGood supply.good (lines[index]?.getD .null) }

def vatCharges (g : CanonGlobal) (statute : String) : List Charge :=
  let lines := TaxKernel.K.«consumption».arr g.raw
  let basket := g.consumption.zipIdx.map fun (spend, index) =>
    { spend with good := publicationGood spend.good (lines[index]?.getD .null) }
  let company := g.raw.getObjValD TaxKernel.K.«company».name
  let classified := { g.company with
    sales := publicationSupplies g.company.sales (TaxKernel.K.«sales».arr company)
    inputs := publicationSupplies g.company.inputs (TaxKernel.K.«inputs».arr company) }
  (if basket.isEmpty then [] else [vat.basketCharge basket statute]) ++
    (if g.entity == .company && !classified.sales.isEmpty then [vat.businessCharge classified statute] else [])

def excise : Excise :=
  { rates := [
      { good := .wine, name := "Excise duty on still wine", statute := "ЗАДС чл. 31, ал. 1, т. 2 (ДВ 54/2025): 'за вино - 0 лв. за 1 хектолитър'" },
      { good := .spirits, name := "Excise duty on ethyl alcohol", perUnitNum := 11, onPureAlcohol := true, statute := "ЗАДС чл. 31, ал. 1, т. 5 (ДВ 54/2025): 'за етилов алкохол - 1100 лв. за 1 хектолитър чист алкохол'" },
      { good := .petrol, name := "Excise duty on unleaded petrol", perUnitNum := 71, perUnitDen := 100, statute := "ЗАДС чл. 32, ал. 1, т. 2 (ДВ 54/2025): 'за безоловен бензин ... - 710 лв. за 1000 литра'" },
      { good := .diesel, name := "Excise duty on gas oil used as propellant", perUnitNum := 323, perUnitDen := 500, statute := "ЗАДС чл. 32, ал. 1, т. 3 (ДВ 54/2025): 'за газьол ... - 646 лв. за 1000 литра'" },
      { good := .heatingOil, name := "Excise duty on gas oil used as heating fuel (non-business use)", perUnitNum := 323, perUnitDen := 500, statute := "ЗАДС чл. 33, ал. 1, т. 1 (ДВ 54/2025): 'за газьол ... - 646 лв. за 1000 литра'" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise_valid : TaxKernel.Global.Excise.wf excise = true := by decide

/-- ЗАДС чл. 31, ал. 1, т. 1: "за бира - 1,50 лв. за 1 хектолитър за градус Плато" (kernel 2.1 `ExciseRule`, line field "platoBp"). -/
def gxBeerRule : ExciseRule :=
  { good := .beer, name := "Excise duty on beer", perPlatoNum := 3, perPlatoDen := 200,   statute := "ЗАДС чл. 31, ал. 1, т. 1 (ДВ 54/2025): 'за бира - 1,50 лв. за 1 хектолитър за градус Плато'" }

/-! 2025 fix (builder 5, research c2025/bg.json entry 3): excise on cigarettes, ЗАДС чл. 39 (Customs consolidation
through ДВ 54/2025; the ДВ 100/2022 and ДВ 26/2025 texts in its transitional part), dated by the purchase:
* 1.1-30.4.2025 (ДВ 100/2022, ал. 1 т. 1 в), т. 2 в), ал. 2 т. 3): 134,5 BGN per 1 000 + 20,5 % of the retail price, at
  least 202,5 BGN per 1 000;
* from 1.5.2025 (ДВ 26/2025, ал. 1 т. 1 а), т. 2 а), ал. 2 т. 1): 131 BGN per 1 000 + 22 %, at least 210 BGN per 1 000.
An undated purchase is split by days between the two (kernel ExciseRule windows). -/
def cig25 : List ExciseRule :=
  [{ good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 1345, perUnitDen := 10000, adValoremBp := 2050, minNum := 2025, minDen := 10000, validTo := some (TaxKernel.Global.CalDay.ymd 2025 5 1), statute := "ЗАДС чл. 39 (ДВ 100/2022) ал. 1 т. 1 в), т. 2 в), ал. 2 т. 3: 134,5 BGN per 1 000 + 20,5 % of the retail price, at least 202,5 BGN per 1 000, 1.1-30.4.2025" },
   { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 131, perUnitDen := 1000, adValoremBp := 2200, minNum := 21, minDen := 100, validFrom := some (TaxKernel.Global.CalDay.ymd 2025 5 1), statute := "ЗАДС чл. 39 (ДВ 26/2025) ал. 1 т. 1 а), т. 2 а), ал. 2 т. 1: 131 BGN per 1 000 + 22 % of the retail price, at least 210 BGN per 1 000, from 1.5.2025" }]

/-- ZADSart39: specificplusproportionalexcise, subjectto minimum.
Currentandtransitional2025rates read from CustomsconsolidationDV54/2025.
Fractions remain through component addition and minimum comparison.
https://customs.bg/wps/wcm/connect/customs.bg28892/e0225cb0-6caf-4dda-ba61-030cf90298b3/%D0%97%D0%90%D0%94%D0%A1%D0%BA%D0%BB%D0%B0%D0%B4_2005.2025054+%281%29.pdf?MOD=AJPERES -/
def cigaretteDue2025 (r : ExciseRule) (s : Spend) : Int :=
  let ordinary := divR .down
    (pos s.quantity * r.perUnitNum * BP + pos s.amount * r.adValoremBp * r.perUnitDen * 1000)
    (r.perUnitDen * 1000 * BP)
  max ordinary (divR .down (pos s.quantity * r.minNum) (r.minDen * 1000))

def cigaretteCharges2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 then exciseRuleCharges cig25 g else
  (consumptionX g).flatMap fun (s,x) =>
    (cig25.filter (fun r => r.appliesTo g.year s x)).map fun r =>
      let sx := r.scaled g.year s x
      charge .excise r.name sx.1.quantity id (fun _ => cigaretteDue2025 r sx.1)
        (event := "cigarettes") (bearer := .consumer)
        (statute := r.statute ++ "; ZADSart39: exactcomponent sum before wholeBGN output; https://customs.bg/wps/wcm/connect/customs.bg28892/e0225cb0-6caf-4dda-ba61-030cf90298b3/%D0%97%D0%90%D0%94%D0%A1%D0%BA%D0%BB%D0%B0%D0%B4_2005.2025054+%281%29.pdf?MOD=AJPERES")

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "5111 Данък върху добавената стойност", covers := [.vat, .excise],
     run := fun args g prev =>
       vatCharges g vatStatute
       ++ excise.charges g.consumption
       ++ exciseRuleCharges [gxBeerRule] g
       ++ cigaretteCharges2025 g }]

def absent : List Absent :=
  []

def notes : List String := ["BG 5111: lex.bg current text; arts. 66, 66a unchanged since 2022/2023 per their notes", "BG 5121 gap pass: Excise duties (alcohol, tobacco, motor and heating fuel) (B, TEDB situation on 1.7.2025)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.entity == .company then ["registration threshold (чл. 96) read only in its 2026 wording (EUR): not applied for 2025"] else [])
  ++ (if g.consumption.any (fun s => s.good == .beer) then ["5121 Excise duty on beer: charged by the line's \"platoBp\" (degree Plato x 100); a beer line without it bears no beer duty"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes) then ["5121 BG: excise on cigarettes by the purchase date (ЗАДС чл. 39: to 30.4.2025, from 1.5.2025); an undated purchase is split by days"] else [])
  ++ (if g.consumption.any (fun s => s.good == .electricity || s.good == .gas || s.good == .tobaccoOther) then ["5121 BG: excise on electricity, natural gas and tobacco other than cigarettes not modelled (gap pass)"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 12000 } == 2000
#guard vat.embedded { good := .hotels, amount := 10900 } == 900
#guard gxBeerRule.dutyOn { good := .beer, amount := 300, quantity := 100000 } { platoBp := 1200 } == 18
#guard excise.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 0
#guard excise.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 440
#guard excise.duty { good := .petrol, amount := 1700, quantity := 1000000 } == 710
#guard excise.duty { good := .diesel, amount := 1600, quantity := 1000000 } == 646
#guard excise.duty { good := .heatingOil, amount := 1000, quantity := 1000000 } == 646

-- 2025 fix guards (builder 5): 1 000 cigarettes at 300 BGN: to 30.4 134 + 61 = 195 < 202 (minimum, rounded down) -> 202;
-- from 1.5: 131 + 66 = 197 < 210 -> 210; at 600 BGN: 134 + 123 = 257 and 131 + 132 = 263
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (cig25.map fun e => e.dutyOn { good := .cigarettes, amount := 300, quantity := 1000000 } {}) == [202, 210]
#guard (cig25.map fun e => e.dutyOn { good := .cigarettes, amount := 600, quantity := 1000000 } {}) == [257, 263]

end BgGlobal.Consumption
