import UzGlobal.Sub
import UzGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Global2.Basket
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Uzbekistan 2025: VAT (5111) and excises (5121)

Source: Tax Code of the Republic of Uzbekistan of 30.12.2019 No. ЗРУ-599, lex.uz text as in force on 2025-01-01
(`world/B05-former-ussr/uz/law/lex_tc_ru_on20250101.txt`; amendments by ЗРУ-1014 of 24.12.2024 included;
sha256 in `law/SOURCES.tsv`).
* **art. 258**: "налоговая ставка устанавливается в размере 12 процентов"; 0 % in the cases of chapter 36.
* **art. 461 (1) 1)**: legal entities "совокупный доход которых за налоговый период не превышает один миллиард сумов"
  pay the turnover tax instead of VAT: VAT threshold 1 000 000 000 sum.
* Exempt: **art. 243** 10) education, 27) financial services (art. 244), 28) insurance (art. 245).
* **art. 289-1** (ЗРУ-1014): cigarettes "на производимые … с 1 января 2025 года: 300 000 сум/1 000 штук" (imports
  330 000, and 340 000 from 1 July 2025); **art. 289-2** (per litre): vodka and other alcohol, per litre of
  anhydrous alcohol, imports 76 000 / produced 44 000; natural wine 14 000 / 5 000; beer 6 000 / 2 000.
  **art. 289-3**: petroleum products per tonne (not modelled). The basket uses the rates on domestic production
  unless the 2025 line sets `"imported": true` (legacy entity-level `uzImported` is also accepted).
-/

namespace UzGlobal.Consumption
open TaxKernel TaxKernel.Global

def vat : Vat :=
  { name := "Налог на добавленную стоимость", standard := 1200, threshold := 1000000000,
    classOf := fun gd => match gd with
      | .education | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def excise (imported : Bool) : Excise :=
  { rates := [
      { good := .spirits, name := "Акцизный налог (алкогольная продукция)", perUnitNum := if imported then 76000 else 44000,
        onPureAlcohol := true, statute := "Налоговый кодекс ст. 289-2 п. 2 (76 000 / 44 000 сум за литр безводного спирта)" },
      { good := .wine, name := "Акцизный налог (вино натуральное)", perUnitNum := if imported then 14000 else 5000,
        statute := "ст. 289-2 п. 3 (14 000 / 5 000 сум за литр)" },
      { good := .beer, name := "Акцизный налог (пиво)", perUnitNum := if imported then 6000 else 2000,
        statute := "ст. 289-2 п. 4 (6 000 / 2 000 сум за литр)" },
      { good := .cigarettes, name := "Акцизный налог (сигареты)", perUnitNum := if imported then 330000 else 300000,
        perUnitDen := 1000, statute := "ст. 289-1 п. 1 (на производимые 300 000 сум/1 000 штук; импорт 330 000)" }] }

def imported (g : CanonGlobal) : Bool := match g.raw.getObjVal? TaxKernel.K.«uzImported».name with | .ok (.bool b) => b | _ => false

def vatStatute : String := "Налоговый кодекс ст. 258 (12 %), ст. 461 (1 млрд сумов), ст. 243-245"

/-- Official LexUZ version1January2025. Explicit registration and licensed qualified categories; later dates, inputs and turnover-tax/CIT coupling unpriced. -/
def uzDate (date : String) : Bool := date == "2025-01-01"

def uzLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def uzRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "uzOrdinaryDomestic" => some 1200
  | .health, "uzCareSickElderly" => some 0
  | .health, "uzOrdinaryMedicalOutsideExemptions" => some 1200
  | .other, "uzQualifiedOrthopaedicDevice" => some 0
  | .health, "uzQualifiedOrthopaedicRepair" => some 0
  | .education, "uzLicensedSchoolEducation" => some 0
  | .education, "uzLicensedAdditionalEducation" => some 0
  | .education, "uzBusinessConsultancyOutsideEducation" => some 1200
  | .health, "uzPreschoolChildCare" => some 0
  | .other, "uzFuneralService" => some 0
  | .other, "uzReligiousCeremony" => some 0
  | .financial, "uzBankCreditInterest" => some 0
  | .financial, "uzBankFixedFeeService" => some 1200
  | .financial, "uzSecuritiesCustody" => some 0
  | .financial, "uzSecuritiesManufacturingService" => some 1200
  | .insurance, "uzLicensedInsurancePremium" => some 0
  | .insurance, "uzProfessionalInsuranceAgent" => some 0
  | .insurance, "uzProfessionalActuarialService" => some 0
  | _, _ => none

def uzDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !uzDate date || value < 0 then none else
  do
    let bp ← uzRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def uzScopedStatute : String := "Uzbekistan TaxCode237/243-245/258/461/462; effective1January2025, explicit registration and licensed qualified categories; https://lex.uz/docs/4674893?ONDATE=01.01.2025"

def uzBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => UzGlobal.UzScope.ofText x.sub == .scoped

def uzBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    uzDue s.good line (uzLineDate line g) s.amount true

def uzBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && uzDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (uzBasketAmounts g).all (·.isSome)

def uzBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !uzBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !uzBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((uzBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := uzScopedStatute)]

def uzVatRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def uzBusinessActive (g : CanonGlobal) : Bool := (uzVatRegime g).startsWith "uz"
def uzBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    uzDue s.good line (uzLineDate line g) s.net false
def uzBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && uzDate (TaxKernel.K.«date».str g.raw)
  && uzVatRegime g == "uzRegistered2025" && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (uzBusinessAmounts g).all (·.isSome)
def uzBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !uzBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !uzBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((uzBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := uzScopedStatute)]

def families : List Family :=
  [{ name := "5111 НДС, 5121 акцизный налог", covers := [.vat, .excise],
     run := fun _ g _ =>
       uzBasket g ++ uzBusiness g
       ++ (if g.year == 2025 then
             (consumptionX g).flatMap fun (s, x) =>
               (excise (x.imported || imported g)).charges [s]
           else (excise (imported g)).charges g.consumption) }]

def absent : List Absent := []
def notes : List String := ["UZ 5111/5121: Tax Code as in force 2025-01-01 (lex.uz), ЗРУ-1014 rates"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if (uzBasketActive g && !uzBasketReady g) || (uzBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !uzBusinessReady g) then
    ["5111 grade C: qualified licensed domestic supply and establishedVATregistration on1January2025 required; later dates, inputs and unknown categories unpriced"] else []) ++
  (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel) then
    ["petroleum excise (art. 289-3) is per tonne: not modelled"] else [])
  ++ (if (consumptionX g).any (fun (s, x) => s.good == .cigarettes && (x.imported || imported g)) then
    ["imported cigarettes: 330 000 sum/1 000 used; the 340 000 rate from 1 July 2025 is not applied"] else [])
  ++ (if !uzBasketActive g && g.consumption.any (fun s => s.good == .rent || s.good == .health || s.good == .medicines) then
    ["VAT on rent, health and medicines taken at the standard rate: their exemptions were not read"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .food, amount := 11200 } == 1200
#guard vat.embedded { good := .education, amount := 11200 } == 0
#guard (excise false).duty { good := .spirits, amount := 50000, quantity := 500, abvBp := 4000 } == 8800
#guard (excise true).duty { good := .cigarettes, amount := 20000, quantity := 20000 } == 6600
#guard (excise false).duty { good := .cigarettes, amount := 20000, quantity := 20000 } == 6000

/- VAT registration threshold, Tax Code art. 461 part 1 (1), text in force 2026
(law/uz_taxcode_lex_4674902_ru_20261211.txt, sha256 bbc5cf87…784c1): legal entities whose
«солиқ даврида жами даромади бир миллиард сўмдан ошмаган» are outside VAT (threshold 1 000 000 000 sum).
Turnover 1 000 000 000 (not above the threshold): VAT 0.
Turnover 1 000 000 001: art. 258 12 % of 1 234 567 891 = 148 148 146.92, rounded down 148 148 146. -/
-- provenance: statute (Tax Code art. 461 part 1 (1) threshold; art. 258 rate 12 %)
#guard vat.net { turnover := 1000000000, sales := [{ good := .clothing, net := 1234567891 }] } == 0
#guard vat.net { turnover := 1000000001, sales := [{ good := .clothing, net := 1234567891 }] } == 148148146

end UzGlobal.Consumption
