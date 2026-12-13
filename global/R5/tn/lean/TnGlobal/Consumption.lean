import TnGlobal.Sub
import TaxKernel.Global2
import R5Common
import TaxKernel.WellFormed

/-!
# Tunisia 2025: TVA (5111); droit de consommation not computed (5121)

Sources (all in `R5/tn/law/`, SHA256SUMS):
* Code de la TVA, DGELF edition "mis à jour au 1er janvier 2022" (`code_tva_2022.pdf`, chaexpert.com mirror):
  art. 7 (19 % on everything not under another rate; 7 % on tableau « B » nouveau; 13 % under art. 7(3) on
  pétrole lampant, gas-oil, fuel-oil (EX 27-10), gaz de pétrole, propane, butane (EX 27-11), domestic low-voltage
  electricity, liberal professions, promoters' dwellings); tableau « A » nouveau (exemptions) I-1 fresh milk, I-18
  books and newspapers, I-41 flour, semolina, bread, couscous, pasta, I-43/44 edible oils, II-12 unfurnished
  residential lettings, II-13 insurance under the taxe unique; tableau « B » nouveau (7 %) I-4 finished
  pharmaceutical products, II-1 doctors, dentists, laboratories, nurses, II-2 transport, II-4 restaurants and cafés
  of the first category, II-6 education and crèches, II-16 hotel undertakings, II-29 fixed telephony / ADSL.
* LF 2023 (Décret-loi 2022-79, JORT 22 Dec 2022, `Decret-loi2022_79_compressed.pdf`) art. 44: third dash of art.
  7(3) (liberal professions, 13 %) repealed: 19 % from 2023; aesthetic medicine taken out of tableau B II-1.
* LF 2024 (Loi 2023-13, `Loi2023_13.pdf`) art. 39: promoters' dwellings stay at 13 % until 1 January 2025.
* LF 2025 (Loi 2024-48 of 9 Dec 2024, JORT n° 149, `Loi2024_48.pdf`) art. 31: domestic low-voltage electricity
  13 % only where monthly consumption exceeds 300 kWh, tableau B n° 30 (7 %) at or below; art. 34(3): pharmaceutical
  inputs leave tableau B I-4 (finished products stay); art. 64: promoters' dwellings to tableau B n° 31 (7 %) up to
  TND 400,000 excl. tax, else 19 %.
Not computed: droit de consommation (Code, part 3; schedules not read), régime forfaitaire for small traders.
-/

namespace TnGlobal
open TaxKernel TaxKernel.Global R5Common

/-- 300 kWh a month, as thousandths of a kWh over a year (`Spend.quantity` is in thousandths). -/
def elecMonthlyCap : Int := 300 * 12 * 1000

/-- Domestic electricity over the 300 kWh/month line (LF 2025 art. 31): only known when a quantity is given. -/
def elecHigh (xs : List Spend) : Bool :=
  isum ((xs.filter (·.good == .electricity)).map (·.quantity)) > elecMonthlyCap

def tvaOf (high : Bool) : Vat :=
  { name := "Taxe sur la valeur ajoutée", standard := 1900, reduced := 700, reduced2 := 1300,
    classOf := fun g => match g with
      | .diesel | .heatingOil => .reduced2
      | .electricity => if high then .reduced2 else .reduced
      | .medicines | .health | .transport | .education | .restaurants | .hotels => .reduced
      | .food | .rent | .books | .newspapers | .insurance => .exempt
      | _ => .standard }

def tva : Vat := tvaOf false

-- provenance: property (well-formedness of the parameter record)
theorem tva_valid : TaxKernel.Global.Vat.wf tva = true := by decide

/-- Official Tunisian tax administration code, updated1January2025,
Law88-62arts1-4 and tablepp79-80; taxpoint delivery for domestic goods.
https://jibaya.tn/docs/code-de-la-taxe-sur-la-valeur-ajoutee-2025/
Classified beer and bottled natural wine must be declared explicitly.
statutoryExciseValue is the established article4 domestic taxable sale value,
including related-distributor adjustments, excluding excise and VAT.
Fuel grade is explicit; quantity is millilitres.
LF 2026 (Loi 2025-17, JORT n° 148, 12.12.2025) amends only vehicle/equipment exemptions (arts. 33, 36, 47, 55),
leaving all modelled consumption-basket excise rates unchanged for 2026. -/
def consumptionDuty2025 (g : CanonGlobal) : List Charge :=
  if g.year != 2025 && g.year != 2026 then [] else
  (consumptionX g).filterMap fun (s,x) =>
    if x.imported then none else
    if TnGlobal.TnSub.ofText x.sub == TnGlobal.TnSub.«statutoryExciseValue» && s.amount >= 0 &&
       (s.good == .cigarettes || (s.good == .spirits && s.abvBp > 0 && s.abvBp < 8000)) then
      let bp : Int := if s.good == .cigarettes then 13500 else 10000
      some (charge .excise "Droit de consommation: statutory value" s.amount id
        (fun v => divR .down (v*bp) 10000)
        (event := "domestic delivery") (bearer := .consumer)
        (statute := "Law88-62arts1-4/table2025:distilledbeverages100%,cigarettes135%; establisheddomesticvalue excludingexcise/VAT"))
    else if s.quantity <= 0 then none else
      let micros : Option Int :=
        if (s.good == .beer && TnGlobal.TnSub.ofText x.sub == TnGlobal.TnSub.«classifiedBeer» && s.abvBp > 0 && s.abvBp <= 10000) ||
           (s.good == .wine && TnGlobal.TnSub.ofText x.sub == TnGlobal.TnSub.«classifiedBottledWine» && s.abvBp > 0 && s.abvBp <= 10000) then some 2400000
        else if s.good == .petrol && TnGlobal.TnSub.ofText x.sub == TnGlobal.TnSub.«premiumUnleaded» then some 413820
        else if s.good == .petrol && TnGlobal.TnSub.ofText x.sub == TnGlobal.TnSub.«regular» then some 218010
        else if s.good == .diesel && TnGlobal.TnSub.ofText x.sub == TnGlobal.TnSub.«standard» then some 121160
        else if s.good == .diesel && TnGlobal.TnSub.ofText x.sub == TnGlobal.TnSub.«lowSulfur» then some 296181
        else none
      micros.map fun r => charge .excise "Droit de consommation: quantity" s.quantity id
        (fun q => divR .down (q*r) 1000000000)
        (event := "domestic delivery") (bearer := .consumer)
        (statute := "Law88-62arts1/4 official2025tablepp79-80:classifiedbeer0.024TND/cl,wine2.4/L;unleadedpetrol41.382,regular21.801,diesel12.116,lowsulfurdiesel29.6181TND/hl")

def consumption : Family :=
  { name := "5111 TVA", covers := [.vat, .excise],
    run := fun _ g _ =>
      (if g.consumption.isEmpty then [] else
        [(tvaOf (elecHigh g.consumption)).basketCharge g.consumption
          "Code TVA art. 7 (19 %; 13 % art. 7(3) as amended by LF 2023 art. 44 and LF 2025 art. 31, 64), tableaux A and B nouveaux; LF 2025 art. 31 (tableau B n° 30)"])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then
        [tva.businessCharge g.company "Code TVA art. 7, 9 (deduction)"] else [])
      ++ consumptionDuty2025 g }

def consumptionUnsupported (g : CanonGlobal) : List String :=
  (if g.consumption.any (·.good == .food) then ["TVA: food taken as exempt (tableau A I-1, I-41, I-43/44: milk, flour, bread, couscous, pasta, edible oils); preserves of tomato, harissa, sardines and sugar are 7 % (tableau B I-5, I-9 bis), other foods 19 %"] else [])
  ++ (if g.consumption.any (·.good == .electricity) && isum ((g.consumption.filter (·.good == .electricity)).map (·.quantity)) == 0 then
    ["TVA on electricity: no kWh given, taken at or below 300 kWh a month (7 %, tableau B n° 30, LF 2025 art. 31)"] else [])
  ++ (if g.consumption.any (·.good == .gas) then ["TVA on gas: the basket good is metered gas (kWh), taken as natural gas at 19 % (art. 7 first paragraph); the 13 % of art. 7(3) covers only petroleum gas, propane and butane (EX 27-11), e.g. bottled LPG"] else [])
  ++ (if g.consumption.any (·.good == .restaurants) then ["TVA on restaurants: 7 % applies to first-category restaurants and cafés (tableau B II-4) and hotel undertakings (II-16); others at 19 % or under the forfait"] else [])
  ++ (if g.consumption.any (·.good == .communication) then ["TVA on communication: 19 %; fixed telephony and ADSL for individuals is 7 % (tableau B II-29)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .nonAlcoholic) then
    ["droit de consommation: explicit classified beer/bottled wine, domestic statutory value for cigarettes/distilled beverages and fuel grades; 2025 official table. Article5 input credits, article6 suspension, other classifications and import valuation remain unpriced"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tva.embedded { good := .clothing, amount := 11900 } == 1900
#guard tva.embedded { good := .health, amount := 10700 } == 700
#guard tva.embedded { good := .diesel, amount := 11300 } == 1300
#guard (tvaOf true).embedded { good := .electricity, amount := 11300 } == 1300
#guard tva.embedded { good := .electricity, amount := 10700 } == 700
#guard tva.embedded { good := .petrol, amount := 11900 } == 1900
-- metered (natural) gas: 19 %, not the art. 7(3) petroleum-gas rate
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tva.embedded { good := .gas, amount := 11900 } == 1900 && (tvaOf true).rateOf .gas == 1900
#guard tva.embedded { good := .rent, amount := 10000 } == 0
#guard elecHigh [{ good := .electricity, amount := 1, quantity := 3600001 }] && !elecHigh [{ good := .electricity, amount := 1, quantity := 3600000 }]
#guard (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .petrol, amount := 0, quantity := 1000000 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "petrol"), ("sub", "premiumUnleaded"), ("quantity", 1000000)]])] }).map (·.due) == [413]

-- O3C literal pins: begin
-- provenance: statute (Law 88-62 art. 1/4, code_tva_2022.txt l.2987, 3058-3064: unleaded 41,382, regular 21,801, diesel 12,116, low-sulphur diesel 29,6181 D/hl; wine/classified beer 2,4 D/l; quantity in ml, due = q × rate / 1e9 down)
-- 1001816431 × 218010 / 1e9 = 218406.000 → 218406
#guard (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .petrol, amount := 0, quantity := 1001816431 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "petrol"), ("sub", "regular"), ("quantity", 1001816431)]])] }).map (·.due) == [218406]
-- 1053408716 × 121160 / 1e9 = 127631.000 → 127631
#guard (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .diesel, amount := 0, quantity := 1053408716 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "diesel"), ("sub", "standard"), ("quantity", 1053408716)]])] }).map (·.due) == [127631]
-- 1023593681 × 296181 / 1e9 = 303169.000 → 303169
#guard (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .diesel, amount := 0, quantity := 1023593681 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "diesel"), ("sub", "lowSulfur"), ("quantity", 1023593681)]])] }).map (·.due) == [303169]
-- 1006084772 × 413820 / 1e9 = 416338.000 → 416338
#guard (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .petrol, amount := 0, quantity := 1006084772 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "petrol"), ("sub", "premiumUnleaded"), ("quantity", 1006084772)]])] }).map (·.due) == [416338]
-- 999789167 × 2400000 / 1e9 = 2399494.001 → 2399494
#guard (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .wine, amount := 0, quantity := 999789167, abvBp := 1200 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "wine"), ("sub", "classifiedBottledWine"), ("quantity", 999789167)]])] }).map (·.due) == [2399494]
-- provenance: statute (code_tva art. 7: 7 % health, 13 % gas-oil (art. 7(3), EX 27-10); embedded VAT = amount × r/(1+r) down: 1234567×700/10700 = 80766,9 → 80766; ×1300/11300 = 142029,9 → 142029)
#guard tva.embedded { good := .health, amount := 1234567 } == 80766 ∧ tva.embedded { good := .diesel, amount := 1234567 } == 142029
-- provenance: statute (Law 88-62 table 2025, code_tva l.3029: cigarettes « 135 % », distilled beverages below 80 % vol 100 % of the established value: 12345 × 135 % = 16665,75 → 16665; spirits 7999 bp → 12345; 8000 bp → not this rule)
#guard (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .cigarettes, amount := 12345 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "cigarettes"), ("sub", "statutoryExciseValue"), ("amount", 12345)]])] }).map (·.due) == [16665]
#guard (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .spirits, amount := 12345, abvBp := 7999 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "spirits"), ("sub", "statutoryExciseValue"), ("amount", 12345)]])] }).map (·.due) == [12345] && (consumptionDuty2025 { id := "t", household := { id := "t" }, year := 2026, consumption := [{ good := .spirits, amount := 12345, abvBp := 8000 }], raw := Lean.Json.mkObj [("consumption", Lean.Json.arr #[Lean.Json.mkObj [("good", "spirits"), ("sub", "statutoryExciseValue"), ("amount", 12345)]])] }).map (·.due) == []
-- O3C literal pins: end

end TnGlobal
