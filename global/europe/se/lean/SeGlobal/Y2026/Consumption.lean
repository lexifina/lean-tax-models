import SeGlobal.Consumption
import TaxKernel.WellFormed

/-!
# SE 2026: mervärdesskatt (5111) (builder 2, y2026 S3)

Source: sweden-law `2023/200/kap-9/19.md` at HEAD (ML 9 kap. 19 §, Lag (2026:118); "Ny beteckning 9 kap. 3 §
U:2028-01-01"): "Skatt tas ut med 6 procent ... av sådana livsmedel som avses i artikel 2 i EU:s livsmedelsförordning,
med undantag för 1. vatten ... (tap water) och 2. spritdrycker, vin och starköl"; bottled water 6 %. In force from
2026-04-01 (research `y2026/research/se.json` entry 1, grade B: the start date is the research's reading of lag
2026:118; the cut lapses 2027-12-31). 25 % and 12 % (hotels, restaurants) unchanged in the 2026-07-01 text.

2026 family = VAT only: the excises the 2025 family also books (alcohol, tobacco, energy) were not read for 2026 and
are listed grade C in `unsupported` (energiskatt 2026 table has no pinned start date in the research).
-/

namespace SeGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global SeGlobal.Consumption

/-- From 2026-04-01: food and non-alcoholic drinks 6 % (9 kap. 19 §, lag 2026:118); everything else as 2025. -/
def vatApr : Vat :=
  { vat with classOf := fun gd => match gd with
      | .food | .nonAlcoholic => .superReduced
      | g => vat.classOf g }

-- provenance: property (well-formedness of the parameter record)
theorem vatApr_valid : TaxKernel.Global.Vat.wf vatApr = true := by decide

def vatStatuteApr : String := "ML (2023:200) 9 kap. (25 %, 12 %, 6 %); 9 kap. 19 § (Lag 2026:118: livsmedel 6 % from 2026-04-01 to 2027-12-31); 10 kap. (undantag); 18 kap. (120 000 kronor)"

set_option linter.unusedVariables false in
/-- Errata H3 se 2 (builder 5): tobacco and alcohol excise 2026. Lag (2022:155) om tobaksskatt: cigarettes 2 080 kr
per 1 000 + 1,0 % of the retail price from 1.1.2026 (SFS 2025:885; 2025: 2 060 kr); lag (2022:156) om alkoholskatt
(version 1.7.2026): beer, still wine and ethyl alcohol rates unchanged (A). Energy taxes (energiskatt, koldioxidskatt)
and tobacco other than cigarettes stay grade C for 2026. -/
def excise26 : Excise :=
  { rates := excise.rates.map fun r =>
      if r.good == .cigarettes then
        { r with perUnitNum := 104, perUnitDen := 50,
                 statute := "Lag (2022:155) om tobaksskatt as amended by SFS 2025:885 (from 1.1.2026): 2 080 kr per 1 000 cigarettes + 1,0 % of the retail selling price" }
      else { r with statute := r.statute ++ "; 2026: lag (2022:156) om alkoholskatt, version 1.7.2026, rate unchanged (errata H3 se 2)" } }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

/-- Energi- och koldioxidskatt on petrol and diesel (miljöklass 1), 2026 (builder Y1, research se 3, A): the table of 1.7.2025
(petrol 4,79 kr per litre, diesel 3 961 kr per m3) to 30.4.2026; SFS 2026:371 from 1.5.2026 (3,97 / 3 642), SFS 2026:1226 amending SFS2026:373 from
1.10.2026 (2,39 / 1 561), SFS 2026:1227 from 1.12.2026 (4,79 / 3 961). Heating oil: Skatteverket2026datedtables publish markedheatingoil318+3642=3960SEK/m3 throughout2026. July-September petrol/diesel rates are1570/1242SEK/m3. -/
def fuelRules26 : List ExciseRule :=
  [{ good := .petrol, name := "Energi- och koldioxidskatt (bensin, miljöklass 1)", perUnitNum := 4790, perUnitDen := 1000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 5 1), statute := "LSE 1994:1776 2 kap. 1 § (SFS 2025 (table in force from 1.7.2025)): petrol to 30.4.2026 4790 SEK / m3 (research se 3, A)" },
   { good := .petrol, name := "Energi- och koldioxidskatt (bensin, miljöklass 1)", perUnitNum := 3970, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 5 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1), statute := "LSE 1994:1776 2 kap. 1 § (SFS 2026:371): petrol 1.5.-30.6.2026 3970 SEK / m3 (research se 3, A)" },
   { good := .petrol, name := "Energi- och koldioxidskatt (bensin, miljöklass 1)", perUnitNum := 1570, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 1), statute := "LSE1994:1776 2kap1; Skatteverket Skatt på bränsle,1juli-30september2026: petrolmiljöklass1 1570SEK/m3; originalquote:1 kronor 57 öre per liter; fetched26November2026" },
   { good := .petrol, name := "Energi- och koldioxidskatt (bensin, miljöklass 1)", perUnitNum := 2390, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "LSE 1994:1776 2 kap. 1 § (SFS 2026:1226): petrol 1.10.-30.11.2026 2390 SEK / m3 (research se 3, A)" },
   { good := .petrol, name := "Energi- och koldioxidskatt (bensin, miljöklass 1)", perUnitNum := 4790, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "LSE 1994:1776 2 kap. 1 § (SFS 2026:1227): petrol from 1.12.2026 4790 SEK / m3 (research se 3, A)" },
   { good := .diesel, name := "Energi- och koldioxidskatt (dieselbränsle, miljöklass 1)", perUnitNum := 3961, perUnitDen := 1000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 5 1), statute := "LSE 1994:1776 2 kap. 1 § (SFS 2025 (table in force from 1.7.2025)): diesel to 30.4.2026 3961 SEK / m3 (research se 3, A)" },
   { good := .diesel, name := "Energi- och koldioxidskatt (dieselbränsle, miljöklass 1)", perUnitNum := 3642, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 5 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 1), statute := "LSE 1994:1776 2 kap. 1 § (SFS 2026:371): diesel 1.5.-30.6.2026 3642 SEK / m3 (research se 3, A)" },
   { good := .diesel, name := "Energi- och koldioxidskatt (dieselbränsle, miljöklass 1)", perUnitNum := 1242, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 7 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 10 1), statute := "LSE1994:1776 2kap1; Skatteverket Skatt på bränsle,1juli-30september2026: dieselmiljöklass1 1242SEK/m3; originalquote:831 kronor per kubikmeter / 411 kronor per kubikmeter / 1 242 kronor per kubikmeter; fetched26November2026" },
   { good := .diesel, name := "Energi- och koldioxidskatt (dieselbränsle, miljöklass 1)", perUnitNum := 1561, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 10 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "LSE 1994:1776 2 kap. 1 § (SFS 2026:1226): diesel 1.10.-30.11.2026 1561 SEK / m3 (research se 3, A)" },
   { good := .diesel, name := "Energi- och koldioxidskatt (dieselbränsle, miljöklass 1)", perUnitNum := 3961, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 12 1), statute := "LSE 1994:1776 2 kap. 1 § (SFS 2026:1227): diesel from 1.12.2026 3961 SEK / m3 (research se 3, A)" }]

/-- SFS2026:3712kap1row3a (from1May),373 (from1Oct) as amended1226 and1227
all print marked heatingoil318+3642=3960SEK/m3. Skatteverket2026January-April table independently prints the same amount.
Official Svenskforfattningssamling PDFs actuallyread; SFS373 commencement1October2026. -/
def heatingRules26 : List ExciseRule :=
  [{ good := .heatingOil, name := "Energi- och koldioxidskatt (eldningsolja)",
     perUnitNum := 3960, perUnitDen := 1000, validTo := some (TaxKernel.Global.CalDay.ymd 2026 5 1),
     statute := "LSE1994:1776 2kap1row3a; Skatteverket Skatt på bränsle,1januari-30april2026: markedheatingoil318energy+3642CO2=3960SEK/m3; originalquote:318 kronor per kubikmeter / 3 642 kronor per kubikmeter / 3 960 kronor per kubikmeter; fetched26November2026" },
   { good := .heatingOil, name := "Energi- och koldioxidskatt (eldningsolja)",
     perUnitNum := 3960, perUnitDen := 1000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 5 1),
     statute := "LSE1994:1776 2kap1row3a:SFS2026:371 from1May2026;SFS2026:373 as amended1226 from1Oct2026;SFS2026:1227 from1Dec2026, markedheatingoil318energy+3642CO2=3960SEK/m3" }]

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok x => x | .error _ => default
  | .error _ => default

/-- Lag (2022:155) om tobaksskatt 2 kap. 2, 3, 11 §§; Förordning (2025:885) 1 § 1 (in force 2026-01-01):
"1. Skatt på cigaretter tas ut med 2 kronor och 8 öre per styck" plus "1 procent av detaljhandelspriset" (2 kap. 2 §).
Combined before whole-SEK floor, matching 2025 `cigaretteDue2025`. Sources/hashes: owners/SE/sources/TOBACCO_2026_COMBINED_ROUNDING.md. -/
def cigaretteDue2026 (s : Spend) : Int :=
  divR .down (pos s.quantity * 104 * 10000 + pos s.amount * 100 * 50 * 1000) (50 * 1000 * 10000)

def cigaretteCharges26 (g : CanonGlobal) : List Charge :=
  (g.consumption.filter (fun s => s.good == .cigarettes)).map fun s =>
    charge .excise "Excise duty on cigarettes" s.quantity id
      (fun _ => cigaretteDue2026 s) (event := "cigarettes") (bearer := .consumer)
      (statute := "Lag (2022:155) om tobaksskatt 2 kap. 2, 3, 11 §§; Förordning (2025:885) 1 § 1 (from 2026-01-01): 2 kronor och 8 öre per styck + 1 procent av detaljhandelspriset")

def vatFamily (v : Vat) (st : String) : Family :=
  { name := "5111 mervärdesskatt", covers := [.vat, .excise],
    run := fun _args g _prev =>
      (if g.consumption.isEmpty then [] else [v.basketCharge g.consumption st])
      ++ (if g.entity == .company && !g.company.sales.isEmpty then [v.businessCharge g.company st] else [])
      ++ excise26.charges (g.consumption.filter (fun s => s.good != .cigarettes))
      ++ cigaretteCharges26 g
      ++ SeGlobal.FuelClasses.charges fuelRules26 g
      ++ exciseRuleCharges heatingRules26 g }

def families : List Family :=
  [Family.dated "5111 mervärdesskatt" [.vat, .excise]
    (versions [((TaxKernel.Global.CalDay.ymd 2026 1 1), vatFamily vat (vatStatute ++ "; 2026: 9 kap. as in force to 2026-03-31")),
               ((TaxKernel.Global.CalDay.ymd 2026 4 1), vatFamily vatApr vatStatuteApr)])]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  SeGlobal.FuelClasses.unsupported g ++
  (if g.consumption.any (fun s => s.good == .heatingOil) then
    ["5121 SE2026: heatingOil denotes KN2710markedheatingoil or unmarkedoil yielding less than85volpercent distillate at350C; ordinary fully taxed consumption at3960SEK/m3. Fuel dates select published2026periods; an undated basket uses calendar-day apportionment. Sulphur tax, tax suspension, industrial/agricultural/vessel relief and statutory settlement require further facts."] else [])
  ++ (if g.consumption.any (fun s => s.good == .tobaccoOther || s.good == .electricity || s.good == .gas) then
    ["5121 SE: excise on tobacco other than cigarettes, electricity and natural gas not modelled (grade C)"] else [])
  ++ (if g.consumption.any (fun s => s.good == .health || s.good == .education || s.good == .rent) then ["exemptions (10 kap.) taken from the act's structure, not quoted"] else [])

-- food 112 kr gross: 12 kr VAT before April 2026 (and in 2025), 6 kr from April (112 = 105,66 + 6,34 at 6 %)
-- errata H3 se 2: 1 000 cigarettes at 5 000 kr: 2 080 + 1 % = 2 130 in 2026 (2 060 + 50 = 2 110 in 2025); beer,
-- wine and ethyl alcohol: the same duty in both years
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 2130
#guard cigaretteDue2026 { good := .cigarettes, amount := 5000, quantity := 1000000 } == 2130
#guard cigaretteDue2026 { good := .cigarettes, amount := 69, quantity := 20000 } == 42
#guard excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 2110
#guard excise26.duty { good := .beer, amount := 500, quantity := 10000, abvBp := 500 } == excise.duty { good := .beer, amount := 500, quantity := 10000, abvBp := 500 }
#guard excise26.duty { good := .spirits, amount := 3000, quantity := 7000, abvBp := 4000 } == excise.duty { good := .spirits, amount := 3000, quantity := 7000, abvBp := 4000 }
#guard excise26.duty { good := .wine, amount := 1000, quantity := 7500 } == excise.duty { good := .wine, amount := 1000, quantity := 7500 }
#guard excise26.duty { good := .spirits, amount := 3000, quantity := 7000, abvBp := 4000 } > 0
#guard vat.embedded { good := .food, amount := 112 } == 12
#guard vatApr.embedded { good := .food, amount := 106 } == 6
#guard vatApr.embedded { good := .nonAlcoholic, amount := 106 } == 6
#guard vatApr.embedded { good := .restaurants, amount := 112 } == 12
#guard vatApr.embedded { good := .clothing, amount := 125 } == 25
#guard vatApr.embedded { good := .wine, amount := 125 } == 25

-- research se 3: petrol 1 000 l and diesel 1 000 l on both sides of each change (1.5., 1.7., 1.12.2026)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-02-01\",\"consumption\":[{\"good\":\"petrol\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == [4790]
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-05-15\",\"consumption\":[{\"good\":\"petrol\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == [3970]
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-08-01\",\"consumption\":[{\"good\":\"petrol\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == [1570]
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-12-15\",\"consumption\":[{\"good\":\"petrol\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == [4790]
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-02-01\",\"consumption\":[{\"good\":\"diesel\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == [3961]
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-05-15\",\"consumption\":[{\"good\":\"diesel\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == [3642]
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-08-01\",\"consumption\":[{\"good\":\"diesel\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == [1242]
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-12-15\",\"consumption\":[{\"good\":\"diesel\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == [3961]
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-08-01\",\"consumption\":[{\"good\":\"heatingOil\",\"amount\":20000,\"quantity\":1000000}]}")).map (·.due) == []
#guard (exciseRuleCharges fuelRules26 (gl "{\"id\":\"y1\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"y1\",\"adults\":[{\"age\":40,\"wages\":1000000}]},\"date\":\"2026-08-01\"}")).map (·.due) == []

end SeGlobal.Y2026.Consumption

-- B9 statute tests: begin (tobacco 2026 at a large quantity, wrong-number detection)
/- B9: the existing guards (1 000 cigarettes at 5 000 kr, 20 at 69 kr) leave the 1 % part a whole number or below 1 kr.
Lag (2022:155) om tobaksskatt 2 kap. 2 § (law/tobaksskatt_2022_155_kap2_2_gl_b9_20261212.md: "... per styck och 1 procent av
detaljhandelspriset") with förordning (2025:885) 1 § 1 for 2026 (law/sfs2025_885_1_gl_b9_20261212.md: "2 kronor och 8 öre per
styck"): 1 000 000 cigarettes at 987 654 kr -> 2 080 000 + 9 876,54 -> 2 089 876 kr (rounded down). -/
-- provenance: statute (Lag (2022:155) om tobaksskatt 2 kap. 2 §, SFS 2025:885 1 § 1, law/sfs2025_885_1_gl_b9_20261212.md)
#guard SeGlobal.Y2026.Consumption.cigaretteDue2026 { good := .cigarettes, amount := 987654, quantity := 1000000000 } == 2089876
-- B9 statute tests: end
