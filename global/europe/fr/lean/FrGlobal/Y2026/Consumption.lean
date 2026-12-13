import FrGlobal.Sub
import FrGlobal.Consumption
import TaxKernel.WellFormed
import FrGlobal.FamilyIds

/-! # France 2026: 5111 TVA (the excise charges of the 2025 family dropped: grade C)

CGI art. 278 (20 %) unchanged and art. 279 (10 %) amended by loi 2026-103 art. 81 from 1.3.2026: the item changed is the
collection and treatment of household waste (279 h -> 278-0 bis M, 5,5 %), and 278-0 bis B bis (énergie frigorifique)
5,5 % is added (research fr.json entry 1, RESEARCH_ERRATA 2026-11-22, A). Neither is a good the model prices, so the
2025 basket rates hold; 281 octies (2,1 %) and 293 B (franchise) were not re-read (grade B, flagged for companies).
The excises the 2025 family books (cigarettes, beer, wine, spirits) were not read for 2026 (research entries 2-3,
unknown): dropped and listed grade C. Builder 2. -/

namespace FrGlobal.Y2026.Consumption
open TaxKernel TaxKernel.Global

def ev26 : String :=
  "; 2026: CGI 278, 279 (loi 2026-103 art. 81: household waste 10 -> 5,5 % from 1.3.2026, not a modelled good) read in the 2026 text; 281 octies and 293 B not re-read (B)"

def isVat (ch : Charge) : Bool := ch.tax == FrGlobal.Consumption.vat.name

/-- Tab vatclass (1 Dec 2026): CGI art. 278-0 bis A 1° a) gives 5,5 % to food "à l'exception ... des chocolats et de
tous les produits composés contenant du chocolat ou du cacao", but admits "le chocolat, le chocolat de ménage, le chocolat
de ménage au lait, les bonbons de chocolat" (décret 2003-702 annexe); milk chocolate (chocolat au lait) is taxed at
the normal rate (justice.fr / DILA "Taux de TVA des produits alimentaires", 3 Dec 2025: "le chocolat blanc ou au lait
est imposé à un taux normal de 20 %"). A basket line `food` with sub-category `"milkChocolate"` is taken at 20 %. -/
def milkChocolate (s : Spend) (x : SpendX) : Bool := s.good == .food && FrGlobal.FrSub.ofText x.sub == FrGlobal.FrSub.«milkChocolate»

/-- The basket with milk-chocolate lines taken as a standard-rated good (only the 5111 family sees it). -/
def chocolateRelabel (g : CanonGlobal) : CanonGlobal :=
  if (consumptionX g).any (fun (s, x) => milkChocolate s x) then
    { g with consumption := (consumptionX g).map fun (s, x) => if milkChocolate s x then { s with good := .other } else s }
  else g

def chocolateNote (g : CanonGlobal) : String :=
  if (consumptionX g).any (fun (s, x) => milkChocolate s x) then
    "; CGI art. 278-0 bis A 1° a): milk chocolate (line sub-category food/milkChocolate) at the normal rate 20 %"
  else ""

def tva : Family :=
  let f := (FrGlobal.Consumption.families.filter ((·.id == some FrGlobal.FamilyIds.fam5111Tva))).headD
    { name := "5111 TVA", id := some FrGlobal.FamilyIds.fam5111Tva, covers := [], run := fun _ _ _ => [] }
  { f with run := fun a g p => ((f.run a (chocolateRelabel g) p).filter isVat).map fun ch =>
      { ch with statute := ch.statute ++ ev26 ++ chocolateNote g } }

/-- Builder 5 (research reviewer I, c2025/fr.json entry 3): accise sur les énergies 2026. CIBS L. 312-35 as rewritten by
loi 2026-103 art. 71 I 2° (V 3°: from 1.3.2026): gazoles 60,75 €/MWh, carburéacteurs et essences 77,647 €/MWh; the
2025 tariffs (59,40 / 76,826) run to 28.2.2026 (L. 312-35 NOTA). L. 312-36 (art. 71 I 3° a, V 2°): combustibles other
than LPG 10,73 €/MWh from 1.8.2026 to 31.1.2027; the fioul domestique tariff for 1.1-31.7.2026 was not read (not
charged, grade C). Per litre as the 2025 family (diesel and heating oil 10 MWh per 1 000 l; petrol 8,8889 MWh per
1 000 l of SP95-E5, the TEDB 1.1.2025 ratio; grade B). -/
-- validTo is exclusive (kernel: validFrom ≤ date < validTo)
def fuel26 : List ExciseRule :=
  let d := FrGlobal.Consumption.fuelRules
  let st := "; 2026: CIBS L. 312-35 NOTA (2025 tariffs to 28.2.2026)"
  [{ d[0]! with validTo := some (TaxKernel.Global.CalDay.ymd 2026 3 1), statute := d[0]!.statute ++ st },
   { d[0]! with perUnitNum := 6075, perUnitDen := 10000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 3 1), statute := "CIBS L. 312-35 (loi 2026-103 art. 71 I 2°, V 3°: from 1.3.2026): gazoles 60,75 €/MWh = 607,5 € per 1 000 l" },
   { d[1]! with validTo := some (TaxKernel.Global.CalDay.ymd 2026 3 1), statute := d[1]!.statute ++ st },
   { d[1]! with perUnitNum := 6902, perUnitDen := 10000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 3 1), statute := "CIBS L. 312-35 (loi 2026-103 art. 71 I 2°, V 3°: from 1.3.2026): essences 77,647 €/MWh = 690,2 € per 1 000 l of SP95-E5 (TEDB 2025 conversion ratio, B)" },
   { d[2]! with validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 2 1), statute := d[2]!.statute ++ "; January2026 carried forward, 2026 unverified; datedJanuarynormal/ZNI combination not read" },
   { d[2]! with perUnitNum := 1639, perUnitDen := 10000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 2 1), validTo := some (TaxKernel.Global.CalDay.ymd 2026 8 1), statute := "BOI-RES-EAT-000240-20251231 section3: normalfioul10.73EUR/MWh plusmandatoryZNI5.66=16.39 from1Feb2026; CIBSL312-36 (10.73 also1Aug2026-31Jan2027),L312-37-1 (nationalmajorationFeb-Jan). Existing10MWh/1000L conversion retained; specialreductions unpriced" },
   { d[2]! with perUnitNum := 1666, perUnitDen := 10000, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 8 1), validTo := some (TaxKernel.Global.CalDay.ymd 2027 2 1), statute := "CIBSL312-36 (allcombustiblesexceptLPG):10.73EUR/MWh from1Aug2026; L312-37-1 nationalZNImajoration. DGFIP2026publishedtables originalquote:Du01/08/2026au31/01/2027 /16,66; majorationdacciseZNI5,93€ a compterdu01/08/2026. BOFIP240identifiesfiouldomestique amongsamecategories; ordinaryfullytaxedheatinggasoil, existing10MWh/1000L conversion, reliefs separate." }]

def fuelF26 : Family := { FrGlobal.Consumption.fuelF with run := fun _ g _ => exciseRuleCharges fuel26 g }

/-- Builder 5 (research reviewer H2, RESEARCH_ERRATA fr 2, A): the 2026 tariffs from 1.1.2026: beer 8,24 EUR per hl and
% vol, still wine 4,19 EUR per hl, spirits 1 932,42 + 620,47 (cotisation sécurité sociale) = 2 552,89 EUR per hl of
pure alcohol, cigarettes 73,30 EUR per 1 000 + 55 % of the retail price, at least 381,90 EUR per 1 000. Same goods and
structure as the 2025 family's `excise` (TEDB). B10 (12 Dec 2026): every number read in the saved official texts: the
DGDDI tariffs 2026 (`law/douane_droits_alcools_b10_20261212.txt`, "Tarif 2026": "Vins tranquilles ... 4,19 €/hl",
"Bières plus de 2,8 % vol. ... 8,24 €/hl/degré", "Autres alcools ... 1 932,42 €/hlap", cotisation "Alcools titrant
plus de 18 % vol. - Taux plein | Article L245-9 1° du CSS ... 620,47 €/hlap"; the CIBS L. 313-20 tariffs of 2022
indexed under L. 313-19 "ni ... excéder 1,75 %", A. 132-2 2026, `law/legi/`) and the DGDDI circular of 30 July 2026
on tobacco (`law/douane_circ_tabacs_20260730_b10_20261212.txt`: cigarettes "55,00 %", "73,30", minimum "381,90" per
1 000, from 1.1.2026, CIBS L. 314-24 and the arrêté du 24 décembre 2025); anchors in `FrGlobal/Anchors.lean`. -/
def excise26 : Excise :=
  { rates := [
      { good := .cigarettes, name := "Excise duty on cigarettes", perUnitNum := 733, perUnitDen := 10000, adValoremBp := 5500, minNum := 3819, minDen := 10000, statute := "CIBS L. 314-24 tarifs 2026 (from 1.1.2026): 73,30 EUR per 1 000 cigarettes + 55 % of the retail price, at least 381,90 EUR per 1 000 (research H2, A)" },
      { good := .beer, name := "Excise duty on beer", perUnitNum := 824, perUnitDen := 100, onPureAlcohol := true, statute := "CIBS L. 313-19 tarifs 2026: 8,24 EUR per hl and % vol (research H2, A)" },
      { good := .wine, name := "Excise duty on still wine", perUnitNum := 419, perUnitDen := 10000, statute := "CIBS L. 313-19 tarifs 2026: still wine 4,19 EUR per hl (research H2, A)" },
      { good := .spirits, name := "Accise sur les alcools + cotisation sécurité sociale", perUnitNum := 255289, perUnitDen := 10000, onPureAlcohol := true, statute := "CIBS L. 313-19 tarifs 2026: 1 932,42 EUR per hl of pure alcohol; CSS art. L. 245-9: 620,47 EUR (research H2, A)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem excise26_valid : TaxKernel.Global.Excise.wf excise26 = true := by decide

/-- DGDDI circular30July2026, CIBS L314-19,21,22,24: 73,30EUR/1000 +55%retail,
minimum381,90EUR/1000, expressly1Jan-31Dec2026. Keep all fractions through comparison.
The model reports each line in wholeEUR downward; statutory aggregate declaration rounding
illustrated as381,90->382EUR in the circular is not this per-line reporting convention. -/
def cigaretteDue26 (s : Spend) : Int :=
  divR .down (max (pos s.quantity * 733 + pos s.amount * 5500000)
    (pos s.quantity * 3819)) 10000000
def cigaretteCharges26 (g : CanonGlobal) : List Charge :=
  (g.consumption.filter (fun s => s.good == .cigarettes)).map fun s =>
    charge .excise "Excise duty on cigarettes" s.quantity id (fun _ => cigaretteDue26 s)
      (event := "cigarettes") (bearer := .consumer)
      (statute := "CIBSL314-19,21,22,24; DGDDI circular30July2026:73.30EUR/1000+55%retail,minimum381.90EUR/1000,1Jan-31Dec2026; full fraction before model wholeEUR reporting")

/-- B10 (12 Dec 2026, LAW_FIX): the 2026 tariff of a beer or spirit depends on its strength. CIBS L. 313-15
(`law/legi/cibs_L313-15_LEGIARTI000044603543.txt`): "Bières faiblement alcoolisées | Bières de malt ... | Supérieur à
0,5 et inférieur ou égal à 2,8 | Autres bières | Supérieur à 2,8"; L. 313-20 tariffs (2022: 3,85 / 7,70) indexed under
L. 313-19: 2026 "Bières moins de 2,8 % vol. ... 4,12 €/hl/degré" (DGDDI tarifs 2026,
`law/douane_droits_alcools_b10_20261212.txt`). A beer of 0,5 % vol or less is in no fiscal category: no accise. -/
def beerLow26 : ExciseRate :=
  { good := .beer, name := "Excise duty on beer", perUnitNum := 412, perUnitDen := 100, onPureAlcohol := true, statute := "CIBS L. 313-15, L. 313-20 tarifs 2026 (DGDDI): bières faiblement alcoolisées (> 0,5 et <= 2,8 % vol) 4,12 EUR per hl and % vol" }

/-- B10 (12 Dec 2026, LAW_FIX): CSS art. L. 245-7 (`law/legi/css_L245-7_LEGIARTI000048834648.txt`): "une cotisation
perçue sur les boissons alcooliques d'une teneur en alcool supérieure à 18 %"; a spirit of 18 % vol or less pays the
accise alone, "Autres alcools ... 1 932,42 €/hlap" (DGDDI tarifs 2026). The 2025 family (`spiritDue2025`) already drew
this line; the H2 rates had charged 620,47 €/hlap on every spirit. -/
def spiritsNoCss26 : ExciseRate :=
  { good := .spirits, name := "Accise sur les alcools + cotisation sécurité sociale", perUnitNum := 193242, perUnitDen := 10000, onPureAlcohol := true, statute := "CIBS L. 313-20 tarifs 2026 (DGDDI): alcools 1 932,42 EUR per hl of pure alcohol; no cotisation sécurité sociale at 18 % vol or less (CSS L. 245-7)" }

/-- The 2026 tariff record for one basket line: by strength for beer and spirits (see `beerLow26`, `spiritsNoCss26`),
`excise26` otherwise. -/
def rate26For (s : Spend) : Excise :=
  if s.good == .beer && s.abvBp ≤ 50 then { rates := [] }
  else if s.good == .beer && s.abvBp ≤ 280 then { rates := [beerLow26] }
  else if s.good == .spirits && s.abvBp ≤ 1800 then { rates := [spiritsNoCss26] }
  else excise26

def excise26F : Family :=
  { name := "5121 accises (alcools, cigarettes) 2026", covers := [.excise], run := fun _ g _ => ((g.consumption.filter (fun s => s.good != .cigarettes)).flatMap fun s => (rate26For s).charges [s]) ++ cigaretteCharges26 g }

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let fam := (FrGlobal.Consumption.families.filter ((·.id == some FrGlobal.FamilyIds.fam5111Tva)))
  ((fam.flatMap fun f => f.run args g []).filter (fun ch => !isVat ch && !(excise26.charges g.consumption).any (·.tax == ch.tax))).map (fun ch => ch.tax) |>.eraseDups.map
    (fun t => s!"5121 {t}: 2026 not modelled (grade C)")
  ++ (if g.consumption.any (fun s => s.good == .petrol || s.good == .diesel || s.good == .heatingOil) then ["5121 FR 2026: accise sur les énergies at the national tariff; regional majorations (L. 312-39, L. 312-40), SP95-E10 / E85 tariffs not charged; Januaryfiouldomestique retains2025rate,carried forward,2026unverified; February-July normal10.73plusmandatoryZNI5.66=16.39, Augustonward normal10.73plusZNI5.93=16.66 read fromDGFIP2026tables/CIBS; nationalmajoration applies toordinarytaxedheatingfuel; specialreduceduses notpriced; per-litre conversion as the TEDB (B)"] else [])
  ++ (if g.entity == .company && !g.company.sales.isEmpty then ["5111 TVA 2026: franchise (CGI 293 B) not re-read for 2026; the 2025 threshold applied"] else [])

-- builder 5 guards: 1 000 l at the event date; the 2025 family on the same quantity
open FrGlobal.Consumption in
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard fuelDue [fuelF26] (fuelG "diesel" 1000000 "2026-07-01") == 607
#guard FrGlobal.Consumption.fuelDue [fuelF26] (FrGlobal.Consumption.fuelG "diesel" 1000000 "2026-02-28") == 594
#guard FrGlobal.Consumption.fuelDue [fuelF26] (FrGlobal.Consumption.fuelG "petrol" 1000000 "2026-03-01") == 690
#guard FrGlobal.Consumption.fuelDue [fuelF26] (FrGlobal.Consumption.fuelG "petrol" 1000000 "2026-01-15") == 682
#guard FrGlobal.Consumption.fuelDue [fuelF26] (FrGlobal.Consumption.fuelG "heatingOil" 1000000 "2026-08-01") == 166
#guard FrGlobal.Consumption.fuelDue [fuelF26] (FrGlobal.Consumption.fuelG "heatingOil" 1000000 "2026-07-31") == 163
#guard FrGlobal.Consumption.fuelDue [FrGlobal.Consumption.fuelF] (FrGlobal.Consumption.fuelG "diesel" 1000000 "2025-12-31") == 594

-- H2 guards (builder 5): the 2025 cases of FrGlobal.Consumption at the 2026 tariffs
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard excise26.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 2823
#guard FrGlobal.Consumption.excise.duty { good := .cigarettes, amount := 5000, quantity := 1000000 } == 2822
#guard excise26.duty { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } == 1021
#guard excise26.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 41
#guard excise26.duty { good := .wine, amount := 800, quantity := 100000, abvBp := 1200 } == 4
#guard excise26.duty { good := .cigarettes, amount := 100, quantity := 1000000 } == 381

-- tab vatclass: milk chocolate at 20 %, dark chocolate (food) at 5,5 %
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard milkChocolate { good := .food, amount := 100 } { sub := "milkChocolate" } == true
#guard milkChocolate { good := .food, amount := 100 } {} == false
#guard FrGlobal.Consumption.vat.embedded { good := .other, amount := 120 } == 20
#guard FrGlobal.Consumption.vat.embedded { good := .food, amount := 1055 } == 55

-- B10 statute tests: begin (2026 tariffs on large quantities; expected values by hand (exact fractions) from the saved
-- official texts, not the model's output; quantity in thousandths of a litre / of a cigarette, amounts in euros; the
-- non-round cases have a fraction below 0,50 EUR so that they hold under rounding down and to the nearest euro)
section B10Excise
private def b10s (good : Good) (litres abvBp : Int) : Spend := { good := good, amount := 0, quantity := litres * 1000, abvBp := abvBp }
private def b10due (s : Spend) : Int := (rate26For s).duty s
-- provenance: statute (CIBS L. 313-15 and L. 313-20 indexed under L. 313-19, DGDDI tarifs 2026 law/douane_droits_alcools_b10_20261212.txt: "Bières plus de 2,8 % vol." 8,24 / "Bières moins de 2,8 % vol." 4,12 €/hl/degré, categories > 0,5 / <= 2,8 / > 2,8 % vol): 1 000 000 l = 10 000 hl at 5 / 8 / 2,81 / 2,8 / 0,51 / 0,5 % vol -> 412 000 / 659 200 / 231 544 / 115 360 / 21 012 / 0; 987 650 l at 2,81 / 2,8 % -> 228 684,43 / 113 935,30
#guard [b10due (b10s .beer 1000000 500), b10due (b10s .beer 1000000 800), b10due (b10s .beer 1000000 281), b10due (b10s .beer 1000000 280), b10due (b10s .beer 1000000 51), b10due (b10s .beer 1000000 50)] == [412000, 659200, 231544, 115360, 21012, 0]
#guard [b10due (b10s .beer 987650 281), b10due (b10s .beer 987650 280)] == [228684, 113935]
-- provenance: statute (CIBS L. 313-20 indexed, DGDDI tarifs 2026 law/douane_droits_alcools_b10_20261212.txt: "Vins tranquilles ... 4,19 €/hl"): 1 000 000 l -> 41 900
#guard b10due (b10s .wine 1000000 1200) == 41900
-- provenance: statute (CIBS L. 313-20 indexed: "Autres alcools ... 1 932,42 €/hlap"; CSS L. 245-7 "supérieure à 18 %" and L. 245-9 1° 620,47 €/hlap, DGDDI tarifs 2026 law/douane_droits_alcools_b10_20261212.txt, law/legi/css_L245-7_LEGIARTI000048834648.txt): 1 000 000 l at 40 / 18,01 / 18 / 15 % vol = 4 000 / 1 801 / 1 800 / 1 500 hlap -> 10 211 560 / 4 597 754,89 / 3 478 356 / 2 898 630; 987 650 l at 40 / 18 % -> 10 085 447,23 / 3 435 398,30
#guard [b10due (b10s .spirits 1000000 4000), b10due (b10s .spirits 1000000 1801), b10due (b10s .spirits 1000000 1800), b10due (b10s .spirits 1000000 1500)] == [10211560, 4597754, 3478356, 2898630]
#guard [b10due (b10s .spirits 987650 4000), b10due (b10s .spirits 987650 1800)] == [10085447, 3435398]
-- provenance: statute (CIBS L. 314-24 with the arrêté du 24 décembre 2025, DGDDI circular of 30 July 2026 law/douane_circ_tabacs_20260730_b10_20261212.txt: cigarettes "55,00 %" of the retail price + "73,30" €, at least "381,90" € per 1 000): 1 000 000 cigarettes sold for 600 000 / 400 000 € -> 403 300 / minimum 381 900; 1 234 567 for 755 915 / 500 000 € -> 506 247,01 / minimum 471 481,14
#guard [cigaretteDue26 { good := .cigarettes, amount := 600000, quantity := 1000000000 }, cigaretteDue26 { good := .cigarettes, amount := 400000, quantity := 1000000000 }] == [403300, 381900]
#guard [cigaretteDue26 { good := .cigarettes, amount := 755915, quantity := 1234567000 }, cigaretteDue26 { good := .cigarettes, amount := 500000, quantity := 1234567000 }] == [506247, 471481]
end B10Excise
-- B10 statute tests: end

-- O2D statute tests (13 Dec 2026): cigarettes 2026, quantity in thousandths of a cigarette, amount in EUR
-- provenance: official-example (DGDDI circular 30 July 2026, law/douane_circ_tabacs_20260730_b10_20261212.txt, D: « Pour 1 000 cigarettes vendues à 525 € »: « 525 € x 55 % = 288,75 € », « tarif de l'accise est de 73,30 € », « minimum de perception est de 381,90 € » -> « égal au minimum de perception, soit 381,90 € »; model floors to whole EUR: 381)
#guard cigaretteDue26 { good := .cigarettes, amount := 525, quantity := 1000000 } == 381
-- provenance: statute (same circular, CIBS L. 314-24 2026: 73,30 €/1 000 + 55 %, minimum 381,90 €/1 000)
-- 12 345 cigarettes at 8 641 €: 0,55*8641 = 4752,55; 12,345*73,30 = 904,8885; sum 5657,4385 > minimum 12,345*381,90 = 4714,5555 -> 5657
#guard cigaretteDue26 { good := .cigarettes, amount := 8641, quantity := 12345000 } == 5657
-- 12 345 cigarettes at 1 000 €: 550 + 904,8885 = 1454,8885 < minimum 4714,5555 -> 4714
#guard cigaretteDue26 { good := .cigarettes, amount := 1000, quantity := 12345000 } == 4714
-- 1 cigarette at 98 765 432 €: 0,55*98765432 = 54320987,6 + 0,0733 -> 54320987 (pins the 55 % factor exactly)
#guard cigaretteDue26 { good := .cigarettes, amount := 98765432, quantity := 1000 } == 54320987

end FrGlobal.Y2026.Consumption
