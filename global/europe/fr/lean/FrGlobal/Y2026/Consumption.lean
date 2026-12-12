import FrGlobal.Consumption
import TaxKernel.WellFormed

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
def milkChocolate (s : Spend) (x : SpendX) : Bool := s.good == .food && x.sub == "milkChocolate"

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
  let f := (FrGlobal.Consumption.families.filter (·.name == "5111 TVA")).headD
    { name := "5111 TVA", covers := [], run := fun _ _ _ => [] }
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
  [{ d[0]! with validTo := "2026-03-01", statute := d[0]!.statute ++ st },
   { d[0]! with perUnitNum := 6075, perUnitDen := 10000, validFrom := "2026-03-01", statute := "CIBS L. 312-35 (loi 2026-103 art. 71 I 2°, V 3°: from 1.3.2026): gazoles 60,75 €/MWh = 607,5 € per 1 000 l" },
   { d[1]! with validTo := "2026-03-01", statute := d[1]!.statute ++ st },
   { d[1]! with perUnitNum := 6902, perUnitDen := 10000, validFrom := "2026-03-01", statute := "CIBS L. 312-35 (loi 2026-103 art. 71 I 2°, V 3°: from 1.3.2026): essences 77,647 €/MWh = 690,2 € per 1 000 l of SP95-E5 (TEDB 2025 conversion ratio, B)" },
   { d[2]! with validFrom := "2026-01-01", validTo := "2026-02-01", statute := d[2]!.statute ++ "; January2026 carried forward, 2026 unverified; datedJanuarynormal/ZNI combination not read" },
   { d[2]! with perUnitNum := 1639, perUnitDen := 10000, validFrom := "2026-02-01", validTo := "2026-08-01", statute := "BOI-RES-EAT-000240-20251231 section3: normalfioul10.73EUR/MWh plusmandatoryZNI5.66=16.39 from1Feb2026; CIBSL312-36 (10.73 also1Aug2026-31Jan2027),L312-37-1 (nationalmajorationFeb-Jan). Existing10MWh/1000L conversion retained; specialreductions unpriced" },
   { d[2]! with perUnitNum := 1666, perUnitDen := 10000, validFrom := "2026-08-01", validTo := "2027-02-01", statute := "CIBSL312-36 (allcombustiblesexceptLPG):10.73EUR/MWh from1Aug2026; L312-37-1 nationalZNImajoration. DGFIP2026publishedtables originalquote:Du01/08/2026au31/01/2027 /16,66; majorationdacciseZNI5,93€ a compterdu01/08/2026. BOFIP240identifiesfiouldomestique amongsamecategories; ordinaryfullytaxedheatinggasoil, existing10MWh/1000L conversion, reliefs separate." }]

def fuelF26 : Family := { FrGlobal.Consumption.fuelF with run := fun _ g _ => exciseRuleCharges fuel26 g }

/-- Builder 5 (research reviewer H2, RESEARCH_ERRATA fr 2, A): the 2026 tariffs from 1.1.2026: beer 8,24 EUR per hl and
% vol, still wine 4,19 EUR per hl, spirits 1 932,42 + 620,47 (cotisation sécurité sociale) = 2 552,89 EUR per hl of
pure alcohol, cigarettes 73,30 EUR per 1 000 + 55 % of the retail price, at least 381,90 EUR per 1 000. Same goods and
structure as the 2025 family's `excise` (TEDB). -/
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

def excise26F : Family :=
  { name := "5121 accises (alcools, cigarettes) 2026", covers := [.excise], run := fun _ g _ => excise26.charges (g.consumption.filter (fun s => s.good != .cigarettes)) ++ cigaretteCharges26 g }

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  let fam := (FrGlobal.Consumption.families.filter (·.name == "5111 TVA"))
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

end FrGlobal.Y2026.Consumption
