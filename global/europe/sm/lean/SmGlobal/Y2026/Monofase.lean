import TaxKernel.Global2

/-!
# San Marino 2026: imposta sulle importazioni (monofase), added 1 Dec 2026 (rate cross-check, rc)

San Marino has no VAT in 2026: goods bear the single-stage import tax ("imposta monofase") once, when they enter the
territory (Legge 22 dicembre 1972 n.40). Sources (official texts, Consiglio Grande e Generale and Bollettino Ufficiale):
* Decreto Delegato 22 novembre 2011 n.183 art. 1: "L'aliquota dell'imposta sulle importazioni di cui all'articolo 4 della
  Legge 22 dicembre 1972 n. 40 ... è stabilita nella misura del 17% della base imponibile", from 1 January 2012
  (consigliograndeegenerale.sm/on-line/home/streaming-video-consiglio/documento17046854.html).
* Decreto 2 ottobre 1997 n.108 (consigliograndeegenerale.sm/on-line/home/archivio-leggi-decreti-e-regolamenti/
  documento17022004.html), art. 1: the rate "è ridotta o elevata nella misura stabilita nelle tabelle allegate A, B, C":
  * Tabella A, "Aliquota 2%": 1) fresh milk; 2) butter, cheese; 3)-4) vegetables; 5) pulses; 6) fruit; 7)-9) cereals,
     rice, flours; 11) olive and vegetable oils; 12) margarine; 13) pasta, crackers, rusks, bread and ordinary bakery;
     14) peeled tomatoes; 13bis) infant milk and foods (DD 26.1.2023 n.6); 20)-23) aids and prostheses; 23 ter) feminine
     hygiene (below);
  * Tabella B, "Aliquota 6%": 3)-8) meat, offal, poultry, rabbit and game; 11) yogurt and fermented milk; 12) preserved
     milk; 13) cream; 14)-15) eggs; 16) honey; 50)-51) sausages, salami, meat preparations; 52) fish preparations;
     53) sugars, 92) beet and cane sugar; 55) sugar confectionery; 56)-57) cocoa and chocolate (ordinary packaging);
     58) dietetic preparations; 60) fine bakery, pastry and biscuits; 61)-66) prepared vegetables and fruit, jams;
     67) coffee substitutes, tea extracts; 69) sauces, soups; 87) fish and seafood (except lobster and oysters);
     90) spices; 93) puffed rice, corn flakes; 95) medicines for human and veterinary use; 96) cooked ham;
  * art. 3 e): newspapers, registered periodicals and books bear a fixed tax "di L. 4.000.= per ogni documento" (per import
    document), not the percentage rate.
* Feminine hygiene products ("prodotti assorbenti, tamponi o coppette, destinati alla protezione dell'igiene femminile"):
  Tabella B n. 95 bis (6 %, Legge 23.12.2022 n.171 art. 13 c. 4) until 31 July 2026; Tabella A n. 23 ter (2 %) "sulle
  importazioni poste in essere dal 1° agosto 2026" (Decreto Delegato 27.7.2026 n.98 arts. 1-2, Bollettino Ufficiale
  luglio 2026 doc. III.13, bollettinoufficiale.sm/on-line/RicercaBU?operation=getDocBU&id=e54431a0e32f941616323ba3300c13a32828e853),
  restated by Decreto Delegato 27.10.2026 n.164 (which repeals n.98 and keeps its effects; id=1a5692f313465ff5def0a67d9d7209b971f1efe0).
Model classes: a food line without a `sub` is Tabella A (2 %); a food line with a Tabella B sub (`B6_FOOD_SUBS`) is 6 %;
medicines 6 % (Tabella B n. 95); books and newspapers 0 % ad valorem (the fixed per-document tax is not computed); an
`other` line with sub `feminineHygiene` (or `sanitaryPads`, `tampons`, `menstrualCups`) 6 % to 31 July and 2 % from
1 August 2026 (an undated line is split by days); drinks, clothing, recreation and other goods 17 %. The tax is booked
inside the tax-inclusive price (the statutory base is the import value). Not computed (listed): tobacco, fuels, gas and
electricity (special import tax, Tabella C). Services are outside the import tax.
-/

namespace SmGlobal.Y2026.Monofase
open TaxKernel TaxKernel.Global

def tax : String := "Imposta sulle importazioni (monofase)"

def stdStatute : String :=
  "Legge 22 dicembre 1972 n.40 art. 4; Decreto Delegato 22 novembre 2011 n.183 art. 1-2: 17 % of the taxable base from 1.1.2012 (Consiglio Grande e Generale documento17046854)"

def tabAStatute : String :=
  "Legge 40/1972; Decreto 2 ottobre 1997 n.108 art. 1 and Tabella A (aliquota 2 %: milk, cheese, vegetables, fruit, pulses, cereals, flours, oils, pasta, bread, tomatoes; n. 13bis DD 26.1.2023 n.6)"

def tabBFoodStatute : String :=
  "Legge 40/1972; Decreto 2 ottobre 1997 n.108 art. 1 and Tabella B (aliquota 6 %: meat, poultry, fish, eggs, yogurt, cream, honey, sugar, confectionery, chocolate, fine bakery, preserves, sauces, spices, tea extracts)"

def medStatute : String :=
  "Legge 40/1972; Decreto 2 ottobre 1997 n.108 Tabella B n. 95 (aliquota 6 %: medicinali pronti per l'uso umano e veterinario)"

def pressStatute : String :=
  "Decreto 2 ottobre 1997 n.108 art. 3 e): newspapers, registered periodicals and books bear a fixed tax of L. 4.000 per import document instead of the percentage rate (not attributable to a retail line: 0)"

/-- Tabella B (6 %) food classes a basket line can state as its `sub` -/
def B6_FOOD_SUBS : List String :=
  ["meat", "poultry", "offal", "processedMeat", "cookedHam", "sausages", "fish", "seafood", "eggs", "yogurt", "cream",
   "preservedMilk", "honey", "sugar", "confectionery", "chocolate", "cocoa", "bakery", "pastry", "biscuits", "preserves",
   "jam", "sauces", "soups", "spices", "tea", "breakfastCereals", "dietetic"]

def FEM_SUBS : List String := ["feminineHygiene", "sanitaryPads", "tampons", "menstrualCups"]

def levies : List OriginLevy :=
  [{ tax := tax, goods := [.food], subs := B6_FOOD_SUBS, rateNum := 6, statute := tabBFoodStatute },
   { tax := tax, goods := [.food], rateNum := 2, statute := tabAStatute },
   { tax := tax, goods := [.medicines], rateNum := 6, statute := medStatute },
   { tax := tax, goods := [.books, .newspapers], rateNum := 0, statute := pressStatute },
   -- feminine hygiene is charged by the two dated families below; 0 here keeps it out of the 17 % line
   { tax := tax, goods := [.other], subs := FEM_SUBS, rateNum := 0,
     statute := "feminine hygiene products: see the Tabella B n. 95 bis / Tabella A n. 23 ter lines" },
   { tax := tax, goods := [.nonAlcoholic, .beer, .wine, .spirits, .clothing, .recreation, .other], rateNum := 17,
     statute := stdStatute }]

def family : Family := { originFamily "5112 Imposta sulle importazioni (monofase, 2026)" levies with
  name := "5112 Imposta sulle importazioni (monofase, 2026)" }

def femB : List OriginLevy :=
  [{ tax := tax, goods := [.other], subs := FEM_SUBS, rateNum := 6, validTo := some (TaxKernel.Global.CalDay.ymd 2026 7 31),
     statute := "Decreto 108/1997 Tabella B n. 95 bis (6 %, Legge 23.12.2022 n.171 art. 13 c. 4), to 31 July 2026" }]

def femA : List OriginLevy :=
  [{ tax := tax, goods := [.other], subs := FEM_SUBS, rateNum := 2, validFrom := some (TaxKernel.Global.CalDay.ymd 2026 8 1),
     statute := "Decreto 108/1997 Tabella A n. 23 ter (2 %): Decreto Delegato 27.7.2026 n.98 arts. 1-2 (imports from 1 August 2026), restated by Decreto Delegato 27.10.2026 n.164" }]

def familyFemB : Family := { originFamily "5112 Imposta sulle importazioni (igiene femminile, Tabella B to 31.7.2026)" femB with
  name := "5112 Imposta sulle importazioni (igiene femminile, Tabella B to 31.7.2026)" }
def familyFemA : Family := { originFamily "5112 Imposta sulle importazioni (igiene femminile, Tabella A from 1.8.2026)" femA with
  name := "5112 Imposta sulle importazioni (igiene femminile, Tabella A from 1.8.2026)" }

def families : List Family := [family, familyFemB, familyFemA]

def notComputed : List Good :=
  [.cigarettes, .tobaccoOther, .petrol, .diesel, .heatingOil, .gas, .electricity]

def notes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => notComputed.contains s.good) then
    ["imposta sulle importazioni on tobacco, fuels, gas and electricity not computed (state price lists, special import tax, Tabella C)"] else []) ++
  (if g.consumption.any (fun s => s.good == .books || s.good == .newspapers) then
    ["books and newspapers: the fixed tax of L. 4.000 per import document (Decreto 108/1997 art. 3 e)) is not computed"] else [])

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (fs : List Family) (g : CanonGlobal) : List Int := fs.flatMap fun f => (f.run [] g []).map (·.due)
def line (c : String) : CanonGlobal :=
  gl ("{\"id\":\"sm\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"sm\",\"adults\":[{\"age\":40}]},\"consumption\":[" ++ c ++ "]}")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard dues families (line "{\"good\":\"other\",\"amount\":11700}") == [1700]
#guard dues families (line "{\"good\":\"food\",\"amount\":10200}") == [200]
#guard dues families (line "{\"good\":\"food\",\"sub\":\"meat\",\"amount\":10600}") == [600]
#guard dues families (line "{\"good\":\"medicines\",\"amount\":10600}") == [600]
#guard dues families (line "{\"good\":\"books\",\"amount\":10000}") == [0]
#guard dues families (line "{\"good\":\"restaurants\",\"amount\":10000}") == []
#guard dues families (line "{\"good\":\"other\",\"sub\":\"feminineHygiene\",\"amount\":10600,\"date\":\"2026-07-15\"}") == [0, 600]
#guard dues families (line "{\"good\":\"other\",\"sub\":\"tampons\",\"amount\":10200,\"date\":\"2026-09-15\"}") == [0, 200]

end SmGlobal.Y2026.Monofase
