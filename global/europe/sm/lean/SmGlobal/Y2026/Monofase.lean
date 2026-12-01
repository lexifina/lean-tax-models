import TaxKernel.Global2

/-!
# San Marino 2026: imposta sulle importazioni (monofase), added 1 Dec 2026 (rate cross-check, rc)

San Marino has no VAT in 2026: goods bear the single-stage import tax ("imposta monofase") once, when they enter the
territory (Legge 22 dicembre 1972 n.40). The 2025 model had no consumption family. Sources (Consiglio Grande e Generale,
official texts):
* Decreto Delegato 22 novembre 2011 n.183 art. 1: "L'aliquota dell'imposta sulle importazioni di cui all'articolo 4 della
  Legge 22 dicembre 1972 n. 40 e successive modifiche ed integrazioni è stabilita nella misura del 17% della base
  imponibile", art. 2: from 1 January 2012 (ratified 22.12.2011, delibera n.1)
  (consigliograndeegenerale.sm/on-line/home/streaming-video-consiglio/documento17046854.html).
* Decreto Delegato 26 gennaio 2023 n.6 adds n. 13bis (infant milk and foods, nappies) to the "Tabella A allegata al
  Decreto 2 ottobre 1997 n. 108"; its relazione (Segreteria di Stato Finanze e Bilancio) states "viene prevista
  l'aliquota monofase al 2%" for them (documento17137375.html, documento17137350.html); Decreto Delegato 10 agosto 2023
  n.118 adds n. 23bis to Tabella A (documento17140963.html).
* Tabella A, the 2 % list, holds the basic foods and the medicines; Tabella B is the 6 % list (GiornaleSM, 28 Oct 2026,
  reporting the Segreteria di Stato per le Finanze decree that moved feminine hygiene products from Tabella B to A).
Model classes: food and medicines at the Tabella A 2 %; drinks, clothing, recreation goods and other goods at 17 %. The
tax is booked inside the tax-inclusive price (the statutory base is the import value: margins after import are not known).
Not computed (listed): tobacco (state price lists), fuels, gas and electricity (special import tax and Tabella C), books and
newspapers (their table is not established here), and foods of Tabella B (6 %), not distinguished from Tabella A.
Services are outside the import tax.
-/

namespace SmGlobal.Y2026.Monofase
open TaxKernel TaxKernel.Global

def tax : String := "Imposta sulle importazioni (monofase)"

def stdStatute : String :=
  "Legge 22 dicembre 1972 n.40 art. 4; Decreto Delegato 22 novembre 2011 n.183 art. 1-2: 17 % of the taxable base from 1.1.2012 (Consiglio Grande e Generale documento17046854)"

def tabAStatute : String :=
  "Legge 40/1972 and Decreto 2 ottobre 1997 n.108 Tabella A: 2 % (basic foods, medicines; DD 26 gennaio 2023 n.6 and its relazione: 'aliquota monofase al 2%' for Tabella A goods; DD 10 agosto 2023 n.118)"

def levies : List OriginLevy :=
  [{ tax := tax, goods := [.food, .medicines], rateNum := 2, statute := tabAStatute },
   { tax := tax, goods := [.nonAlcoholic, .beer, .wine, .spirits, .clothing, .recreation, .other], rateNum := 17,
     statute := stdStatute }]

def family : Family := { originFamily "5112 Imposta sulle importazioni (monofase, 2026)" levies with
  name := "5112 Imposta sulle importazioni (monofase, 2026)" }

def notComputed : List Good :=
  [.cigarettes, .tobaccoOther, .petrol, .diesel, .heatingOil, .gas, .electricity, .books, .newspapers]

def notes (g : CanonGlobal) : List String :=
  (if g.consumption.any (fun s => notComputed.contains s.good) then
    ["imposta sulle importazioni on tobacco, fuels, gas, electricity, books and newspapers not computed (state price lists, special import tax, Tabella C; table of books not established)"] else []) ++
  (if g.consumption.any (fun s => s.good == .food) then
    ["food is taken at the Tabella A 2 %; foods of Tabella B (6 %) are not distinguished"] else [])

def gl (s : String) : CanonGlobal :=
  match Lean.Json.parse s with
  | .ok j => match parseGlobal j with | .ok g => g | .error _ => default
  | .error _ => default
def dues (g : CanonGlobal) : List Int := (family.run [] g []).map (·.due)

#guard dues (gl "{\"id\":\"sm\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"sm\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"other\",\"amount\":11700}]}") == [1700]
#guard dues (gl "{\"id\":\"sm\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"sm\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"food\",\"amount\":10200}]}") == [200]
#guard dues (gl "{\"id\":\"sm\",\"schema\":\"global/2.0\",\"year\":2026,\"household\":{\"id\":\"sm\",\"adults\":[{\"age\":40}]},\"consumption\":[{\"good\":\"restaurants\",\"amount\":10000}]}") == []

end SmGlobal.Y2026.Monofase
