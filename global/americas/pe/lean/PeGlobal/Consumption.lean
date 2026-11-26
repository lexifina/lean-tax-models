import PeGlobal.Pit
import TaxKernel.Global2

/-!
# Peru 2025: IGV (5111); IPM and ISC (5121) unsupported

Source: TUO de la Ley del IGV e ISC (D.S. 055-99-EF), SUNAT legislation pages fetched 2026-11-21, which
carry each amendment with its dates.
* **art. 17** (Capítulo V): "La tasa del impuesto es 16%" (Ley 29666, from 1.3.2011); the 14 % of Ley 32387 (published
  16.6.2025) applies "progresivamente" from 1 January 2026 (its art. 2: "a partir del 1 de enero de 2026"): 2025 is 16 %.
* **Apéndice I** (exonerated goods: fresh foods, the basket's food line read as these, flagged) and **Apéndice II**
  (exonerated services: education, public passenger transport, interest and other financial services).
* ISC (Título II, Apéndices III-IV): fixed amounts per unit set by ministerial resolution, not
  read: unsupported.
* **Impuesto de Promoción Municipal** (FT review 2026-11-21): Ley de Tributación Municipal, D. Leg. 776 (1993), as
  published (leyes.congreso.gob.pe `00776.pdf`, scan), **art. 76**: "El Impuesto de
  Promoción Municipal grava con una tasa del 2% las operaciones afectas al régimen del Impuesto General a las Ventas y
  se rige por sus mismas normas". The basket's prices include both: one 5111 charge at 16 % + 2 % = 18 % of the price
  before tax, with the IGV's exonerations (the same norms). the 1993 text (the TUO D.S. 156-2004-EF, which
  keeps the article, not read).

**Revision of 2026-11-21, ISC:** SUNAT's texts of the Nuevo Apéndice IV of the TUO (fetched 2026-11-21, literal A updated to 13.9.2024). Literal B (monto fijo), the current rows: cervezas 0,047 % UIT per litre from 1.7.2024 (D.S. 115-2024-EF); cigarettes S/ 0,36 per cigarette (R.M. 021-2022-EF/15); pisco S/ 2,27 per litre. Literal C: beer excluded (D.S. 092-2013-EF); cigarettes excluded (D.S. 004-2010-EF). Literal D ("el mayor valor que resulte de comparar"): wines and other alcoholic liquids by strength, S/ 1,25 or 20 % (to 6°), S/ 2,50 or 25 % (6°-12°), S/ 2,70 or 30 % (12°-20°), more than 20° S/ 3,63 (R.M. 021-2022-EF/15) or 40 %; beer's heading excluded from literal D (D.S. 181-2019-EF). UIT 2025 S/ 5.350. for the rows read; fuels (Apéndice III text dated 3.4.2022) stay C.
-/

namespace PeGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon PeGlobal

def vat : Vat :=
  { name := "Impuesto General a las Ventas + Impuesto de Promoción Municipal", standard := 1800,
    classOf := fun gd => match gd with
      | .food | .education | .transport | .financial | .books | .rent => .exempt
      | _ => .standard }

def vatStatute : String := "TUO Ley del IGV art. 17 (16 % in 2025), Apéndices I, II; D. Leg. 776 art. 76 (IPM 2 %)"

/-- OfficialSUNAT IGV1/2a,r/3c/5/7/17andAppendixII2/4/5,2025.
The Article2r wording afterLaw32211/2024 is read; 2026Law32549 is excluded.
Art7 previouswording(L31651) maintainsAppendixexemptionsuntil31December2025.
IPM2% fromofficial2004TUO76; SUNAT17 quotesLaw32387progressivechangesstarting
1January2026. Total2025VAT18%; no2026rate extrapolation.
Businesspropertylease taxed evenresidential,nonbusiness1st/2ndcategorylease
onlyconsumerbasket. PublicroadpassengerandLimaCallaomasssystem exempt;
ordinaryair/rail/touristcharter taxed. Qualifiedlivecultureandpublicuniversity
canteens exempt;listedfinancialinstitutioncreditincome exempt,ordinary
nonfinancialcorporate credit not. Noinputcredits/ISCbase/specialregions/NRUS.
Restaurantreducedstatus andeducationalannexdetails needseparateprimarywork.
Legacycoarse route remains when no explicit PE scope is selected. -/
def peDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def peLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := strField raw "date"
  if date == "" then strField g.raw "date" else date

def peRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "peOrdinaryDomestic" | .food, "peNonExoneratedFoodNoIsc"
  | .rent, "peBusinessPropertyLease" | .education, "peOrdinaryCorporateTrainingNoExemption"
  | .transport, "peDomesticAirPassenger" | .transport, "peDomesticRailOutsideLimaCallaoSystem"
  | .transport, "peTouristCharterVehicle" | .financial, "peOrdinaryNonFinancialCorporateLoan"
  | .recreation, "peOrdinaryNonExemptEvent" => some 1800
  | .transport, "peDomesticPublicRoadPassenger" | .transport, "peLimaCallaoElectricMassTransit"
  | .financial, "peQualifyingBankCreditIncome" | .recreation, "peMinistryQualifiedLiveCulturalEvent"
  | .restaurants, "pePublicUniversityCanteen" | .rent, "peFirstSecondCategoryLease" => some 0
  | _, _ => none

def peDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !peDate date || value < 0 then none else
  do
    let bp ← peRate good (strField raw "sub")
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def peScopedStatute : String := "TUOIGVarts1/2(a,r)/3(c)/5/7/17;AppendixII2/4/5;2025IGV16%+IPM2%TUO156-2004-EF76;L31651/L32211/L32387transitionfrom2026; https://www.sunat.gob.pe/legislacion/igv/ley/capitul1.pdf ; https://www.sunat.gob.pe/legislacion/igv/ley/apendice2.pdf ; https://diariooficial.elperuano.pe/Normas/obtenerDocumento?idNorma=29"

def peBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => x.sub.startsWith "pe"

def peBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField g.raw "consumption"
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    peDue s.good line (peLineDate line g) s.amount true

def peBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && peDate (strField g.raw "date")
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (peBasketAmounts g).all (·.isSome)

def peBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !peBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !peBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((peBasketAmounts g).map (·.getD 0)))
      (event := "basket") (bearer := .consumer) (statute := peScopedStatute)]

def peRegime (g : CanonGlobal) : String := strField (g.raw.getObjValD "company") "vatRegime"
def peBusinessActive (g : CanonGlobal) : Bool := (peRegime g).startsWith "pe"

def peBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := arrField (g.raw.getObjValD "company") "sales"
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    peDue s.good line (peLineDate line g) s.net false

def peBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD "company"
  g.year == 2025 && peDate (strField g.raw "date") && peRegime g == "peOrdinary2025"
  && g.company.inputs.isEmpty && intField co "inputVat" 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (peBusinessAmounts g).all (·.isSome)
  && (arrField co "sales").all (fun line => strField line "sub" != "peFirstSecondCategoryLease")

def peBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !peBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !peBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((peBusinessAmounts g).map (·.getD 0)))
    (event := "supplies") (bearer := .consumer) (statute := peScopedStatute)]

def vatF : Family :=
  { name := "Impuesto General a las Ventas + Impuesto de Promoción Municipal", covers := [.vat],
    run := fun _ g _ => peBasket g ++ peBusiness g }


/-- Literal D: the higher of S/ `mn`/100 per litre (monto fijo, as the rule's minimum) and `adv` al valor on the producer's value
before ISC and IGV (18 % inside the consumer price); strength band `lo < abv ≤ hi`. -/
def iscD (good : Good) (lo hi mn adv : Int) (lit : String) : ExciseRule :=
  { good, name := "Impuesto Selectivo al Consumo", adValoremBp := adv, valueBase := .beforeTax, vatBp := 1800,
    minNum := mn, minDen := 100, minAbvBp := lo, maxAbvBp := hi, statute := "TUO Ley del IGV e ISC, Nuevo Apéndice IV literal D (D.S. 093-2018-EF, D.S. 181-2019-EF; > 20°: R.M. 021-2022-EF/15): the higher of the monto fijo and the rate al valor, " ++ lit }

def isc : List ExciseRule :=
  [{ good := .cigarettes, name := "Impuesto Selectivo al Consumo (cigarrillos)", perUnitNum := 36, perUnitDen := 100,
     statute := "TUO Ley del IGV e ISC, Nuevo Apéndice IV literal B (SUNAT text): S/ 0,36 per cigarette (R.M. 021-2022-EF/15)" },
   { good := .beer, name := "Impuesto Selectivo al Consumo (cervezas)", perUnitNum := 25145, perUnitDen := 10000,
     statute := "TUO Ley del IGV e ISC, Nuevo Apéndice IV literal B (SUNAT text): 0,047 % UIT per litre from 1.7.2024 (D.S. 115-2024-EF); UIT 2025 S/ 5.350 -> S/ 2,5145" },
   iscD .wine 0 600 125 2000 "0° hasta 6°: S/ 1,25 per litre or 20 %",
   iscD .wine 600 1200 250 2500 "más de 6° hasta 12°: S/ 2,50 per litre or 25 %",
   iscD .wine 1200 2000 270 3000 "más de 12° hasta 20°: S/ 2,70 per litre or 30 %",
   iscD .wine 2000 100000 363 4000 "más de 20°: S/ 3,63 per litre or 40 %",
   iscD .wine (-1) 100000 270 3000 "más de 12° hasta 20°: S/ 2,70 per litre or 30 % (strength not given)",
   iscD .spirits 0 600 125 2000 "0° hasta 6°: S/ 1,25 per litre or 20 %",
   iscD .spirits 600 1200 250 2500 "más de 6° hasta 12°: S/ 2,50 per litre or 25 %",
   iscD .spirits 1200 2000 270 3000 "más de 12° hasta 20°: S/ 2,70 per litre or 30 %",
   iscD .spirits 2000 100000 363 4000 "más de 20°: S/ 3,63 per litre or 40 %",
   iscD .spirits (-1) 100000 363 4000 "más de 20°: S/ 3,63 per litre or 40 % (strength not given)"]

/-- RM012-2025-EF/15 solearticle andAnnexB cigarette row:0.38PENperstick fromdayafterpublication18January2025, i.e.19January; earlier0.36 maintaineduntil18January; annualundatedlines use existingdayallocation; https://busquedas.elperuano.pe/dispositivo/NL/2363319-1 -/
def cigaretteRules2025 : List ExciseRule :=
  [{ (isc.head!) with validTo := "2025-01-19" },
   { (isc.head!) with
       perUnitNum := 38
       validFrom := "2025-01-19"
       statute := "RM012-2025-EF/15 solearticle/AnnexB:0.38PENpercigarette from19January2025; https://busquedas.elperuano.pe/dispositivo/NL/2363319-1" }]

def iscF : Family :=
  { (exciseRuleFamily "Impuesto Selectivo al Consumo" isc (firstOnly := true)) with
    run := fun _ g _ =>
      let rules := if g.year == 2025 then
        cigaretteRules2025 ++ isc.filter (fun r => r.good != .cigarettes)
        else isc
      exciseRuleCharges rules g (firstOnly := true) }

/-! 2025 fix (research entry 3): ISC al valor of Nuevo Apendice IV literal A on sugared drinks
(partidas 2202.10, 2202.91, 2202.99: 12 % up to 0,5 g of sugar per 100 ml, 17 % above 0,5 and below 5 g, 25 % from 5 g)
and on other tobacco (cigars, cigarillos, other manufactured tobacco: 50 %), on the sale value before ISC and IGV
(18 % inside the consumer price; `.beforeTax`, as literal D). SUNAT consolidated text only. A drinks line is
taxed when it gives its sugar or a soft-drink sub-category; heated tobacco (S/ 0,32 per unit from 19.1.2025, R.M.
012-2025-EF/15) is not distinguished from other tobacco; fuels (Apendice III) stay incomplete. -/
def iscA (good : Good) (adv : Int) (lit : String) : ExciseRule :=
  { good, name := "Impuesto Selectivo al Consumo (" ++ lit ++ ")", adValoremBp := adv, valueBase := .beforeTax, vatBp := 1800,
    statute := "TUO Ley del IGV e ISC, Nuevo Apendice IV literal A (SUNAT text updated to 13.9.2024; no later decree read): " ++ lit ++ s!" {adv / 100} % al valor" }
def drink12 : ExciseRule := iscA .nonAlcoholic 1200 "bebidas, hasta 0,5 g de azucar por 100 ml"
def drink17 : ExciseRule := iscA .nonAlcoholic 1700 "bebidas, mas de 0,5 g y menos de 5 g de azucar por 100 ml"
def drink25 : ExciseRule := iscA .nonAlcoholic 2500 "bebidas, 5 g o mas de azucar por 100 ml"
def otherTobacco : ExciseRule := iscA .tobaccoOther 5000 "cigarros, cigarritos y demas tabaco elaborado"
def drinkSubs : List String := ["softDrinks", "sweetenedDrinks", "energyDrinks", "cola"]
def drinkTaxed (x : SpendX) : Bool := 0 < x.sugarMg100ml || drinkSubs.contains x.sub
def drinkRule (x : SpendX) : ExciseRule :=
  if x.sugarMg100ml ≤ 500 then drink12 else if x.sugarMg100ml < 5000 then drink17 else drink25
def isc3F : Family :=
  { name := "5121 ISC (bebidas azucaradas, otros tabacos)", covers := [.excise],
    run := fun _ g _ =>
      (consumptionX g).filterMap (fun (s, x) => if s.good == .nonAlcoholic && drinkTaxed x then some ((drinkRule x).toCharge g.year s x) else none)
      ++ exciseRuleCharges [otherTobacco] g }
def isc3Notes (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "ISC on fuels (Nuevo Apendice III: the SUNAT text is updated only to 3.4.2022; later decrees not read): not charged (incomplete)"
  ++ when (g.consumption.any fun s => s.good == .nonAlcoholic) "ISC on sugared drinks (literal A, SUNAT text): charged on drinks lines that give their sugar per 100 ml or a soft-drink sub-category; other drinks lines (water, juices) taken as outside partidas 2202.10/2202.91/2202.99"
  ++ when (g.consumption.any fun s => s.good == .tobaccoOther) "ISC on other tobacco (literal A, 50 %): heated tobacco units (S/ 0,32 each from 19.1.2025, R.M. 012-2025-EF/15) not distinguished"

def families : List Family := [vatF, iscF, isc3F]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G): Constitución art. 74: \"Los tributos se crean, modifican o derogan, o se establece una exoneración, exclusivamente por ley o decreto legislativo\". no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: TUO Ley del IGV e ISC art. 17, Apéndices I-II; TUO Ley del IGV e ISC Título II; TUO LIR art. 55 (29,5 %); TUO LIR art. 56 a), d), e), f); 1.x model (see its summary.json); LIR TUO arts. 2, 21.1, 36, 52-A)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if (peBasketActive g && !peBasketReady g) || (peBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !peBusinessReady g) then
    ["5111 incomplete: explicitqualified2025domesticsupplies required; unknownproducts/dates,inputcredits,exports,specialregions andnonbusinessrentalcompanies requireadditionalfacts"] else []) ++
  when (!g.consumption.isEmpty) "IPM (D. Leg. 776 art. 76) from the 1993 text; food read as the exonerated fresh foods of Apéndice I; rent of housing by non-business owners taken as outside the IGV"
  ++ isc3Notes g
  ++ when (g.consumption.any fun s => s.good == .wine || s.good == .spirits) "ISC literal D: the al valor base (producer's sale value) read from the consumer price net of IGV (upper bound); wine without a strength taken as 12°-20°, spirits as over 20°; pisco (S/ 2,27 per litre, literal B) not distinguished from other spirits"

#guard vat.embedded { good := .clothing, amount := 1180 } == 180
#guard vat.embedded { good := .food, amount := 1180 } == 0
-- art. 17 16 % + D. Leg. 776 art. 76 2 %: 18 % on the price before tax
#guard vat.embedded { good := .clothing, amount := 1179 } == 179
-- 20 cigarettes: S/ 7,20; 10 litres of beer: S/ 25,145
#guard (isc.head!.dutyOn { good := .cigarettes, amount := 20, quantity := 20000 } {}) == 7
#guard ((isc.filter (·.appliesTo 2025 { good := .beer, amount := 80, quantity := 10000 } {})).map (·.dutyOn { good := .beer, amount := 80, quantity := 10000 } {})) == [25]
-- 1 litre of spirits at 40 % for S/ 118: 100 net of IGV, 71 before ISC, 40 % = 28 > S/ 3,63
#guard ((isc.filter (·.appliesTo 2025 { good := .spirits, amount := 118, quantity := 1000, abvBp := 4000 } {})).map (·.dutyOn { good := .spirits, amount := 118, quantity := 1000, abvBp := 4000 } {})).head! == 28
-- 10 litres of the same at S/ 118: the monto fijo S/ 36,30 is higher
#guard ((isc.filter (·.appliesTo 2025 { good := .spirits, amount := 118, quantity := 10000, abvBp := 4000 } {})).map (·.dutyOn { good := .spirits, amount := 118, quantity := 10000, abvBp := 4000 } {})).head! == 36
-- wine at 13 % vol, 10 litres for S/ 1.180: 1.000 net, 769 before ISC, 30 % = 230 > S/ 27
#guard ((isc.filter (·.appliesTo 2025 { good := .wine, amount := 1180, quantity := 10000, abvBp := 1300 } {})).map (·.dutyOn { good := .wine, amount := 1180, quantity := 10000, abvBp := 1300 } {})).head! == 230

-- 2025 fix guards: S/ 141,60 = 120,00 before IGV: 25 % drink 120 / 1,25 x 25 % = 24,00; 17 %: floor(12000 / 1,17)
-- = 10256 x 17 % = 1743; 12 %: 10714 x 12 % = 1285; other tobacco S/ 177,00: 150 / 1,5 x 50 % = 50,00
#guard drink25.dutyOn { good := .nonAlcoholic, amount := 14160 } {} == 2400
#guard drink17.dutyOn { good := .nonAlcoholic, amount := 14160 } {} == 1743
#guard drink12.dutyOn { good := .nonAlcoholic, amount := 14160 } {} == 1285
#guard otherTobacco.dutyOn { good := .tobaccoOther, amount := 17700 } {} == 5000
#guard (drinkRule { sugarMg100ml := 500 }).adValoremBp == 1200 && (drinkRule { sugarMg100ml := 501 }).adValoremBp == 1700
#guard (drinkRule { sugarMg100ml := 4999 }).adValoremBp == 1700 && (drinkRule { sugarMg100ml := 5000 }).adValoremBp == 2500
#guard !drinkTaxed {} && drinkTaxed { sub := "softDrinks" }

end PeGlobal.Consumption
