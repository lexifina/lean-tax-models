import PeGlobal.Sub
import PeGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Peru 2025: IGV (5111); IPM and ISC (5121) unsupported

Source: TUO de la Ley del IGV e ISC (D.S. 055-99-EF), SUNAT legislation pages fetched 2026-11-21 (`pe/law/`), which
carry each amendment with its dates.
* **art. 17** (Capítulo V): "La tasa del impuesto es 16%" (Ley 29666, from 1.3.2011); the 14 % of Ley 32387 (published
  16.6.2025) applies "progresivamente" from 1 January 2026 (its art. 2: "a partir del 1 de enero de 2026"): 2025 is 16 %.
* **Apéndice I** (exonerated goods: fresh foods, the basket's food line read as these, flagged) and **Apéndice II**
  (exonerated services: education, public passenger transport, interest and other financial services).
* ISC (Título II, Apéndices III-IV): fixed amounts per unit set by ministerial resolution, not
  read: unsupported.
* **Impuesto de Promoción Municipal** (FT review 2026-11-21): Ley de Tributación Municipal, D. Leg. 776 (1993), as
  published (leyes.congreso.gob.pe `00776.pdf`, scan; OCR `pe/law/dleg776.ocr.txt`), **art. 76**: "El Impuesto de
  Promoción Municipal grava con una tasa del 2% las operaciones afectas al régimen del Impuesto General a las Ventas y
  se rige por sus mismas normas". The basket's prices include both: one 5111 charge at 16 % + 2 % = 18 % of the price
  before tax, with the IGV's exonerations (the same norms). Grade B: the 1993 text (the TUO D.S. 156-2004-EF, which
  keeps the article, not read).

**Pass 10 (2026-11-21), ISC:** SUNAT's texts of the Nuevo Apéndice IV of the TUO (fetched 2026-11-21, `pe/law/isc_apendice*.pdf`; literal A updated to 13.9.2024). Literal B (monto fijo), the current rows: cervezas 0,047 % UIT per litre from 1.7.2024 (D.S. 115-2024-EF); cigarettes S/ 0,36 per cigarette (R.M. 021-2022-EF/15); pisco S/ 2,27 per litre. Literal C: beer excluded (D.S. 092-2013-EF); cigarettes excluded (D.S. 004-2010-EF). Literal D ("el mayor valor que resulte de comparar"): wines and other alcoholic liquids by strength, S/ 1,25 or 20 % (to 6°), S/ 2,50 or 25 % (6°-12°), S/ 2,70 or 30 % (12°-20°), more than 20° S/ 3,63 (R.M. 021-2022-EF/15) or 40 %; beer's heading excluded from literal D (D.S. 181-2019-EF). UIT 2025 S/ 5.350. Grade A for the rows read; fuels (Apéndice III text dated 3.4.2022) stay C.
-/

namespace PeGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon PeGlobal

def vat : Vat :=
  { name := "Impuesto General a las Ventas + Impuesto de Promoción Municipal", standard := 1800,
    classOf := fun gd => match gd with
      | .food | .education | .transport | .financial | .books | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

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
    (ys == "2025" || ys == "2026") && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def peLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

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

def peDue (good : Good) (raw : Lean.Json) (year : Nat) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !peDate date || !date.startsWith s!"{year}-" || value < 0 then none else
  do
    let bp ← peRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def peScopedStatute : String := "TUOIGVarts1/2(a,r)/3(c)/5/7/17;AppendixII2/4/5;2025IGV16%+IPM2%TUO156-2004-EF76;L31651/L32211/L32387transitionfrom2026; https://www.sunat.gob.pe/legislacion/igv/ley/capitul1.pdf ; https://www.sunat.gob.pe/legislacion/igv/ley/apendice2.pdf ; https://diariooficial.elperuano.pe/Normas/obtenerDocumento?idNorma=29"

/-- The existing final supply classes have been re-read for 2026. Appendix II
exemptions continue through 2028 (Law32542 sole article, IGV art7). Law32549
adds a military/police housing-fund mortgage class; it does not change the
existing bank-credit class. Live-event classification requires both a listed
AppendixII4 genre and the specified ministry qualification. No new exception
class is supplied here. Sources/quotes/hash/conditions: owners/PE/vat2026/LAW.json. -/
def peScopedStatuteFor (g : CanonGlobal) : String :=
  if g.year == 2026 then
    "TUOIGVarts1/2(a,r)/3(c)/5/7/17;AppendixII2/4/5;Law32542solearticle:Appendixexemptionsuntil31December2028;Law32549solearticle:existingbankcreditclassretained;2026IGV15.5%+IPM2.5%=18%,Law32387art2/fourthfinal; https://www.sunat.gob.pe/legislacion/igv/ley/capitul1.pdf ; https://www.sunat.gob.pe/legislacion/igv/ley/capitul2.pdf ; https://www.sunat.gob.pe/legislacion/igv/ley/apendice2.pdf"
  else peScopedStatute

def peBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => PeGlobal.PeScope.ofText x.sub == .scoped

def peBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    peDue s.good line g.year (peLineDate line g) s.amount true

def peBasketReady (g : CanonGlobal) : Bool :=
  (g.year == 2025 || g.year == 2026) && peDate (TaxKernel.K.«date».str g.raw)
  && (TaxKernel.K.«date».str g.raw).startsWith s!"{g.year}-"
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (peBasketAmounts g).all (·.isSome)

def peBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !peBasketActive g then
    let supplies := if g.year == 2025 || g.year == 2026 then
      g.consumption.filter (fun s => s.good != .transport) else g.consumption
    if supplies.isEmpty then [] else [vat.basketCharge supplies vatStatute]
  else if !peBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((peBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := peScopedStatuteFor g)]

def peRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def peBusinessActive (g : CanonGlobal) : Bool := (peRegime g).startsWith "pe"

def peBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    peDue s.good line g.year (peLineDate line g) s.net false

def peBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  (g.year == 2025 || g.year == 2026) && peDate (TaxKernel.K.«date».str g.raw)
  && (TaxKernel.K.«date».str g.raw).startsWith s!"{g.year}-" && peRegime g == (if g.year == 2025 then "peOrdinary2025" else "peOrdinary2026")
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (peBusinessAmounts g).all (·.isSome)
  && (TaxKernel.K.«sales».arr co).all (fun line => TaxKernel.K.«sub».str line != "peFirstSecondCategoryLease")

def peBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !peBusinessActive g then
    let sales := if g.year == 2025 || g.year == 2026 then
      g.company.sales.filter (fun s => s.good != .transport) else g.company.sales
    if sales.isEmpty then [] else [vat.businessCharge { g.company with sales := sales } vatStatute]
  else
  if !peBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((peBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := peScopedStatuteFor g)]

def vatF : Family :=
  { name := "Impuesto General a las Ventas + Impuesto de Promoción Municipal", covers := [.vat],
    run := fun _ g _ => peBasket g ++ peBusiness g }


/-- Notes follow the VAT event year, which can differ from the annual income
tax year. Event families already receive this year from the dated dispatcher. -/
def scopeForNotes (g : CanonGlobal) : CanonGlobal :=
  let date := TaxKernel.K.«date».str g.raw
  if !peDate date then g else
  let year := ((date.splitOn "-").head!).toNat?.getD g.year
  { g with year := year }

/-- Qualified 2026 supplies outside the implemented scope have no charge and
an explicit note. The generated 2026 plan does not retain the base notes. -/
def scopedNotes2026 (g : CanonGlobal) : List String :=
  let scope := scopeForNotes g
  if g.year == 2026 &&
    ((peBasketActive scope && !peBasketReady scope) ||
      (scope.entity == .company && peBusinessActive scope && !scope.company.sales.isEmpty && !peBusinessReady scope)) then
    [s!"5111 qualified PE supplies not computed: require valid dates in the selected {scope.year} event year, established supported product/service class and domestic ordinary status. Company regime peOrdinary{scope.year} requires no input VAT, purchases or exports; first/second-category private leases are outside the company route. Unknown classes, dates, credits and special regimes remain unresolved."]
  else []

/-- Appendix II(2) exempts specified domestic public passenger transport;
air and ordinary rail are excluded, with the separate Lima/Callao system class.
An unclassified transport line supplies none of those facts. Both 2025 and 2026
leave that component uncomputed while preserving ordinary VAT on other items.
Sources, original words and year-specific continuation: owners/PE/transport_scope_review/LAW.json. -/
def transportScopeNotes (g : CanonGlobal) : List String :=
  if (g.year == 2025 || g.year == 2026) &&
    ((!peBasketActive g &&
      g.consumption.any (fun s => s.good == .transport && s.amount != 0)) ||
     (g.entity == .company && !peBusinessActive g &&
      g.company.sales.any (fun s => s.good == .transport && s.net != 0))) then
    [s!"5111 transport VAT not computed for {g.year}: the generic transport class does not establish the Appendix II(2) domestic public-passenger exemption or the Lima/Callao electric mass-transit exception. Air, ordinary rail and tourist charter have separate ordinary classes. Other supplied items retain their existing VAT treatment; this is not a finding of exempt or zero transport liability."]
  else []

def scopedModel (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++ scopedNotes2026 g ++ transportScopeNotes g }

def datedScoped (d : DatedModel) : DatedModel :=
  { d with base := scopedModel d.base, years := d.years.map scopedModel }

/-- Literal D: the higher of S/ `mn`/100 per litre (monto fijo, as the rule's minimum) and `adv` al valor on the producer's value
before ISC and IGV (18 % inside the consumer price); strength band `lo < abv ≤ hi`. -/
def iscD (good : Good) (lo hi mn adv : Int) (lit : String) : ExciseRule :=
  { good, name := "Impuesto Selectivo al Consumo", adValoremBp := adv, valueBase := .beforeTax, vatBp := 1800,
    minNum := mn, minDen := 100, minAbvBp := lo, maxAbvBp := hi, statute := "TUO Ley del IGV e ISC, Nuevo Apéndice IV literal D (D.S. 093-2018-EF, D.S. 181-2019-EF; > 20°: R.M. 021-2022-EF/15): the higher of the monto fijo and the rate al valor, " ++ lit }

def isc : List ExciseRule :=
  [{ good := .cigarettes, name := "Impuesto Selectivo al Consumo (cigarrillos)", perUnitNum := 36, perUnitDen := 100,
     statute := "TUO Ley del IGV e ISC, Nuevo Apéndice IV literal B (SUNAT text): S/ 0,36 per cigarette (R.M. 021-2022-EF/15)" },
   -- D.S. 115-2024-EF art. 1, literal B: "0,047% UIT por litro".
   -- SUNAT annual UIT table: "2026 5,500 D.S. N° 301-2025-EF".
   -- RS 000022-2026/SUNAT (6 February) confirms the 2026 reference amount;
   -- its 9 February software start is not the start of the annual UIT rule.
   -- Both official copies, dates and SHA256 are recorded in owners/PE/beer2026/LAW.json.
   { good := .beer, name := "Impuesto Selectivo al Consumo (cervezas)", perUnitNum := 2585, perUnitDen := 1000,
     validFrom := some (TaxKernel.Global.CalDay.ymd 2026 1 1), validTo := some (TaxKernel.Global.CalDay.ymd 2027 1 1),
     statute := "TUO Ley del IGV e ISC, Nuevo Apéndice IV literal B; D.S. 115-2024-EF art. 1: 0,047% UIT por litro; UIT 2026 S/ 5 500 (D.S. 301-2025-EF; SUNAT annual UIT table), S/ 2,585 per litre. RS 000022-2026/SUNAT confirms the 2026 reference; https://www.sunat.gob.pe/indicestasas/uit.html; https://www.sunat.gob.pe/legislacion/superin/2026/000022-2026.pdf" },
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
  [{ (isc.head!) with validTo := some (TaxKernel.Global.CalDay.ymd 2025 1 19) },
   { (isc.head!) with
       perUnitNum := 38
       validFrom := some (TaxKernel.Global.CalDay.ymd 2025 1 19)
       statute := "RM012-2025-EF/15 solearticle/AnnexB:0.38PENpercigarette from19January2025; https://busquedas.elperuano.pe/dispositivo/NL/2363319-1" }]

def iscF : Family :=
  { (exciseRuleFamily "Impuesto Selectivo al Consumo" isc (firstOnly := true)) with
    run := fun _ g _ =>
      let rules := if g.year == 2025 then
        cigaretteRules2025 ++ isc.filter (fun r => r.good != .cigarettes)
        else isc
      -- Dated cigarette windows are disjoint, but an undated annual line
      -- needs every matching period. Other goods keep their first-match rule.
      -- RM012-2025-EF/15 sole article/Annex B; official source and allocation
      -- convention recorded in owners/PE/cigarette2025/LAW.json.
      (consumptionX g).flatMap fun (s, x) =>
        let matchingRules := rules.filter (·.appliesTo g.year s x)
        (if g.year == 2025 && s.good == .cigarettes then matchingRules else matchingRules.take 1).map
          (·.toCharge g.year s x) }

/-! 2025 fix (builder 5, research c2025/pe.json entry 3): ISC al valor of Nuevo Apendice IV literal A on sugared drinks
(partidas 2202.10, 2202.91, 2202.99: 12 % up to 0,5 g of sugar per 100 ml, 17 % above 0,5 and below 5 g, 25 % from 5 g)
and on other tobacco (cigars, cigarillos, other manufactured tobacco: 50 %), on the sale value before ISC and IGV
(18 % inside the consumer price; `.beforeTax`, as literal D). Grade B: SUNAT consolidated text only. A drinks line is
taxed when it gives its sugar or a soft-drink sub-category; heated tobacco (S/ 0,32 per unit from 19.1.2025, R.M.
012-2025-EF/15) is not distinguished from other tobacco; fuels (Apendice III) stay grade C. -/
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
  when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "ISC on fuels (Nuevo Apendice III: the SUNAT text is updated only to 3.4.2022; later decrees not read): not charged (grade C)"
  ++ when (g.consumption.any fun s => s.good == .nonAlcoholic) "ISC on sugared drinks (literal A, SUNAT text, B): charged on drinks lines that give their sugar per 100 ml or a soft-drink sub-category; other drinks lines (water, juices) taken as outside partidas 2202.10/2202.91/2202.99"
  ++ when (g.consumption.any fun s => s.good == .tobaccoOther) "ISC on other tobacco (literal A, 50 %, B): heated tobacco units (S/ 0,32 each from 19.1.2025, R.M. 012-2025-EF/15) not distinguished"

def families : List Family := [vatF, iscF, isc3F]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G, pass 12): Constitución art. 74: \"Los tributos se crean, modifican o derogan, o se establece una exoneración, exclusivamente por ley o decreto legislativo\" (`pe/law/const_art-074.md`). no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: TUO Ley del IGV e ISC art. 17, Apéndices I-II; TUO Ley del IGV e ISC Título II; TUO LIR art. 55 (29,5 %); TUO LIR art. 56 a), d), e), f); 1.x model (see its summary.json); LIR TUO arts. 2, 21.1, 36, 52-A)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  let scope := scopeForNotes g
  (if (peBasketActive scope && !peBasketReady scope) || (peBusinessActive scope && scope.entity == .company && !scope.company.sales.isEmpty && !peBusinessReady scope) then
    [s!"5111 grade C: explicitqualified{scope.year}domesticsupplies required; unknownproducts/dates,inputcredits,exports,specialregions andnonbusinessrentalcompanies requireadditionalfacts"] else []) ++
  when (!g.consumption.isEmpty) "IPM (D. Leg. 776 art. 76) from the 1993 text; food read as the exonerated fresh foods of Apéndice I; rent of housing by non-business owners taken as outside the IGV"
  ++ isc3Notes g
  ++ when (g.consumption.any fun s => s.good == .wine || s.good == .spirits) "ISC literal D: the al valor base (producer's sale value) read from the consumer price net of IGV (upper bound); wine without a strength taken as 12°-20°, spirits as over 20°; pisco (S/ 2,27 per litre, literal B) not distinguished from other spirits"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1180 } == 180
#guard vat.embedded { good := .food, amount := 1180 } == 0
-- art. 17 16 % + D. Leg. 776 art. 76 2 %: 18 % on the price before tax
#guard vat.embedded { good := .clothing, amount := 1179 } == 179
-- 20 cigarettes: S/ 7,20; 10 litres of beer: S/ 25,145
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (isc.head!.dutyOn { good := .cigarettes, amount := 20, quantity := 20000 } {}) == 7
#guard ((isc.filter (·.appliesTo 2025 { good := .beer, amount := 80, quantity := 10000 } {})).map (·.dutyOn { good := .beer, amount := 80, quantity := 10000 } {})) == [25]
-- 1 litre of spirits at 40 % for S/ 118: 100 net of IGV, 71 before ISC, 40 % = 28 > S/ 3,63
#guard ((isc.filter (·.appliesTo 2025 { good := .spirits, amount := 118, quantity := 1000, abvBp := 4000 } {})).map (·.dutyOn { good := .spirits, amount := 118, quantity := 1000, abvBp := 4000 } {})).head! == 28
-- 10 litres of the same at S/ 118: the monto fijo S/ 36,30 is higher
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((isc.filter (·.appliesTo 2025 { good := .spirits, amount := 118, quantity := 10000, abvBp := 4000 } {})).map (·.dutyOn { good := .spirits, amount := 118, quantity := 10000, abvBp := 4000 } {})).head! == 36
-- wine at 13 % vol, 10 litres for S/ 1.180: 1.000 net, 769 before ISC, 30 % = 230 > S/ 27
#guard ((isc.filter (·.appliesTo 2025 { good := .wine, amount := 1180, quantity := 10000, abvBp := 1300 } {})).map (·.dutyOn { good := .wine, amount := 1180, quantity := 10000, abvBp := 1300 } {})).head! == 230

-- 2025 fix guards (builder 5): S/ 141,60 = 120,00 before IGV: 25 % drink 120 / 1,25 x 25 % = 24,00; 17 %: floor(12000 / 1,17)
-- = 10256 x 17 % = 1743; 12 %: 10714 x 12 % = 1285; other tobacco S/ 177,00: 150 / 1,5 x 50 % = 50,00
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard drink25.dutyOn { good := .nonAlcoholic, amount := 14160 } {} == 2400
#guard drink17.dutyOn { good := .nonAlcoholic, amount := 14160 } {} == 1743
#guard drink12.dutyOn { good := .nonAlcoholic, amount := 14160 } {} == 1285
#guard otherTobacco.dutyOn { good := .tobaccoOther, amount := 17700 } {} == 5000
#guard (drinkRule { sugarMg100ml := 500 }).adValoremBp == 1200 && (drinkRule { sugarMg100ml := 501 }).adValoremBp == 1700
#guard (drinkRule { sugarMg100ml := 4999 }).adValoremBp == 1700 && (drinkRule { sugarMg100ml := 5000 }).adValoremBp == 2500
#guard !drinkTaxed {} && drinkTaxed { sub := "softDrinks" }

end PeGlobal.Consumption



-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (PeGlobal.Consumption.peDate "2025-01-31") && !(PeGlobal.Consumption.peDate "2025-01-32")
#guard (PeGlobal.Consumption.peDate "2025-02-28") && !(PeGlobal.Consumption.peDate "2025-02-29")
#guard (PeGlobal.Consumption.peDate "2025-03-31") && !(PeGlobal.Consumption.peDate "2025-03-32")
#guard (PeGlobal.Consumption.peDate "2025-04-30") && !(PeGlobal.Consumption.peDate "2025-04-31")
#guard (PeGlobal.Consumption.peDate "2025-05-31") && !(PeGlobal.Consumption.peDate "2025-05-32")
#guard (PeGlobal.Consumption.peDate "2025-06-30") && !(PeGlobal.Consumption.peDate "2025-06-31")
#guard (PeGlobal.Consumption.peDate "2025-07-31") && !(PeGlobal.Consumption.peDate "2025-07-32")
#guard (PeGlobal.Consumption.peDate "2025-08-31") && !(PeGlobal.Consumption.peDate "2025-08-32")
#guard (PeGlobal.Consumption.peDate "2025-09-30") && !(PeGlobal.Consumption.peDate "2025-09-31")
#guard (PeGlobal.Consumption.peDate "2025-10-31") && !(PeGlobal.Consumption.peDate "2025-10-32")
#guard (PeGlobal.Consumption.peDate "2025-11-30") && !(PeGlobal.Consumption.peDate "2025-11-31")
#guard (PeGlobal.Consumption.peDate "2025-12-31") && !(PeGlobal.Consumption.peDate "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(PeGlobal.Consumption.peDate "2025-13-01") && !(PeGlobal.Consumption.peDate "2025-01-00")
-- provenance: property (independent expected value: Gregorian calendar, 2026 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (PeGlobal.Consumption.peDate "2026-01-31") && !(PeGlobal.Consumption.peDate "2026-01-32")
#guard (PeGlobal.Consumption.peDate "2026-02-28") && !(PeGlobal.Consumption.peDate "2026-02-29")
#guard (PeGlobal.Consumption.peDate "2026-03-31") && !(PeGlobal.Consumption.peDate "2026-03-32")
#guard (PeGlobal.Consumption.peDate "2026-04-30") && !(PeGlobal.Consumption.peDate "2026-04-31")
#guard (PeGlobal.Consumption.peDate "2026-05-31") && !(PeGlobal.Consumption.peDate "2026-05-32")
#guard (PeGlobal.Consumption.peDate "2026-06-30") && !(PeGlobal.Consumption.peDate "2026-06-31")
#guard (PeGlobal.Consumption.peDate "2026-07-31") && !(PeGlobal.Consumption.peDate "2026-07-32")
#guard (PeGlobal.Consumption.peDate "2026-08-31") && !(PeGlobal.Consumption.peDate "2026-08-32")
#guard (PeGlobal.Consumption.peDate "2026-09-30") && !(PeGlobal.Consumption.peDate "2026-09-31")
#guard (PeGlobal.Consumption.peDate "2026-10-31") && !(PeGlobal.Consumption.peDate "2026-10-32")
#guard (PeGlobal.Consumption.peDate "2026-11-30") && !(PeGlobal.Consumption.peDate "2026-11-31")
#guard (PeGlobal.Consumption.peDate "2026-12-31") && !(PeGlobal.Consumption.peDate "2026-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(PeGlobal.Consumption.peDate "2026-13-01") && !(PeGlobal.Consumption.peDate "2026-01-00")
-- B1 helper tests: end

-- B4 excise statute tests: begin (expected values: the specific rate printed in the saved official text x a round quantity, arithmetic only; not the model's output)
-- provenance: statute (law/isc_apendiceIV-b.txt: ",047% UIT por litro Vigente desde el 1.7.2024 2203.00.00.00 Cervezas Conforme a lo dispuesto por el artículo 1 del Decreto Supremo N° 115-2024-EF. S/ 0,36 por cigarrillo 2402.20.10.00/ Cigarrill", quoted; 0.36 S/ por cigarrillo (D.S. 115-2024-EF)): 1,000 sticks x 0.36 = 360.00
#guard (PeGlobal.Consumption.isc[0]!).perUnit { good := .cigarettes, amount := 0, quantity := 1000000 } == 360
-- B4 excise statute tests: end
