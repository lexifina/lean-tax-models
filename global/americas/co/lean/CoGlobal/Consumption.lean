import CoGlobal.Sub
import CoGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Colombia 2025: IVA (5111); impuesto nacional al consumo and excises (5121) unsupported

Source: Estatuto Tributario, Secretaría del Senado consolidation (`co/law/et/estatuto_tributario_pr0NN.html`, fetched
2026-11-21; every article carries its amendment notes: the 2025 wording is the one after Ley 2277 de 2022).
* **art. 468**: "La tarifa general del impuesto sobre las ventas es del diecinueve por ciento (19%)" (art. 184 Ley
  1819 de 2016).
* Excluded goods (art. 424: basic foods, medicines), exempt goods with refund (art. 477: meat, fish, eggs, milk) and
  excluded services (art. 476: health, education, public passenger transport, rent of housing, residential public
  utilities, interest): the basket's food line is read as these basic foods (0 %), flagged.
* Impuesto nacional al consumo (art. 512-1: restaurants, mobile telephony, some goods), the departmental taxes on
  tobacco and liquor (Ley 223 de 1995, Ley 1816 de 2016; amounts indexed every year), the national gasoline and ACPM
  tax and the carbon tax (amounts indexed every year by DIAN resolution): not read in a dated form: unsupported.

**Pass 12 (2026-11-21), beer (A):** Ley 223 de 1995 (lexifina/colombia-law `act/1995/reforma-tributaria`, Secretaría
del Senado text) art. 189: "La base gravable ... está constituida por el precio de venta al detallista", the sum of a)
the price invoiced to retailers "excluido el impuesto al consumo" and b) "El valor del impuesto al consumo"; art. 190:
"Cervezas y sifones: 48%" (8 points to health). The base includes the tax; the model takes it as the consumer price net
of IVA (19 %), so the retail margin is in the base (upper bound). Departmental tobacco and liquor taxes (indexed),
gasoline/ACPM and carbon (2025 DIAN amounts) remain C.

**Pass 10 (2026-11-21), 5121 (held ET, Secretaría del Senado consolidation, `co/law/et/`):** art. 426 (Ley 2010 de 2019): prepared food and drinks in restaurants, cafeterías, etc. are a service excluded from IVA and subject to the impuesto nacional al consumo of art. 512-1; art. 512-9: base the precio total de consumo, rate 8 %, included in the list price. Art. 513-4 (Ley 2277 de 2022): bebidas ultraprocesadas azucaradas, 2025: below 5 g added sugar per 100 ml $0, 5 g to below 9 g $38, 9 g or more $65 per 100 ml (IMP = Vol/100 × tarifa). Both A. The INC restaurants is OECD 5126 (specific services), booked under the excise heading (the kernel has no 5126).

**Pass 13 (2026-11-21): national gasoline/ACPM tax and carbon tax (A).** Ley 1607 art. 168 (Ley 1819 art. 219): $490 corriente /
$469 ACPM per gallon, "se ajustará cada primero de febrero con la inflación del año anterior"; Ley 1819 art. 222 (Ley 2277 art. 48):
$20.500 per t CO2eq, gasolina $169, ACPM $191 per gallon, adjusted each 1 February by CPI + 1 point (gasolina, ACPM, gas natural
from 2024). DIAN normograma (fetched from the build server): **Resolución 000007 de 2024** (from 1 Feb 2024): corriente $724,70, ACPM $693,65;
carbon gasolina $186,37, ACPM $210,63; **Resolución 000008 de 2025** ("rige a partir del primero (1) de febrero de 2025"): corriente
$762,39, extra $1.446,98, ACPM $729,71; carbon gasolina $197,93, ACPM $223,69 ($27.399,14 per t). Per US gallon of 3.785411784 l;
rules dated with `validTo/validFrom` 2025-02-01 (undated line: 31/365 and 334/365). Pure-fuel rates: the E10/biodiesel blend
shares are not distinguished (upper bound). The sobretasa (Ley 488/1998) and the departmental taxes stay C.
-/

namespace CoGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon CoGlobal

def vat : Vat :=
  { name := "Impuesto sobre las Ventas (IVA)", standard := 1900, reduced := 500,
    classOf := fun gd => match gd with
      | .food => .zero
      -- 2025 fix (builder 5): ET art. 468-1 num. 2 (Ley 1819 de 2016 art. 185; also Ley 1816 de 2016 art. 32): 5 %
      | .spirits | .wine => .reduced
      | .medicines | .education | .health | .transport | .rent | .water | .electricity | .financial | .restaurants => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Estatuto Tributario art. 468 (19 %), arts. 424, 476, 477; art. 426 (restaurants: excluded, under the impuesto nacional al consumo); art. 468-1 num. 2 (5 %): bienes sujetos al impuesto al consumo de licores, vinos, aperitivos y similares (Ley 223 de 1995 art. 202)"

/-- OfficialSenate ET2025:19%standard,5%specifiedwheatflour/oatflakes;
476qualifiedexclusions and481f/hperiodicals,digitalbooksubscriptions andfixed
residentialinternet. Goods/territory/providerfacts explicitly assert ordinary
nationalresponsiblesupplier; commercialrent excludesnationalexhibitionexception,
privatepassengertransport excludespublicservice,airroute excludes476(10)special
routes. Veterinary services concerncompanionanimals,not476(24)agriculturalwork.
No2026art478text is used. Noindividual3500UVTstatus/inputcredits/specialzones.
Legacy coarse route remains when no explicit CO scope is selected. -/
def coDate (year : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    (year == 2025 || year == 2026) && ys == toString year && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def coLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def coRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "coOrdinaryDomestic" | .food, "coNonExemptFoodNoSpecificTax"
  | .health, "coCompanionAnimalVeterinaryNonAgricultural"
  | .education, "coUnrecognisedCommercialTraining"
  | .transport, "coNationalPrivatePassenger" | .transport, "coNationalAirPassengerOrdinaryRoute"
  | .rent, "coCommercialPremisesNotExhibition" | .financial, "coOrdinaryFeeNoSpecificExclusion"
  | .communication, "coResidentialInternetStratum4to6" => some 1900
  | .food, "coWheatFlour1101000000" | .food, "coOatFlakes1104120000" => some 500
  | .health, "coHumanMedicalService" | .education, "coNationallyRecognisedEducation"
  | .transport, "coNationalPublicLandPassenger" | .rent, "coResidentialHousing"
  | .financial, "coCreditInterestOutside447" | .communication, "coResidentialInternetStratum3"
  | .communication, "coResidentialFixedInternetStratum1or2"
  | .newspapers, "coPrintedPeriodical4902" | .books, "coDigitalBookSubscription" => some 0
  | _, _ => none

def coDue (year : Nat) (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !coDate year date || value < 0 then none else
  do
    let bp ← coRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def coScopedStatute : String := "ET420/468/468-1/476(1,5,7,9,10,15,16)/481(f,h);Ley1819/2016,Ley2010/2019,Ley2277/2022;qualified2025domesticIVA; https://www.secretariasenado.gov.co/senado/basedoc/estatuto_tributario_pr019.html"

/-- Current official ET420/468/468-1/476/481, served26November2026:
the selected ordinary domestic supply rates also apply on2026. ET478's new
musical-cultural categories are not inferred by these existing subtypes.
Source URL, original Spanish quotes, year applicability and SHA: owners/CO/FIXES.md.
The 2025 citation/output is retained exactly. -/
def coScopedStatuteFor (year : Nat) : String :=
  if year == 2026 then
    "ET420/447/468/468-1/476(1,5,7,9,10,15,16)/481(f,h); qualified2026 ordinary domestic IVA, dated supplies and responsible supplier; https://normograma.dian.gov.co/dian/compilacion/docs/estatuto_tributario.htm; source and conditions owners/CO/FIXES.md"
  else coScopedStatute

def coBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => CoGlobal.CoScope.ofText x.sub == .scoped

def coBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    coDue g.year s.good line (coLineDate line g) s.amount true

def coBasketReady (g : CanonGlobal) : Bool :=
  coDate g.year (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (coBasketAmounts g).all (·.isSome)

def coBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !coBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !coBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((coBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := coScopedStatuteFor g.year)]

def coRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def coBusinessActive (g : CanonGlobal) : Bool := (coRegime g).startsWith "co"

def coBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    coDue g.year s.good line (coLineDate line g) s.net false

def coBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  coDate g.year (TaxKernel.K.«date».str g.raw) && coRegime g == "coOrdinary" ++ toString g.year
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (coBusinessAmounts g).all (·.isSome)

def coBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !coBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !coBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((coBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := coScopedStatuteFor g.year)]

def vatF : Family :=
  { name := "Impuesto sobre las Ventas (IVA)", covers := [.vat],
    run := fun _ g _ => coBasket g ++ coBusiness g }


/-- ET art. 512-9: 8 % of the total consumption price, the tax included in the list price: amount × 8/108. -/
def incRest (s : Spend) : Int := divR .down (800 * pos s.amount) 10800

/-- ET art. 513-4, 2025: pesos per 100 ml by added sugar per 100 ml -> per litre: $380 from 5 g, $650 from 9 g. -/
def bebidas : ExciseRule :=
  { good := .nonAlcoholic, name := "Impuesto a las bebidas ultraprocesadas azucaradas",
    sugarBands := [(0, 0, 1), (5000, 380, 1), (9000, 650, 1)], statute := "ET art. 513-1, 513-3, 513-4 (Ley 2277 de 2022 art. 54): 2025 per 100 ml: under 5 g added sugar $0; 5 g to under 9 g $38; 9 g or more $65" }

/-- Ley 223 de 1995 arts. 189-190: impuesto al consumo de cervezas, 48 % of the precio de venta al detallista, which
includes the tax itself (art. 189 a) + b)); read from the consumer price net of IVA (19 %): the retail margin stays in
the base (upper bound, flagged). -/
def cerveza (s : Spend) : Int := divR .down (4800 * divR .down (pos s.amount * BP) 11900) BP

/-! Pass 13: impuesto nacional a la gasolina y al ACPM (Ley 1607 art. 168 as replaced by Ley 1819 art. 219; par. 1:
indexed each 1 February) and impuesto nacional al carbono (Ley 1819 art. 222 as replaced by Ley 2277 art. 48; par. 1:
CPI + 1 point each 1 February). Pesos per US gallon (3.785411784 l): DIAN Resolucion 000007 de 2024 (from 1 Feb 2024,
in force to 31 Jan 2025) and Resolucion 000008 de 2025 (from 1 Feb 2025). An undated line is split 31/365 + 334/365. -/
/-- centavos per US gallon -> `perUnitNum / perUnitDen` pesos per litre -/
def galNum (c : Int) : Int := c * 1000000000
def galDen : Int := 100 * 3785411784
def fuelRule (good : Good) (name : String) (c : Int) (fr to : Option TaxKernel.Global.CalDay) (st : String) : ExciseRule :=
  { good, name, perUnitNum := galNum c, perUnitDen := galDen, validFrom := fr, validTo := to, statute := st }
def r24 : String := "DIAN Res. 000007 de 2024 art. "
def r25 : String := "DIAN Res. 000008 de 2025 art. "
def ingNac : String := "Impuesto nacional a la gasolina y al ACPM"
def carbono : String := "Impuesto nacional al carbono"
def gas24 : ExciseRule := fuelRule .petrol ingNac 72470 none (some (TaxKernel.Global.CalDay.ymd 2025 2 1)) (r24 ++ "1 num. 1 (Ley 1607 art. 168, Ley 1819 art. 219): gasolina corriente $724,70 per gallon, to 31 Jan 2025")
def gas25 : ExciseRule := fuelRule .petrol ingNac 76239 (some (TaxKernel.Global.CalDay.ymd 2025 2 1)) none (r25 ++ "1 num. 1 (Ley 1607 art. 168, Ley 1819 art. 219): gasolina corriente $762,39 per gallon from 1 Feb 2025")
def acpm24 : ExciseRule := fuelRule .diesel ingNac 69365 none (some (TaxKernel.Global.CalDay.ymd 2025 2 1)) (r24 ++ "1 num. 1: ACPM $693,65 per gallon, to 31 Jan 2025")
def acpm25 : ExciseRule := fuelRule .diesel ingNac 72971 (some (TaxKernel.Global.CalDay.ymd 2025 2 1)) none (r25 ++ "1 num. 1: ACPM $729,71 per gallon from 1 Feb 2025")
def cGas24 : ExciseRule := fuelRule .petrol carbono 18637 none (some (TaxKernel.Global.CalDay.ymd 2025 2 1)) (r24 ++ "2 (Ley 1819 art. 222, Ley 2277 art. 48): gasolina $186,37 per gallon, to 31 Jan 2025")
def cGas25 : ExciseRule := fuelRule .petrol carbono 19793 (some (TaxKernel.Global.CalDay.ymd 2025 2 1)) none (r25 ++ "2 (Ley 1819 art. 222, Ley 2277 art. 48): gasolina $197,93 per gallon from 1 Feb 2025")
def cAcpm24 : ExciseRule := fuelRule .diesel carbono 21063 none (some (TaxKernel.Global.CalDay.ymd 2025 2 1)) (r24 ++ "2: ACPM $210,63 per gallon, to 31 Jan 2025")
def cAcpm25 : ExciseRule := fuelRule .diesel carbono 22369 (some (TaxKernel.Global.CalDay.ymd 2025 2 1)) none (r25 ++ "2: ACPM $223,69 per gallon from 1 Feb 2025")
def fuelRules : List ExciseRule := [gas24, gas25, acpm24, acpm25, cGas24, cGas25, cAcpm24, cAcpm25]

def exciseF : Family :=
  { name := "5121 impuesto nacional al consumo (restaurantes), bebidas ultraprocesadas azucaradas, cervezas, gasolina y ACPM, carbono", covers := [.excise],
    run := fun _ g _ =>
      (g.consumption.filterMap fun s => if s.good == .restaurants then
        some (charge .excise "Impuesto nacional al consumo (restaurantes)" s.amount id (fun _ => incRest s) (event := s.good.name)
          (bearer := .consumer) (statute := "ET art. 512-1 num. 3, art. 512-9 (8 % of the precio total de consumo, included in the list price), art. 426 (excluded from IVA)")) else none)
      ++ exciseRuleCharges [bebidas] g
      ++ exciseRuleCharges fuelRules g
      ++ (g.consumption.filterMap fun s => if s.good == .beer then
        some (charge .excise "Impuesto al consumo de cervezas" s.amount id (fun _ => cerveza s) (event := s.good.name)
          (bearer := .consumer) (statute := "Ley 223 de 1995 arts. 189 (base: precio de venta al detallista, tax included), 190 (cervezas 48 %)")) else none) }

/-! 2025 fix (builder 5, research c2025/co.json entry 3): departmental consumption taxes on liquor, wine and cigarettes.
* Ley 788/2002 art. 49 (Ley 1816/2016 art. 19): base of the specific part = degrees of alcohol; of the ad valorem part =
  "el precio de venta al publico por unidad de 750 cc, sin incluir el impuesto al consumo" certified by the DANE.
  Art. 50 (Ley 1816 art. 20): specific per degree per 750 cc, 2025 (DGAF Certificacion 02 de 2024, recited in
  Certificacion 003 de 2025): licores, aperitivos y similares $342, vinos y aperitivos vinicos $231; ad valorem 25 % / 20 %.
  Per litre of pure alcohol: 342 x 100 / 0.75 = $45 600, 231 x 100 / 0.75 = $30 800. The DANE price is not a line
  input: the line price less the tax itself is taken (`.beforeTax`, no VAT removed), grade B for the ad valorem part.
* Ley 223/1995 art. 211 (Ley 1819 art. 347): cigarettes $4 068 per pack of 20 in 2025 (value from a secondary source,
  B); Ley 1393/2010 art. 6 (Ley 1819 art. 348): ad valorem 10 % of the retail price certified by the DANE (line price
  taken, B). Picadura, rape, chimu and cigars, San Andres rates, ultra-processed foods (ET art. 513-9: no food tariff
  heading in the basket) and the sobretasa a la gasolina stay grade C. -/
def deptName : String := "5121 impuestos departamentales al consumo (licores, vinos, cigarrillos)"
def licores25 : ExciseRule :=
  { good := .spirits, name := "Impuesto al consumo de licores, aperitivos y similares (departamental)", onPureAlcohol := true,
    perUnitNum := 45600, adValoremBp := 2500, valueBase := .beforeTax,
    statute := "Ley 788/2002 arts. 49, 50 (Ley 1816/2016 arts. 19, 20): $342 per degree of alcohol per 750 cc (DGAF Certificacion 02 de 2024) + 25 % of the price without the consumption tax (DANE-certified price per 750 cc; the line price taken)" }
def vinos25 : ExciseRule :=
  { good := .wine, name := "Impuesto al consumo de vinos y aperitivos vinicos (departamental)", onPureAlcohol := true,
    perUnitNum := 30800, adValoremBp := 2000, valueBase := .beforeTax,
    statute := "Ley 788/2002 arts. 49, 50 (Ley 1816/2016 arts. 19, 20): $231 per degree of alcohol per 750 cc (DGAF Certificacion 02 de 2024) + 20 % of the price without the consumption tax (DANE-certified price per 750 cc; the line price taken)" }
def cigarrillos25 : ExciseRule :=
  { good := .cigarettes, name := "Impuesto al consumo de cigarrillos y tabaco elaborado (departamental)",
    perUnitNum := 4068, perUnitDen := 20, adValoremBp := 1000,
    statute := "Ley 223/1995 art. 211 (Ley 1819/2016 art. 347): $4 068 per pack of 20 in 2025 (DGAF Certificacion 003 de 2024; value from a secondary source) + Ley 1393/2010 art. 6 (Ley 1819 art. 348): 10 % of the retail price (DANE-certified; the line price taken)" }
def deptRules25 : List ExciseRule := [licores25, vinos25, cigarrillos25]
def deptF (rules : List ExciseRule) : Family :=
  { name := deptName, covers := [.excise], run := fun _ g _ => exciseRuleCharges rules g }
def deptNotes (g : CanonGlobal) : List String :=
  when (g.consumption.any fun s => s.good == .spirits || s.good == .wine) "departmental liquor and wine tax (Ley 788/2002 arts. 49-50, Ley 1816/2016): the ad valorem part (25 % licores, 20 % vinos) is taken on the line price less the tax, not on the DANE-certified price per 750 cc (grade B); a line without its strength (abvBp) pays no specific part; San Andres rates and the participacion of producing departments not distinguished"
  ++ when (g.consumption.any fun s => s.good == .cigarettes) "departmental cigarette tax (Ley 223/1995 art. 211, Ley 1393/2010 art. 6): the 10 % ad valorem part is taken on the line price, not the DANE-certified price (grade B); a line without its number of sticks (quantity) pays no specific part"
  ++ when (g.consumption.any fun s => s.good == .tobaccoOther) "departmental tax on picadura, rape, chimu and cigars (Ley 223/1995 art. 211): not charged (grade C)"

def families : List Family := [vatF, exciseF, deptF deptRules25]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if (coBasketActive g && !coBasketReady g) || (coBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !coBusinessReady g) then
    ["5111 grade C: explicitqualified2025nationalordinarysupplies required; unknownproducts/dates,inputcredits,exports orspecialterritories requireadditionalfacts"] else []) ++
  when (g.consumption.any fun s => s.good == .electricity || s.good == .water) "residential utilities taken as excluded (art. 476); the exclusion depends on the household's stratum and consumption"
  ++ when (!g.consumption.isEmpty) "food read as the excluded/exempt basic foods of arts. 424, 477; processed food is at 19 % (or 5 % under art. 468-1)"
  ++ when (g.consumption.any fun s => s.good == .communication) "INC on mobile services (art. 512-2): not charged"
  ++ deptNotes g
  ++ when (g.consumption.any fun s => s.good == .restaurants) "INC restaurantes: every restaurant amount taken as charged by a responsible (art. 512-13 small natural-person establishments are not responsible); IVA excluded under art. 426"
  ++ when (g.consumption.any fun s => s.good == .nonAlcoholic || s.good == .food) "bebidas ultraprocesadas: the line's sugar per 100 ml is read as the added sugar (a line without it pays nothing); exempt drinks of art. 513-1 (milk drinks, juices without added sugar, etc.) not distinguished; the 20 % tax on ultra-processed foods (art. 513-6 to 513-9) is not charged (the food line has no tariff heading)"
  ++ when (g.consumption.any fun s => s.good == .beer) "beer (Ley 223/1995 art. 189): the precio de venta al detallista read as the consumer price net of IVA (retail margin inside: upper bound); mezclas y refajos 20 % not distinguished"
  ++ when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "gasolina/ACPM national tax and carbon tax at the pure-fuel rates per US gallon: the ethanol share of E10 gasoline and the biodiesel share of the ACPM blend (Res. 000008 art. 1 num. 2: 98/2 to 90/10 lower rates) are not distinguished (upper bound); San Andres rates, frontier-zone exemption (Ley 1819 art. 220) and the sobretasa a la gasolina/ACPM (Ley 488/1998) not modelled"

/-- The generated 2026 year plan omits the base Consumption.unsupported
function. Preserve that plan and declare unresolved selected 2026 IVA facts
in the native wrapper; no unknown product/date is treated as a known exemption. -/
def coEventScope (g : CanonGlobal) : CanonGlobal :=
  let year := match (TaxKernel.K.«date».str g.raw).splitOn "-" with
    | [ys, _, _] => ys.toNat?.getD g.year
    | _ => g.year
  { g with year }

def wrap (m : GlobalModel) : GlobalModel :=
  { m with unsupported := fun args g =>
      let event := coEventScope g
      m.unsupported args g ++
      (if g.year == 2026 && ((coBasketActive event && !coBasketReady event) ||
        (coBusinessActive event && g.entity == .company && !g.company.sales.isEmpty && !coBusinessReady event)) then
        ["5111 uncomputed: selected ordinary domestic IVA requires valid dates matching the event year and declared product/supplier scope; company coOrdinary" ++ toString event.year ++ ", no input credits, imports, exports or special-territory facts. Unknown scope is not an assessed zero."]
       else []) }

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1190 } == 190
-- ET art. 468-1 num. 2: "los bienes sujetos a participación o impuesto al consumo de licores, vinos, aperitivos y
-- similares" at 5 % (2025 fix); beer (Ley 223 art. 185, a different consumption tax) stays at 19 %
#guard vat.embedded { good := .spirits, amount := 10500 } == 500
#guard vat.embedded { good := .wine, amount := 10500 } == 500
#guard vat.embedded { good := .beer, amount := 1190 } == 190
#guard vat.embedded { good := .food, amount := 1190 } == 0
#guard vat.embedded { good := .restaurants, amount := 10800 } == 0
#guard incRest { good := .restaurants, amount := 10800 } == 800
-- 2 litres at 10 g added sugar per 100 ml: $65 × 20; at 6 g: $38 × 20; at 4 g: nothing
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard bebidas.dutyOn { good := .nonAlcoholic, amount := 9000, quantity := 2000 } { sugarMg100ml := 10000 } == 1300
#guard bebidas.dutyOn { good := .nonAlcoholic, amount := 9000, quantity := 2000 } { sugarMg100ml := 6000 } == 760
#guard bebidas.dutyOn { good := .nonAlcoholic, amount := 9000, quantity := 2000 } { sugarMg100ml := 4000 } == 0
-- beer $11,900 paid: 10,000 net of IVA, 48 % = 4,800
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard cerveza { good := .beer, amount := 11900 } == 4800
-- 31 l in January / 334 l from February (the window shares of an undated 365 l): pesos per gallon / 3.785411784
#guard gas24.dutyOn { good := .petrol, amount := 0, quantity := 31000 } {} == 5934
#guard gas25.dutyOn { good := .petrol, amount := 0, quantity := 334000 } {} == 67268
#guard acpm24.dutyOn { good := .diesel, amount := 0, quantity := 31000 } {} == 5680
#guard acpm25.dutyOn { good := .diesel, amount := 0, quantity := 334000 } {} == 64384
#guard cGas24.dutyOn { good := .petrol, amount := 0, quantity := 31000 } {} == 1526
#guard cGas25.dutyOn { good := .petrol, amount := 0, quantity := 334000 } {} == 17464
#guard cAcpm24.dutyOn { good := .diesel, amount := 0, quantity := 31000 } {} == 1724
#guard cAcpm25.dutyOn { good := .diesel, amount := 0, quantity := 334000 } {} == 19736

-- 2025 fix guards (builder 5): 750 ml at 40 % for $100 000: 0.3 l x 45 600 = 13 680 (= 342 x 40); (100 000 - 13 680) / 1.25
-- = 69 056, x 25 % = 17 264; wine 750 ml at 12 % for $40 000: 2 772 (= 231 x 12) + 20 % x floor(37 228 / 1.2) = 6 204;
-- 20 cigarettes for $12 000: 4 068 + 1 200; a spirits line without strength: ad valorem only (100 000 / 1.25 x 25 %)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard licores25.dutyOn { good := .spirits, amount := 100000, quantity := 750, abvBp := 4000 } {} == 30944
#guard vinos25.dutyOn { good := .wine, amount := 40000, quantity := 750, abvBp := 1200 } {} == 8976
#guard cigarrillos25.dutyOn { good := .cigarettes, amount := 12000, quantity := 20000 } {} == 5268
#guard licores25.dutyOn { good := .spirits, amount := 100000 } {} == 20000

/- "The general VAT rate is 19%. However, certain services and goods are taxed at 5% and 0%." (PwC Colombia, Corporate - Other taxes, last reviewed 21 Jul 2026). Rates only; the class lists are not checked here. 5,950 * 19/119 = 950; 2,100 * 5/105 = 100. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Colombia, 2026)
#guard vat.embedded { good := .clothing, amount := 5950 } == 950
#guard vat.embedded { good := .spirits, amount := 2100 } == 100

end CoGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (CoGlobal.Consumption.coDate 2025 "2025-01-31") && !(CoGlobal.Consumption.coDate 2025 "2025-01-32")
#guard (CoGlobal.Consumption.coDate 2025 "2025-02-28") && !(CoGlobal.Consumption.coDate 2025 "2025-02-29")
#guard (CoGlobal.Consumption.coDate 2025 "2025-03-31") && !(CoGlobal.Consumption.coDate 2025 "2025-03-32")
#guard (CoGlobal.Consumption.coDate 2025 "2025-04-30") && !(CoGlobal.Consumption.coDate 2025 "2025-04-31")
#guard (CoGlobal.Consumption.coDate 2025 "2025-05-31") && !(CoGlobal.Consumption.coDate 2025 "2025-05-32")
#guard (CoGlobal.Consumption.coDate 2025 "2025-06-30") && !(CoGlobal.Consumption.coDate 2025 "2025-06-31")
#guard (CoGlobal.Consumption.coDate 2025 "2025-07-31") && !(CoGlobal.Consumption.coDate 2025 "2025-07-32")
#guard (CoGlobal.Consumption.coDate 2025 "2025-08-31") && !(CoGlobal.Consumption.coDate 2025 "2025-08-32")
#guard (CoGlobal.Consumption.coDate 2025 "2025-09-30") && !(CoGlobal.Consumption.coDate 2025 "2025-09-31")
#guard (CoGlobal.Consumption.coDate 2025 "2025-10-31") && !(CoGlobal.Consumption.coDate 2025 "2025-10-32")
#guard (CoGlobal.Consumption.coDate 2025 "2025-11-30") && !(CoGlobal.Consumption.coDate 2025 "2025-11-31")
#guard (CoGlobal.Consumption.coDate 2025 "2025-12-31") && !(CoGlobal.Consumption.coDate 2025 "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(CoGlobal.Consumption.coDate 2025 "2025-13-01") && !(CoGlobal.Consumption.coDate 2025 "2025-01-00")
-- provenance: property (independent expected value: Gregorian calendar, 2026 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (CoGlobal.Consumption.coDate 2026 "2026-01-31") && !(CoGlobal.Consumption.coDate 2026 "2026-01-32")
#guard (CoGlobal.Consumption.coDate 2026 "2026-02-28") && !(CoGlobal.Consumption.coDate 2026 "2026-02-29")
#guard (CoGlobal.Consumption.coDate 2026 "2026-03-31") && !(CoGlobal.Consumption.coDate 2026 "2026-03-32")
#guard (CoGlobal.Consumption.coDate 2026 "2026-04-30") && !(CoGlobal.Consumption.coDate 2026 "2026-04-31")
#guard (CoGlobal.Consumption.coDate 2026 "2026-05-31") && !(CoGlobal.Consumption.coDate 2026 "2026-05-32")
#guard (CoGlobal.Consumption.coDate 2026 "2026-06-30") && !(CoGlobal.Consumption.coDate 2026 "2026-06-31")
#guard (CoGlobal.Consumption.coDate 2026 "2026-07-31") && !(CoGlobal.Consumption.coDate 2026 "2026-07-32")
#guard (CoGlobal.Consumption.coDate 2026 "2026-08-31") && !(CoGlobal.Consumption.coDate 2026 "2026-08-32")
#guard (CoGlobal.Consumption.coDate 2026 "2026-09-30") && !(CoGlobal.Consumption.coDate 2026 "2026-09-31")
#guard (CoGlobal.Consumption.coDate 2026 "2026-10-31") && !(CoGlobal.Consumption.coDate 2026 "2026-10-32")
#guard (CoGlobal.Consumption.coDate 2026 "2026-11-30") && !(CoGlobal.Consumption.coDate 2026 "2026-11-31")
#guard (CoGlobal.Consumption.coDate 2026 "2026-12-31") && !(CoGlobal.Consumption.coDate 2026 "2026-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(CoGlobal.Consumption.coDate 2026 "2026-13-01") && !(CoGlobal.Consumption.coDate 2026 "2026-01-00")
-- B1 helper tests: end
