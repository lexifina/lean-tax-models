import ArGlobal.Sub
import ArGlobal.Place
import ArGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Argentina 2025: IVA (5111); impuestos internos (5121); fuel taxes unsupported

Source: Ley de Impuesto al Valor Agregado, t.o. 1997 (Ley 23.349 and amendments), Infoleg texto actualizado
(`ar/law/iva_23349_texact.htm`, fetched 2026-11-21; its latest amendment notes are Ley 27.743, B.O. 2024: the 2025
wording).
* **art. 28**: "La alícuota del impuesto será del veintiuno por ciento (21%)"; 27 % for gas, electricity and water
  supplied outside homes (not the household basket); "Estarán alcanzados por una alícuota equivalente al cincuenta por
  ciento (50%)": a) live animals, meat, fresh fruit and vegetables, flour, bread (the basket's food line read as these:
  10,5 %, flagged).
* **art. 7** exemptions: a) "Libros, folletos e impresos similares"; f) "El agua ordinaria natural, la leche fluida";
  h) 4) education services; 6), 7) health services by obras sociales and sanitary assistance; 16) financial
  placements and listed interest; 22) "La locación de inmuebles destinados" to housing.
* Impuestos internos (Ley 24.674) and the fuel taxes (Ley 23.966 Título III, amounts updated by decree) were not read
  in a dated text: unsupported.

Pass 6: **Impuesto sobre los Ingresos Brutos, Ciudad Autónoma de Buenos Aires** (5112, level state), Ley Tarifaria para
el año 2025, **Ley 6806** (B.O.C.B.A., promulgated 23 Dec 2024), Anexo Título I (`ar/law/ley6806_tarifaria_2025_anexo.pdf`,
ARCHIVE_INDEX.tsv), rates by activity and by the taxpayer's gross income of the previous year: art. 3 electricity, gas,
water 3,00 % (3,75 % above $1.670.000.000); art. 5 commerce, repairs and other services 3,00 % (5,00 % above
$303.200.000); art. 6 restaurants and hotels 3,00 % (4,50 %); art. 7 transport 2,00 %; art. 8 communications 3,00 %
(4,00 %); art. 9 real estate and rental services 3,00 % (5,00 %); art. 10 social and health services 3,00 % (4,75 %);
art. 11 education, community and personal services 3,00 % (5,00 %); art. 1 primary production 0 %. Grade A.
Model: a company's supplies (net amounts; exports out) at the rate of the activity read from each supply's good, the
band chosen by the year's turnover (the law reads the previous year's); financial and insurance services (arts. 12-14:
5,5-9 %) and manufacturing (art. 2: 1 % on sales to businesses) are not distinguished (taxed as commerce). Households:
the tax is inside consumer prices and is not added to the basket (no statutory incidence on the buyer).

**Pass 10 (2026-11-21): impuestos internos (Ley 24.674, InfoLEG texto actualizado id 38621, fetched 2026-11-21; `ar/law/ley24674_texact.*`).** Art. 15 (as substituted by Ley 27.742 art. 230, B.O. 8 Jul 2024, in force the next day): cigarettes "tributarán sobre el precio de venta al consumidor, inclusive impuestos, excepto el impuesto al valor agregado, un gravamen del setenta y tres por ciento (73%)". Art. 4: other rates on the precio neto de venta, which deducts the IVA débito fiscal (c) but "en ningún caso … el impuesto de esta ley". Art. 16: cigars 20 % (minimum per cigar, IPC-indexed: not applied). Art. 18: smoking tobacco 25 %. Art. 23 (Ley 27.430): whisky, brandy, gin, vodka, rum etc. 26 %; others by strength: 10°-29° and fraction 20 %, 30° and more 26 %; wines excluded. Art. 25: beer 14 % (SME craft 8 %), exempt up to 1,2° GL. Art. 26: non-alcoholic drinks 8 %. Ley 27.802 (B.O. 6 Mar 2026) repeals only the insurance, mobile, luxury and vehicle headings, from 2026. Grade A.
-/

namespace ArGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon ArGlobal

def vat : Vat :=
  { name := "Impuesto al Valor Agregado", standard := 2100, reduced := 1050,
    classOf := fun gd => match gd with
      | .food => .reduced
      | .books | .newspapers | .water | .education | .health | .financial | .rent => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Ley de IVA (t.o. 1997) art. 28 (21 %, 10,5 %), art. 7 a), f), h) 4), 6), 7), 16), 22)"

/-- Ley de IVA, texto ordenado1997, arts7(a),(f),(h)7/12 and28(a)3/5/7,(h),(i).
Official annotated consolidation:
https://servicios.infoleg.gob.ar/infolegInternet/anexos/40000-44999/42701/texact.htm
The selected clauses predate2025; the2026 irrigation addition is not used.
Explicit sub values establish the statutory product, provider, purchaser and prior-tax
qualification. Ordinary registered suppliers only; no inference of simplified status,
registration, input credits or provincial gross-receipts liability. The latter remains
a separate existing charge. Integral currency arithmetic follows the existing interface. -/
/- National IVA qualifications apply in both 2025 and 2026. Official held
`ar/law/iva_23349_texact.htm`, consolidated text read 2026-11-26,
https://servicios.infoleg.gob.ar/infolegInternet/anexos/40000-44999/42701/texact.htm
SHA256 180b1380c820cbabc572b707b540e9299e074423fcad4f69b920b06167eb3244.
Art.28: "La alícuota del impuesto será del veintiuno por ciento (21%)";
reduced provisions: "cincuenta por ciento (50%) de la establecida en el primer párrafo";
metered utility provision: "veintisiete por ciento (27%)" subject to place/buyer facts.
The existing product/payer sub keys establish arts.7(a),(f),(h)7/12 and28(a)3/7,(h),(i)
conditions. The legacy `arRegistered2025` spelling identifies the ordinary registered
supplier profile; the line/event date supplies the year. No new confirmation flag.
Ley27802 art.189 adds only agroindustrial irrigation electricity to art.28(m)
from 2026-04-01; that distinct use is not established by these product keys.
Both supported years are non-leap years; reject a date from another rule year. -/
def arDate (year : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    (year == 2025 || year == 2026) && ys == toString year && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def arRate (gd : Good) (sub : String) : Option Int :=
  match gd, sub with
  | .other, "arOrdinaryDomestic" => some 2100
  | .food, "arFreshFruitVegetables" | .food, "arQualifyingWheatBakery" => some 1050
  | .food, "arRice" | .food, "arMilkOtherBuyer" => some 2100
  | .food, "arQualifyingMilkFinalConsumer" | .books, "arQualifyingPublication" => some 0
  | .medicines, "arAuthorisedHumanMedicineResaleTaxPaid" => some 0
  | .medicines, "arHumanMedicineFirstSale" => some 2100
  | .transport, "arDomesticTaxiAtMost100km" | .health, "arQualifyingSocialSecurityCare" => some 0
  | .transport, "arDomesticPassengerNonexempt" | .health, "arNonexemptPrepaidCare" => some 1050
  | .health, "arPrivateDirectCare" => some 2100
  | _, _ => none

def arStatute : String := "LeyIVA7(a)/(f)/(h)7/12;28(a)3/5/7,(h)/(i),secondparagraph: explicit2025/2026qualifications; https://servicios.infoleg.gob.ar/infolegInternet/anexos/40000-44999/42701/texact.htm"

def arBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => ArGlobal.ArScope.ofText x.sub == .scoped

def arBasketReady (g : CanonGlobal) : Bool :=
  arDate g.year (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported
    && (x.date == TaxKernel.Global.DateIn.absent || arDate g.year x.date.text) && (arRate s.good x.sub).isSome)

def arBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !arBasketActive g then [vat.basketCharge g.consumption vatStatute] else
  if !arBasketReady g then [] else
  let due := isum ((consumptionX g).map fun (s,x) =>
    let bp := (arRate s.good x.sub).getD 0
    divR .down (s.amount*bp) (BP+bp))
  [charge .vat vat.name (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer) (statute := arStatute)]

def arBusinessActive (g : CanonGlobal) : Bool :=
  (TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)).startsWith "ar"

/- Ley27802 art189, BO2026-03-06, effective2026-04-01:
"La provisión de energía eléctrica utilizada en sistemas y/o equipos de riego
con destino al sector agroindustrial" enters IVA art28(m)'s half-standard-rate list
(10.5% = half of art28's21%). National rule, not a provincial tariff.
Official held y2026/research/src/ar/r1/ley27802.htm, SHA256
0757bbc5a2900d8f2d70492cda595c735c55a510aff0e36fca42add93296091e,
https://servicios.infoleg.gob.ar/infolegInternet/anexos/420000-424999/423680/norma.htm.
The sub describes this electricity use; it is not a confirmation of tax treatment.
Earlier dates retain ordinary metered-utility buyer/premises conditions.
The qualified company path already requires a valid common supply date. -/
def arSupplyRate (g : CanonGlobal) (s : Supply) (j co : Lean.Json) : Option Int :=
  let sub := TaxKernel.K.«sub».str j
  if sub == "arAgroindustrialIrrigationElectricity" && s.good != .electricity then none else
  if sub == "arAgroindustrialIrrigationElectricity" && g.year == 2026
    && decide ("2026-04-01" ≤ TaxKernel.K.«date».str g.raw) then some 1050 else
  if sub == "arMeteredUtility" || sub == "arAgroindustrialIrrigationElectricity" then
    let status := TaxKernel.K.«vatUtilityBuyerStatus».str co
    if ![Good.electricity, .gas, .water].contains s.good
      || !["registered", "simplified", "consumer", "other"].contains status
      || !(co.getObjValAs? Bool "vatUtilityNonResidential").isOk then none else
    some (if TaxKernel.K.«vatUtilityNonResidential».bool co false
      && ["registered", "simplified"].contains status then 2700 else 2100)
  else arRate s.good (TaxKernel.K.«sub».str j)

def arRates (g : CanonGlobal) : List (Option Int) :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  let raw := TaxKernel.K.«sales».arr co
  g.company.sales.zipIdx.map fun (s,i) => arSupplyRate g s ((raw[i]?).getD Lean.Json.null) co

def arBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  arDate g.year (TaxKernel.K.«date».str g.raw)
  && TaxKernel.K.«vatRegime».str co == "arRegistered2025"
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (arRates g).all (·.isSome)

def arBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !arBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !arBusinessReady g then [] else
  let due := isum ((g.company.sales.zip (arRates g)).map fun (s,r) => divR .down (s.net*r.getD 0) BP)
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer) (statute := arStatute)]

def vatF : Family :=
  { name := "Impuesto al Valor Agregado", covers := [.vat], run := fun _ g _ => arBasket g ++ arBusiness g }

/-- CABA Ley Tarifaria 2025 (Ley 6806) Anexo arts. 3-11: rate in bp for a supply of a good, by turnover band. -/
def iibbRate (big : Bool) (bigCommerce : Bool) (gd : Good) : Int :=
  match gd with
  | .restaurants | .hotels => if big then 450 else 300
  | .transport => 200
  | .communication => if big then 400 else 300
  | .rent => if big then 500 else 300
  | .health => if big then 475 else 300
  | .education | .recreation => if big then 500 else 300
  | .electricity | .gas | .water => if big then 375 else 300
  | _ => if bigCommerce then 500 else 300

def iibb (co : Company) : Int :=
  let big := decide (co.turnover > 1670000000)
  let bigC := decide (co.turnover > 303200000)
  isum ((co.sales.filter (fun s => !s.exported)).map fun s => divR .down (iibbRate big bigC s.good * pos s.net) BP)

/- CABA gross receipts: Ley6806/6927 art1 City scope, official act URL/version/hashes
in owners/AR/law/CABA_SCOPE_SOURCES.json. The company's stated region wins;
the top-level region is used when the company gives none. Empty retains the
existing CABA reference-place convention. A different stated place is unpriced. -/
def cabaCompany (g : CanonGlobal) : Bool :=
  let region := if ArGlobal.ArPlace.ofText g.company.region == ArGlobal.ArPlace.unstated then TaxKernel.K.«region».str g.raw else g.company.region
  region == "" || region == "CABA"

def iibbF : Family :=
  { name := "5112 impuesto sobre los ingresos brutos (CABA)", covers := [.salesTax],
    run := fun _ g _ =>
      if g.entity != .company || g.company.sales.isEmpty || !cabaCompany g then [] else
      [charge .salesTax "Impuesto sobre los Ingresos Brutos (CABA)" (isum (g.company.sales.map (·.net))) id (fun _ => iibb g.company)
        (event := "sales") (level := .state)
        (statute := "Ley 6806 (Ley Tarifaria CABA 2025) Anexo arts. 3, 5-11: 3 % / 2 % transport / higher rates above $303.200.000 (commerce) or $1.670.000.000")] }

/-! Pass 10: impuestos internos (Ley 24.674). Art. 15: cigarettes 73 % of the consumer price including taxes but
excluding IVA; art. 4: the other rates on the net sale price, which excludes the IVA (c) but never the internal tax
itself: both are a rate on the price net of IVA (`valueBase := .netOfVat`). -/
def intRule (good : Good) (name : String) (bp : Int) (lit : String) (sub : String := "") (lo : Int := -1) (hi : Int := 100000) : ExciseRule :=
  { good, name, sub, adValoremBp := bp, valueBase := .netOfVat, vatBp := 2100, minAbvBp := lo, maxAbvBp := hi,
    statute := "Ley 24.674 (Ley de Impuestos Internos, InfoLEG texto actualizado id 38621) " ++ lit }

def internos : List ExciseRule :=
  [intRule .cigarettes "Impuestos internos (cigarrillos)" 7300 "art. 15 (73 %, Ley 27.742 art. 230, from 9 Jul 2024)",
   intRule .tobaccoOther "Impuestos internos (cigarros y cigarritos)" 2000 "art. 16 (20 %)" (sub := ArGlobal.ArSub.«cigar».text),
   intRule .tobaccoOther "Impuestos internos (tabacos para fumar)" 2500 "art. 18 (25 %)",
   intRule .beer "Impuestos internos (cervezas, exentas hasta 1,2° GL)" 0 "art. 25 third para. (exempt up to 1,2° GL)" (lo := 0) (hi := 120),
   intRule .beer "Impuestos internos (cervezas)" 1400 "art. 25 (14 %)",
   intRule .spirits "Impuestos internos (bebidas alcohólicas 1a clase)" 2000 "art. 23 c) (i) (20 %, 10° to 29° GL and fraction)" (lo := 999) (hi := 2999),
   intRule .spirits "Impuestos internos (bebidas alcohólicas)" 2600 "art. 23 a), b), c) (ii) (26 %)",
   intRule .nonAlcoholic "Impuestos internos (bebidas analcohólicas)" 800 "art. 26 (8 %)"]

def internosF : Family := exciseRuleFamily "impuestos internos (Ley 24.674)" internos (firstOnly := true)

/-- 2025 fix (builder 5, research reviewer I2 c2025/ar.json entry 11): impuesto interno sobre seguros, Ley 24.674 Tít. II
Cap. V art. 27 (Ley 27.430 art. 113): "pagarán un impuesto del uno por mil (1) sobre las primas de seguros que
contraten", work-accident insurance 2,5 %, general-risk premiums placed with insurers abroad 23 %; no suspension in force
in 2025 (the last, Decreto 1111/2017, ran to 31.12.2018). The line's amount is the premium with the tax: the base is
the amount before the tax. "sub" "workAccident" picks 2,5 %; an imported line (insurer abroad) 23 %. -/
def segName : String := "Impuesto interno sobre seguros"
def segRules (validTo : Option TaxKernel.Global.CalDay := none) : List ExciseRule :=
  [{ good := .insurance, sub := ArGlobal.ArSub.«workAccident».text, name := segName, adValoremBp := 250, valueBase := .beforeTax, validTo := validTo, statute := "Ley 24.674 art. 27: seguros de accidente de trabajo 2,5 %" },
   { good := .insurance, imported := some true, name := segName, adValoremBp := 2300, valueBase := .beforeTax, validTo := validTo, statute := "Ley 24.674 art. 27: 23 % sobre las primas de riesgo generales con aseguradoras del exterior" },
   { good := .insurance, name := segName, adValoremBp := 10, valueBase := .beforeTax, validTo := validTo, statute := "Ley 24.674 art. 27 (Ley 27.430 art. 113): uno por mil sobre las primas" }]

def segFor (rs : List ExciseRule) : Family :=
  { name := "5120 impuesto interno sobre seguros", covers := [.goodsOther],
    run := fun _ g _ => (exciseRuleCharges rs g (firstOnly := true)).map fun ch => { ch with oecd := .goodsOther } }

def segF : Family := segFor (segRules)

def families : List Family := [vatF, iibbF, internosF, segF]

def absent : List Absent :=
  []

def notes : List String := ["Wine pays no impuestos internos: art. 23 classifies drinks of 10° GL or more as alcoholic drinks 'excluidos los vinos', art. 26 excludes wines (Ley 24.674, InfoLEG texto actualizado)."]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  when (g.entity == .company && !g.company.sales.isEmpty && !cabaCompany g) "CABA gross receipts tariff not applied to a different stated company region; that region remains unpriced" ++
  (if arBasketActive g && !g.consumption.isEmpty && !arBasketReady g then
    ["5111 grade C: explicit2025/2026domestic product/provider qualification and valid date required; unknown, imported or mixed unqualified basket unpriced"] else []) ++
  (if arBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !arBusinessReady g then
    ["5111 grade C: explicit2025/2026registered supplier and product/buyer qualification required; unknown status, input adjustment, exports and invalid date unpriced"] else []) ++
  when (!arBasketActive g && (g.consumption.any fun s => s.good == .medicines || s.good == .transport || s.good == .insurance)) "medicines, passenger transport and insurance: the exemptions / 10,5 % cases for them were not read item by item: taxed at 21 %"
  ++ when (!g.consumption.isEmpty && !arBasketActive g) "food read as the fresh foods, flour and bread of art. 28 a) (10,5 %); other food is at 21 %; IIBB (provincial gross receipts tax) inside prices is not modelled here"
  ++ when (g.entity == .company && !g.company.sales.isEmpty) "ingresos brutos (CABA): activity read from each supply's good (financial 5.5-9 % and manufacturing 1 % not distinguished); band by the year's turnover (the law uses the previous year's); other provinces not modelled"
  ++ when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "impuesto a los combustibles líquidos y al dióxido de carbono (Ley 23.966 Título III): 2025 amounts set by decree (deferred updates) not read: not charged"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .spirits || s.good == .nonAlcoholic) "impuestos internos: the statutory base is the manufacturer's or importer's net sale (art. 4), read from the consumer price net of IVA (includes the retail margin: upper bound; art. 15 cigarettes are on the consumer price, exact); tobaccoOther is cigars (art. 16, 20 %) only when sub = cigar, otherwise smoking tobacco (art. 18, 25 %); the minimum taxes of art. 16 (cigars, IPC-indexed) and the art. s/n after art. 14 executive rate changes are not applied; craft beer of SMEs (8 %), fruit-juice drinks (4 %/5 %), mineral waters (4 %) and caffeine/taurine drinks (10 %) are not distinguished; spirits without a strength are taxed at 26 %"
  ++ when (g.consumption.any fun s => s.good == .insurance) "5120 impuesto interno sobre seguros: 1 per mille, 2,5 % with sub workAccident, 23 % on an imported line (insurer abroad); repealed from 1.4.2026 (Ley 27.802 art. 195)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1210 } == 210
#guard vat.embedded { good := .food, amount := 1105 } == 105
#guard vat.embedded { good := .books, amount := 1210 } == 0
#guard iibb { turnover := 1000, sales := [{ good := .clothing, net := 1000 }] } == 30
#guard iibb { turnover := 400000000, sales := [{ good := .clothing, net := 400000000 }] } == 20000000
-- a pack at 1.210: 73 % of the 1.000 net of IVA
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (internos.head!.dutyOn { good := .cigarettes, amount := 1210, quantity := 20000 } {}) == 730
-- rules selected for beer 12.100 at 5 % vol: only 14 %; at 1 % vol the exemption first (firstOnly charges it alone)
#guard (internos.filter (·.appliesTo 2025 { good := .beer, amount := 12100, abvBp := 500 } {})).map (·.dutyOn { good := .beer, amount := 12100, abvBp := 500 } {}) == [1400]
#guard (internos.filter (·.appliesTo 2025 { good := .beer, amount := 12100, abvBp := 100 } {})).map (·.dutyOn { good := .beer, amount := 12100, abvBp := 100 } {}) == [0, 1400]
-- spirits 12.100: 20 % first at 25 % vol, only 26 % at 40 % vol
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (internos.filter (·.appliesTo 2025 { good := .spirits, amount := 12100, abvBp := 2500 } {})).map (·.dutyOn { good := .spirits, amount := 12100, abvBp := 2500 } {}) == [2000, 2600]
#guard (internos.filter (·.appliesTo 2025 { good := .spirits, amount := 12100, abvBp := 4000 } {})).map (·.dutyOn { good := .spirits, amount := 12100, abvBp := 4000 } {}) == [2600]

-- 2025 fix guards (builder 5): premium 10 000 + tax: 1 per mille -> 10; work accident 2,5 % -> 250; insurer abroad 23 % -> 2 300
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (((segRules).filter (·.appliesTo 2025 { good := .insurance, amount := 10010 } {})).head?.map (·.dutyOn { good := .insurance, amount := 10010 } {})) == some 10
#guard (((segRules).filter (·.appliesTo 2025 { good := .insurance, amount := 10250 } { sub := "workAccident" })).head?.map (·.dutyOn { good := .insurance, amount := 10250 } { sub := "workAccident" })) == some 250
#guard (((segRules).filter (·.appliesTo 2025 { good := .insurance, amount := 12300 } { imported := true })).head?.map (·.dutyOn { good := .insurance, amount := 12300 } { imported := true })) == some 2300

end ArGlobal.Consumption


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: Gregorian calendar, 2025 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (ArGlobal.Consumption.arDate 2025 "2025-01-31") && !(ArGlobal.Consumption.arDate 2025 "2025-01-32")
#guard (ArGlobal.Consumption.arDate 2025 "2025-02-28") && !(ArGlobal.Consumption.arDate 2025 "2025-02-29")
#guard (ArGlobal.Consumption.arDate 2025 "2025-03-31") && !(ArGlobal.Consumption.arDate 2025 "2025-03-32")
#guard (ArGlobal.Consumption.arDate 2025 "2025-04-30") && !(ArGlobal.Consumption.arDate 2025 "2025-04-31")
#guard (ArGlobal.Consumption.arDate 2025 "2025-05-31") && !(ArGlobal.Consumption.arDate 2025 "2025-05-32")
#guard (ArGlobal.Consumption.arDate 2025 "2025-06-30") && !(ArGlobal.Consumption.arDate 2025 "2025-06-31")
#guard (ArGlobal.Consumption.arDate 2025 "2025-07-31") && !(ArGlobal.Consumption.arDate 2025 "2025-07-32")
#guard (ArGlobal.Consumption.arDate 2025 "2025-08-31") && !(ArGlobal.Consumption.arDate 2025 "2025-08-32")
#guard (ArGlobal.Consumption.arDate 2025 "2025-09-30") && !(ArGlobal.Consumption.arDate 2025 "2025-09-31")
#guard (ArGlobal.Consumption.arDate 2025 "2025-10-31") && !(ArGlobal.Consumption.arDate 2025 "2025-10-32")
#guard (ArGlobal.Consumption.arDate 2025 "2025-11-30") && !(ArGlobal.Consumption.arDate 2025 "2025-11-31")
#guard (ArGlobal.Consumption.arDate 2025 "2025-12-31") && !(ArGlobal.Consumption.arDate 2025 "2025-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(ArGlobal.Consumption.arDate 2025 "2025-13-01") && !(ArGlobal.Consumption.arDate 2025 "2025-01-00")
-- provenance: property (independent expected value: Gregorian calendar, 2026 is not a leap year; month lengths 31, 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31; dates are YYYY-MM-DD as the input schema documents)
#guard (ArGlobal.Consumption.arDate 2026 "2026-01-31") && !(ArGlobal.Consumption.arDate 2026 "2026-01-32")
#guard (ArGlobal.Consumption.arDate 2026 "2026-02-28") && !(ArGlobal.Consumption.arDate 2026 "2026-02-29")
#guard (ArGlobal.Consumption.arDate 2026 "2026-03-31") && !(ArGlobal.Consumption.arDate 2026 "2026-03-32")
#guard (ArGlobal.Consumption.arDate 2026 "2026-04-30") && !(ArGlobal.Consumption.arDate 2026 "2026-04-31")
#guard (ArGlobal.Consumption.arDate 2026 "2026-05-31") && !(ArGlobal.Consumption.arDate 2026 "2026-05-32")
#guard (ArGlobal.Consumption.arDate 2026 "2026-06-30") && !(ArGlobal.Consumption.arDate 2026 "2026-06-31")
#guard (ArGlobal.Consumption.arDate 2026 "2026-07-31") && !(ArGlobal.Consumption.arDate 2026 "2026-07-32")
#guard (ArGlobal.Consumption.arDate 2026 "2026-08-31") && !(ArGlobal.Consumption.arDate 2026 "2026-08-32")
#guard (ArGlobal.Consumption.arDate 2026 "2026-09-30") && !(ArGlobal.Consumption.arDate 2026 "2026-09-31")
#guard (ArGlobal.Consumption.arDate 2026 "2026-10-31") && !(ArGlobal.Consumption.arDate 2026 "2026-10-32")
#guard (ArGlobal.Consumption.arDate 2026 "2026-11-30") && !(ArGlobal.Consumption.arDate 2026 "2026-11-31")
#guard (ArGlobal.Consumption.arDate 2026 "2026-12-31") && !(ArGlobal.Consumption.arDate 2026 "2026-12-32")
-- provenance: property (independent expected value: calendar, there is no month 13 and no day 0)
#guard !(ArGlobal.Consumption.arDate 2026 "2026-13-01") && !(ArGlobal.Consumption.arDate 2026 "2026-01-00")
-- B1 helper tests: end
