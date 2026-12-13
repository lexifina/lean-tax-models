import PyGlobal.Sub
import PyGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Paraguay 2025: IVA (5111); ISC (5121) unsupported

Source: Ley N° 6380/19 "De modernización y simplificación del sistema tributario nacional", DNIT portal text
(`world/B12-latin-america/py/src/l6380page.txt`; the act as enacted; later amendments not checked: grade B).
* **art. 90**: 5 % for a) rent of housing, c) the family basket (rice, pasta, vegetable oil, yerba mate, milk, eggs,
  flour, iodised salt), d), e) agricultural, horticultural, fruit and livestock products, f) "medicamentos de uso
  humano"; "g) 10% (diez por ciento) para todos los demás casos". art. 93: prices are quoted "con el IVA incluido".
* **art. 100** exonerations: 1 d) "Libros y periódicos"; i) "Los combustibles derivados del petróleo, incluidos los
  biocombustibles"; 3 a), d) interest and bank deposits; f) education; h) urban and interurban public passenger
  transport.
* **ISC, arts. 112-120**: the tables give "Tasa Máxima en %"; the rates in force are fixed by the executive (art. 120,
  decrees not read): unsupported.
-/

namespace PyGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon PyGlobal

/-- National Paraguay, both2025/2026: Ley6380/2019 art100(1)(i), retained in
Ley7067/2023 (10July2023) art1, amendedart100 page2: "Los combustibles derivados del petróleo,
incluidos los biocombustibles", under "Estarán exoneradas del presente impuesto".
Art100(4)(a) also exempts importation: "Los bienes cuya enajenación se exonera en el presente artículo".
Existing heatingOil denotes heating fuel oil; electricity, natural gas and heating equipment are separate classes.
Fixed exemption, no indexed amount. Complete official four-page act visually read2026-11-26:
https://www.dnit.gov.py/documents/20123/277628/LEY+N%C2%B0+7067+-+35322+-+2023+-+REF.+QUE+MODIFICA+ART+100+DE+LEY+6380-2019.pdf/7015a0a7-8481-091d-3bd2-4e063894f283?t=1689879289528
SHA256d146e9930d3526dc3aea58db3c7a1ef5d3afa3ecb75f4d0390b133563c6b2034.
VAT exemption does not determine any ISC/customs amount. Other taxable classes keep their ordinary VAT. -/
def vat : Vat :=
  { name := "Impuesto al Valor Agregado", standard := 1000, reduced := 500,
    classOf := fun gd => match gd with
      | .food | .medicines | .rent => .reduced
      | .books | .newspapers | .petrol | .diesel | .heatingOil | .financial | .education | .transport => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "Ley 6380/19 art. 90 (10 %; 5 % a), c)-f)), art. 100 1 d), i), 3 a), d), f), h)"

def vatF : Family := vatFamily "Impuesto al Valor Agregado" vat vatStatute .vat .central

/-! 2025 fix (builder 5, research c2025/py.json entry 3, B): ISC (Ley 6380/2019 arts. 112-131) at the rates the
executive fixed: Decreto 3109/2019 Anexo art. 8 as replaced by Decreto 8878/2023 art. 1 (tobacco 22 %) and art. 9
(named drinks: non-alcoholic beer 8 %, alcoholic beer 9 %, wines and distilled spirits 11 %;
Ley6380 art116(b) gives product names priority over strength). The base is read
as the price before ISC and IVA (Ley 6380 art. 112: ex-factory price or customs value), IVA 10 % on the ISC-inclusive
price (B; decree texts partly OCR). Not modelled (C): non-alcoholic drinks (named category and sugar content),
beer without its strength, fuels (temporary base decrees), the goods of art. 10. -/
def iscR (g : Good) (lo hi bp : Int) (what : String) : ExciseRule :=
  { good := g, name := "Impuesto Selectivo al Consumo", adValoremBp := bp, valueBase := .beforeTax, vatBp := 1000, minAbvBp := lo, maxAbvBp := hi,
    statute := s!"Ley 6380/2019 arts. 115-116; Decreto 3109/2019 Anexo {what}: {bp / 100} % (base before ISC and IVA)" }
/-- Ley6380/2019 art116(b): "Prevaleceran las denominaciones de las bebidas expresamente enunciadas
en cada numeral ... con independencia a su graduacion alcoholica". Decreto3109/2019 Annex9(2):
"Cervezas y sidras con alcohol" 9%; (3) "Vinos de frutas, naturales o dulces; champagne y equivalentes" 11%;
(4) "Conac, whisky, tequila, agua ardiente, ron, cocteles, vodka, gin, ginebra, pisco, canas" 11%.
National fixed rates for2025/2026; canonical wine/spirits denote those named products.
Original signed PDF page7, SHA2561ce409db5338568b8465c3dda3609f3a84d9c29f1ae748e363e110967d141c17:
https://www.dnit.gov.py/documents/47797/47809/Decreto+N%C2%B0+3109-19.pdf/b2360318-5991-335c-4b6e-812328d0de37?t=1681424015544
Current law: https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19 , fetched2026-11-26,
SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Decreto6885/2022 arts2,4 ended the temporary rates on30June2022. DNIT decree index read2026-11-26
lists no later beverage-rate change. Other packaged drinks require their own classification.
Missing beer strength still leaves the alcoholic/non-alcoholic category unknown. -/
def iscRules : List ExciseRule :=
  [iscR .cigarettes (-1) 100000 2200 "art. 8 (Decreto 8878/2023 art. 1), cigarrillos", iscR .tobaccoOther (-1) 100000 2200 "art. 8 (Decreto 8878/2023 art. 1), tabacos",
   iscR .beer 0 50 800 "art. 9, cerveza y sidra hasta 0,5 % vol",
   iscR .beer 50 100000 900 "art. 9(2), cervezas con alcohol; Ley 6380 art. 116(b), denominacion prevalece",
   iscR .wine (-1) 100000 1100 "art. 9(3), vinos y equivalentes; Ley 6380 art. 116(b), denominacion prevalece",
   iscR .spirits (-1) 100000 1100 "art. 9(4), bebidas destiladas enumeradas; Ley 6380 art. 116(b), denominacion prevalece"]
/-- National Paraguay, both2025/2026, existing final-product origin input.
Ley6380/2019 art107: "cuando sean de producción nacional"; art112 separately values imports.
Absent/blank origin retains the ordinary domestic basket convention. Supplied foreign or
malformed origin does not establish domestic production. No import assessment is inferred.
DNIT current act SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c;
URL/date/original quotes and conditions: owners/PY/DRINK_ORIGIN_REVIEW.md. -/
def domesticProductOrigin (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«origin».name with
  | .error _ => true
  | .ok (.str o) => let v := normOrigin o
                    v == "" || v == "PY" || v == "PRY" || v == "domestic"
  | _ => false

/-- Existing value rule and charge metadata, restricted to stated domestic production.
Array positions remain those of the original basket, including excluded lines. -/
def domesticValueCharges (t : GoodsValueTax) (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionV g).zipIdx.filterMap fun ((s, x, c, lv), i) =>
    if !domesticProductOrigin (js.getD i Lean.Json.null) then none else
    match t.lineOutcome g.year s x c lv with
    | .due v d st =>
      some (charge t.oecd t.name (pos s.amount) (fun _ => v) (fun _ => d)
        (event := s!"line {i + 1} ({s.good.name})")
        (level := t.level) (bearer := .consumer) (statute := st))
    | _ => none

def domesticValueOriginNotes (t : GoodsValueTax) (g : CanonGlobal) : List String :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    if t.selects s x && !domesticProductOrigin (js.getD i Lean.Json.null) then
      some s!"5121 {t.name}: line {i + 1}: stated origin is foreign or unreadable; domestic factory rule is not applicable, import assessment not computed (grade C)"
    else none

/-- Ley6380/2019 art112 and Decree3109/2019 Annex art3: the certified
factory base excludes ISC and IVA. Rates: Annex arts8-9, tobacco as amended
by Decree8878/2023 art1. Source: https://www.dnit.gov.py/
`statutoryExciseValue` supplies the legally determined domestic base directly in both 2025 and 2026.
Law art. 112: "excluidos el propio impuesto y el IVA"; Annex art. 3: "se le deducira el ISC y el IVA".
Official current law fetched 2026-11-26, SHA256 b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c. -/
/- National fixed base rule, both 2025 and 2026.
Ley6380/2019 art112: "el precio de venta en fábrica ... excluidos el propio impuesto y el IVA".
Decreto3109/2019 (19December2019), Annex3: "no se le adicionarán otros valores ...
con posterioridad a la comercialización en fábrica, ni se reducirán ... por descuentos
o bonificaciones". Existing exFactoryValue/manufacturerValue is the supplied statutory
net line value; retail amount does not replace it. No-price/return/special valuations
must already be reflected in that value; imported goods require their own customs base.
Rates unchanged: Annex9(1) "Cervezas y sidras sin alcohol"8%,9(2) "con alcohol"9%,
9(3) "Vinos de frutas, naturales o dulces"11%,9(4) namedspirits11%; Ley6380art116(b)
preserves named-category priority. Decreto8878/2023 (22February2023) art1/Annex8:
"Cigarrillos en general"22%, "Cigarros de cualquier clase"22% and listedmanufacturedtobacco22%.
No later tobacco/beverage change found in currentDNITindex read26November2026;
Decreto6885/2022 arts2/4 ended temporary beverage rates30June2022. No indexed amount.
Officialcurrentlaw https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19
SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Official3109PDF SHA2561ce409db5338568b8465c3dda3609f3a84d9c29f1ae748e363e110967d141c17;
official8878PDF SHA2564f22916b74ca1497f1abbdbddd48c2fd37d002cf8ce9a15575429790312514d2.
FullURLs, originalSpanishquotes and conditions: owners/PY/FACTORY_REVIEW.md.
Explicit amount-as-statutory-base has priority. Missing/invalid optional factory values
keep the inherited retail calculation; no new certification of that convention or imports. -/
/- National Paraguay, both 2025 and 2026.
Ley6380/2019 (25September2019), arts107-108: "cuando sean de producción nacional";
"Por importación se entenderá la introducción definitiva de bienes al territorio nacional".
Art112: "al que se adicionarán los tributos aduaneros aun cuando éstos tengan aplicación
suspendida, así como otros tributos que incidan en la operación, excluidos el propio impuesto
y el IVA". Domestic net factory value and retail spending do not establish that import base.
An explicit import or foreign/unreadable final-product origin leaves the assessment uncomputed;
iscImportNotes reports that limitation. The existing statutoryExciseValue contract is domestic.
Rates and ordinary domestic inputs are unchanged. No tax exemption or import rate is inferred.
Official DNIT current act fetched26November2026:
https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19
SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Sources, conditions and remaining valuation facts: owners/PY/ISC_IMPORT_SCOPE_REVIEW.md. -/
def iscChargesForYear (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.flatMap fun ((s, x), i) =>
    let j := js.getD i Lean.Json.null
    if x.imported || !domesticProductOrigin j then [] else
    let factory := (LineValueX.ofJson j).exFactoryValue
    -- Ley6380/2019 art107: "cuando sean de producción nacional"; art112 separates imports.
    -- Both2025/2026: explicit foreign or malformed origin cannot select a domestic factory base.
    let domesticOrigin := domesticProductOrigin j
    let direct := !x.imported && domesticOrigin && PyGlobal.PySub.ofText x.sub != PyGlobal.PySub.«statutoryExciseValue» && factory >= 0
    let rs := if PyGlobal.PySub.ofText x.sub == PyGlobal.PySub.«statutoryExciseValue» && !x.imported then
        iscRules.map fun r => { r with valueBase := .retail, vatBp := 0 }
      else iscRules
    ((rs.filter fun r => r.appliesTo g.year s x).take 1).map fun r =>
      if direct then
        let netRule := { r with valueBase := .retail, vatBp := 0 }
        charge .excise r.name (pos s.amount) (fun _ => factory)
          (fun _ => netRule.dutyOn { s with amount := factory } x)
          (event := if PyGlobal.PySub.ofText x.sub == PyGlobal.PySub.unstated then s.good.name else x.sub) (bearer := .consumer)
          (statute := r.statute ++ "; Ley6380/2019 art112 and Decreto3109/2019 Annex3: supplied statutory domestic factory line value excluding ISC/IVA, without later commercial margins or discount reductions; fixed2025/2026")
      else r.toCharge g.year s x

def iscImportNotes (g : CanonGlobal) : List String :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    if (x.imported || !domesticProductOrigin (js.getD i Lean.Json.null)) &&
        iscRules.any (fun r => r.appliesTo g.year s x) then
      some s!"5121 ISC: line {i + 1} ({s.good.name}): import or foreign/unreadable origin requires its adjusted import assessment; domestic factory value and retail spending are not substituted (Ley6380/2019 arts107-108,112; grade C)"
    else none

/-- National Paraguay, both2025/2026. Decreto3109/2019 (19December2019),
Annex9(1), signedPDFp7: "Cervezas y sidras sin alcohol ..." -- "8%".
Explicit consumption.abvBp=0 is a stated zero strength, unlike an absent or invalid field.
Ley6380/2019 art116(b): "Prevaleceran las denominaciones de las bebidas expresamente
enunciadas". Art112: "precio de venta en fabrica ... excluidos el propio impuesto y el IVA".
Existing exFactoryValue/manufacturerValue supplies that net domestic line value; existing
sub=statutoryExciseValue instead identifies amount as the same statutory base.
No factory-base inference from retail price and no import-base substitution.
https://www.dnit.gov.py/documents/47797/47809/Decreto+N%C2%B0+3109-19.pdf/b2360318-5991-335c-4b6e-812328d0de37?t=1681424015544
SHA2561ce409db5338568b8465c3dda3609f3a84d9c29f1ae748e363e110967d141c17.
https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19
SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Decreto6885/2022 arts2/4 ended temporary beverage rates on30June2022; current DNIT
decree index reviewed26November2026 identifies no later beverage-rate amendment.
Fixed rate, no indexed amount. Ordinary domestic supply/consumer-burden convention;
returns, packaging adjustments, exports and special regimes are not reconstructed.
Whole-unit floor is the model reporting convention, not certified invoice rounding. -/
def zeroBeerName : String := "Impuesto Selectivo al Consumo: cerveza sin alcohol"

def zeroBeerDeclared (j : Lean.Json) : Bool :=
  match j.getObjVal? TaxKernel.K.«abvBp».name with
  | .ok (.num n) => n.mantissa == 0
  | _ => false

def zeroBeerOutcome (s : Spend) (x : SpendX) (j : Lean.Json) : CustomsOutcome :=
  if s.good != .beer || s.abvBp != 0 then .none else
  if !zeroBeerDeclared j then
    .unknown "explicit numeric abvBp=0 is required for the zero-strength beer rule; missing, unreadable or rounded-to-zero strength is not that fact" else
  if x.imported then
    .unknown "zero-strength beer import requires its adjusted customs base; domestic factory value is not substituted" else
  if !domesticProductOrigin j then
    .unknown "zero-strength beer stated origin is foreign or unreadable; domestic factory rule is not applicable, import assessment not computed" else
  let b := if PyGlobal.PySub.ofText x.sub == PyGlobal.PySub.«statutoryExciseValue» then nonnegField j "amount"
    else (LineValueX.ofJson j).exFactoryValue
  if b < 0 then
    .unknown "zero-strength domestic beer needs net exFactoryValue/manufacturerValue or amount identified as statutoryExciseValue" else
  .due b (divR .down (b * 8) 100)
    "Decreto3109/2019 Annex9(1): cervezas sin alcohol8%; Ley6380/2019 arts107,109-112,116(b): supplied net domestic factory value excluding ISC/IVA; explicit zero ABV; fixed2025/2026, no retail or import-base inference"

def zeroBeerCharges (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    match zeroBeerOutcome s x (js.getD i Lean.Json.null) with
    | .due v d st => some (charge .excise zeroBeerName (pos s.amount) (fun _ => v) (fun _ => d)
        (event := s!"line {i + 1} (beer)") (bearer := .consumer) (statute := st))
    | _ => none

def zeroBeerNotes (g : CanonGlobal) : List String :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    match zeroBeerOutcome s x (js.getD i Lean.Json.null) with
    | .unknown why => some s!"5121 ISC beer: line {i + 1}: {why} (grade C)"
    | _ => none

/-- National Paraguay, 2025/2026. Ley6380/2019 arts109-112,116(a)-(b);
Decreto3109/2019 (19December2019), Annex9(5): "bebidas energeticas sin azucar",5%;
Annex9(6): "bebidas energizantes con azucar",5%. Art116(b): "Prevaleceran las
denominaciones ... con independencia ... al contenido de azucar o edulcorante calorico".
Named products retain5% even above the generic sugar bands; alcohol takes precedence under116(a).
Art112: "precio de venta en fabrica ... excluidos el propio impuesto y el IVA".
Existing sub=energyDrinks identifies the product; existing exFactoryValue/manufacturerValue
states the domestic manufacturer's line value excluding ISC and IVA. Retail amount is not a fallback.
Imported bases include customs taxes and other adjustments, not inferred from this value.
Official current act read2026-11-26:
https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19
SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Official decree PDFp7, read2026-11-26:
https://www.dnit.gov.py/documents/47797/47809/Decreto+N%C2%B0+3109-19.pdf/b2360318-5991-335c-4b6e-812328d0de37?t=1681424015544
SHA2561ce409db5338568b8465c3dda3609f3a84d9c29f1ae748e363e110967d141c17.
Fixed rate, no indexed figure. Current DNIT ISC index checked; no later change to this rate identified.
Factory-sale taxable-event and domestic-origin conventions follow existing consumption inputs;
refunds, returnable packaging and special regimes are not reconstructed from retail spending. -/
def energyDrink : GoodsValueTax :=
  { name := "Impuesto Selectivo al Consumo: bebidas energeticas",
    goods := [.nonAlcoholic], sub := PyGlobal.PySub.«energyDrinks».text, minAbvBp := -1, maxAbvBp := 0,
    imported := some false, value := .exFactory, rateBp := 500,
    statute := "Ley6380/2019 arts109-112,116(a)-(b); Decreto3109/2019 Annex9(5)-(6): named nonalcoholic energy drinks5%, domestic factory value excluding ISC/IVA; fixed2025/2026 rule" }

def energyNotes (g : CanonGlobal) : List String :=
  energyDrink.unknown g ++ domesticValueOriginNotes energyDrink g ++
  when ((consumptionX g).any fun (s, x) => s.good == .nonAlcoholic && PyGlobal.PySub.ofText x.sub == PyGlobal.PySub.«energyDrinks» &&
    (x.imported || s.abvBp != 0))
    "ISC energy drinks: imported adjusted customs base or alcohol-bearing product classification not computed (grade C)"

/-- National Paraguay, both2025/2026. Decreto3109/2019 (19December2019),
Annex9(5): "Agua tónica; jugos y néctares de fruta reducidos en caloría y los libres de azúcar;
gaseosas cero; gaseosas bajas en azúcar ... jugos y néctares de fruta con azúcar",5%;
Annex9(6): "Gaseosas con azúcar",5%. Ley6380/2019 art116(b): "Prevalecerán las
denominaciones ... con independencia ... al contenido de azúcar o edulcorante calórico".
Existing sub identifies actual products: tonicWater=agua tónica, fruitJuice=jugo de fruta,
fruitNectar=néctar de fruta, soda=gaseosa. Sugar alone does not establish these names.
Art116(a) gives alcohol priority; art130(2)-(4) separately exempts plain water, milk beverages,
plant-milk substitutes and registered medicines, not inferred from this classification.
Art112: "precio de venta en fábrica ... excluidos el propio impuesto y el IVA".
Existing exFactoryValue/manufacturerValue is the net domestic invoice line value; no retail fallback.
Imported goods require a separate adjusted customs base. Fixed rate, no annual indexed amount.
Decreto6885/2022 arts2/4 ended temporary rates on30June2022; no later beverage amendment
identified in current DNIT index read26November2026. Both target years reviewed.
Official signed decree PDFp7 visually read26November2026:
https://www.dnit.gov.py/documents/47797/47809/Decreto+N%C2%B0+3109-19.pdf/b2360318-5991-335c-4b6e-812328d0de37?t=1681424015544
SHA2561ce409db5338568b8465c3dda3609f3a84d9c29f1ae748e363e110967d141c17.
Current official Ley6380/2019 (25September2019), arts107,109-112,116,130:
https://www.dnit.gov.py/web/portal-institucional/w/d-ley-n-6380-19
SHA256b25dca84562552ecee71a80e2d1c7c28a47e7cd35ece05b12f5f8eddbf43937c.
Domestic supply/consumer-burden and zero/default nonalcoholic ABV follow existing basket conventions.
Exports, returns, special regimes and settlement are not reconstructed from retail spending. -/
def namedBeverageTypes : List String := ["tonicWater", "fruitJuice", "fruitNectar", "soda"]

def namedBeverages : List GoodsValueTax := namedBeverageTypes.map fun sub =>
  { name := "Impuesto Selectivo al Consumo: bebidas no alcoholicas nominadas",
    goods := [.nonAlcoholic], sub := sub, minAbvBp := -1, maxAbvBp := 0,
    imported := some false, value := .exFactory, rateBp := 500,
    statute := s!"Ley6380/2019 arts107,109-112,116(a)-(b),130; Decreto3109/2019 Annex9(5)-(6): named nonalcoholic {sub},5% of domestic factory value excluding ISC/IVA; product name prevails over sugar; fixed2025/2026 rule" }

def beverageNotes (g : CanonGlobal) : List String :=
  (namedBeverages.flatMap fun t => t.unknown g ++ domesticValueOriginNotes t g) ++
  when ((consumptionX g).any fun (s, x) => s.good == .nonAlcoholic && namedBeverageTypes.contains x.sub &&
    (x.imported || s.abvBp != 0))
    "ISC named nonalcoholic beverages: imported adjusted customs base or alcohol-bearing product classification not computed (grade C)" ++
  when ((consumptionX g).any fun (s, x) => s.good == .nonAlcoholic && PyGlobal.PySub.ofText x.sub != PyGlobal.PySub.«energyDrinks» &&
    !namedBeverageTypes.contains x.sub)
    "ISC nonalcoholic beverages: product subtype not computed; named category, exempt-product status and any applicable sugar band require classification (grade C)"

/-- Paraguay national ISC on classified Type III diesel imports, 2025/2026.
Existing sub=dieselTypeIII names the actual product; generic diesel is not classified by price or HS alone.
Existing imported=true denotes the import event, and quantity is thousandths of a litre.
Decreto3109/2019 Annex11 (19December2019), signedPDFp8: "Gasoil" -- "18%".
https://www.dnit.gov.py/documents/47797/47809/Decreto+N%C2%B0+3109-19.pdf/b2360318-5991-335c-4b6e-812328d0de37?t=1681424015544
SHA2561ce409db5338568b8465c3dda3609f3a84d9c29f1ae748e363e110967d141c17.
Decreto3349/2020 (14February2020), art2/replacedAnnex15, effective1March2020:
"tres mil setecientos setenta y siete con setenta y ocho centimos de guaranies ... por litro".
https://www.csj.gov.py/cache/lederes/G-34-18022020-D-3349.pdf
SHA256662b30faeb37d60f1389391b2a1df2c3322bfcb8699305dc603d2beb0f796ad4.
Decreto8896/2023 art2 restores3109andamendments from1April2023; currentDNITdecree index
read26November2026 identifies no later TypeIII change before7229. Full expiry-chain evidence in owner FUEL_REVIEW.
Decreto7229/2026 art1: "mil ochocientos ochenta y ocho con ochenta y nueve centimos ... por litro";
art2: "desde el dia siguiente al de la publicacion ... hasta el31de diciembre de2026".
ActualGazette307published13November2026, so the temporary base starts14November2026.
https://www.csj.gov.py/cache/lederes/G-307-13112026-D-7229.pdf
SHA256b2f3cec052389dfa1b23de487107fa7758da9d74b12630a8bfbd908c3cb921a3.
Bases stored in centimos:377778 /188889. Exact rational multiplication before one whole-unit floor,
the existing model reporting convention, not an independently certified invoice-rounding rule.
No retail-price inference, annual spreading across the2026change, marine-fuel substitution,
TypeIII-to-TypeI conversion, export/processing credit or special-regime reconstruction. -/
def dieselName : String := "Impuesto Selectivo al Consumo: gasoil tipo III"

/-- Decreto3349/2020 art2 (replaced Decreto3109 Annex15): Diesel Tipo C/Tipo III and Diesel Marino import base
"tres mil setecientos setenta y siete con setenta y ocho" centimos de guaranies a litre, in centimos. -/
def dieselBase3349Cents : Int := 377778
/-- Decreto7229/2026 art1: Type III import base "mil ochocientos ochenta y ocho con ochenta y nueve" centimos
de guaranies a litre, in centimos; art2: from the day after publication (Gazette 307, 13 November 2026). -/
def dieselBase7229Cents : Int := 188889
/-- Decreto3109/2019 Annex11: "Gasoil. 18%" (percent). -/
def gasoilRatePct : Int := 18

def dieselBaseCents (year : Nat) (date : String) : Option Int :=
  if year == 2025 && date == "" then some dieselBase3349Cents else
  match isoYmd? date with
  | some (y, m, d) =>
    if y != year then none else
    if year == 2025 then some dieselBase3349Cents else
    if year == 2026 then
      some (if m < 11 || (m == 11 && d < 14) then dieselBase3349Cents else dieselBase7229Cents)
    else none
  | none => none

/-- National Paraguay, both2025/2026: Decreto3349/2020 art2/replacedAnnex15:
"La base imponible para la importación ... del Diésel Marino será de tres mil
setecientos setenta y siete con setenta y ocho céntimos de guaraníes ... por litro".
Signed14February2020; art5 effective1March2020. OfficialGazette34,18February2020:
https://www.csj.gov.py/cache/lederes/G-34-18022020-D-3349.pdf
SHA256662b30faeb37d60f1389391b2a1df2c3322bfcb8699305dc603d2beb0f796ad4.
Decreto3109/2019 Annex11: "Gasoil" -- "18%" (source/hash above).
Decreto8416/2022 arts1-2 ends the historical6620reduction on31December2022;
currentDNITdecree index read26November2026 shows no marine-base/rate amendment.
Decreto7229/2026 art1 names TypeIII only, so its temporary base is not used here.
Existing sub=marineDiesel states actual product; imported marks the ordinary import.
Explicit quantity is thousandths of litre. Optional date must match the stated year.
No conversion/export/processing-credit or special-regime reconstruction. Fixed base,
not indexed. Exact base times18% before the existing whole-unit reporting floor. -/
def marineDieselName : String := "Impuesto Selectivo al Consumo: gasoil marino"

def marineDieselOutcome (g : CanonGlobal) (x : SpendX) (j : Lean.Json) : CustomsOutcome :=
  if !x.imported then .unknown "marine diesel import event not given; other production and settlement not computed" else
  let q := nonnegField j "quantity"
  if q < 0 then .unknown "nonnegative quantity in thousandths of a litre not given" else
  let validDate := x.date == TaxKernel.Global.DateIn.absent || (match isoYmd? x.date.text with
    | some (y, _, _) => y == g.year
    | none => false)
  if !(g.year == 2025 || g.year == 2026) || !validDate then
    .unknown "marine diesel import date must be valid in the stated2025or2026year" else
  .due (divR .down (q * dieselBase3349Cents) 100000) (divR .down (q * dieselBase3349Cents * gasoilRatePct) 10000000)
    "Decreto3349/2020 art2/replacedDecreto3109Annex15: marine diesel import base3777.78PYG/litre; Decreto3109/2019 Annex11: gasoil18%; fixed2025/2026base, TypeIII-only7229temporarybase does not apply; quantity in thousandths of litre, exact product before whole-unit reporting"

def dieselOutcome (g : CanonGlobal) (s : Spend) (x : SpendX) (j : Lean.Json) : CustomsOutcome :=
  if s.good != .diesel then .none else
  if PyGlobal.PySub.ofText x.sub == PyGlobal.PySub.«marineDiesel» then marineDieselOutcome g x j else
  if PyGlobal.PySub.ofText x.sub != PyGlobal.PySub.«dieselTypeIII» then .unknown "actual Type III product classification not given; other diesel classes not computed" else
  if !x.imported then .unknown "Type III import event not given; other production, conversion and settlement not computed" else
  let q := nonnegField j "quantity"
  if q < 0 then .unknown "nonnegative quantity in thousandths of a litre not given" else
  match dieselBaseCents g.year x.date.text with
  | none => .unknown "valid import date in the stated year required; no annual spreading across the2026base change"
  | some b =>
    let st := if b == dieselBase7229Cents then
        "Decreto7229/2026 arts1-2; Gazette30713November2026: TypeIIIimport base1888.89PYG/litre from14November through31December2026"
      else "Decreto3349/2020 art2/replacedDecreto3109Annex15; Decreto8896/2023 art2: TypeIIIimport base3777.78PYG/litre in2025and through13November2026"
    .due (divR .down (q * b) 100000) (divR .down (q * b * gasoilRatePct) 10000000)
      (st ++ "; Decreto3109/2019 Annex11: gasoil18%; quantity in thousandths of litre; exact base/rate product before whole-unit reporting")

def dieselCharges (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    match dieselOutcome g s x (js.getD i Lean.Json.null) with
    | .due v d st => some (charge .excise (if PyGlobal.PySub.ofText x.sub == PyGlobal.PySub.«marineDiesel» then marineDieselName else dieselName) (pos s.amount) (fun _ => v) (fun _ => d)
        (event := s!"line {i + 1} (diesel)") (bearer := .consumer) (statute := st))
    | _ => none

def dieselNotes (g : CanonGlobal) : List String :=
  let js := (TaxKernel.K.«consumption».arr g.raw).toList
  (consumptionX g).zipIdx.filterMap fun ((s, x), i) =>
    match dieselOutcome g s x (js.getD i Lean.Json.null) with
    | .unknown why => some s!"5121 ISC diesel: line {i + 1}: {why} (grade C)"
    | _ => none

def iscF : Family :=
  { name := "5121 Impuesto Selectivo al Consumo", covers := [.excise],
    run := fun _ g _ => iscChargesForYear g ++ domesticValueCharges energyDrink g ++ (namedBeverages.flatMap fun t => domesticValueCharges t g) ++ dieselCharges g ++ zeroBeerCharges g }
def iscDue (s : Spend) : List Int := (iscRules.filter (·.appliesTo 2025 s {})).map (·.dutyOn s {})

def families : List Family := [vatF, iscF]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G, pass 12): Constitución art. 179: \"Todo tributo, cualquiera sea su naturaleza o denominación, será establecido exclusivamente por la ley\" (`py/law/const_art-179.md`). no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: Ley 6380/19 arts. 85-100; Ley 6380/19 art. 21 (10 %); Ley 6380/19 art. 43 2 (IDU 15 %, non-resident); 1.x model (see its summary.json); Ley 6380/2019 arts. 53, 56, 59, 60; Ley 98/1992 (not read))." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  iscImportNotes g ++ energyNotes g ++ beverageNotes g ++ dieselNotes g ++ zeroBeerNotes g ++
  when (g.consumption.any fun s => s.good == .petrol) "ISC (Ley 6380/2019 arts. 112-131): petrol and beer without its strength not charged (grade C)"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || (s.good == .beer && s.abvBp != 0) || s.good == .wine || s.good == .spirits) "ISC on tobacco and alcoholic drinks: base read as the price before ISC and IVA (Ley 6380 art. 112); Decreto 3109/2019 rates partly from OCR (grade B)"
  ++ when (!g.consumption.isEmpty) "food read as the 5 % basket and fresh produce of art. 90 c)-e); other food is at 10 %"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1100 } == 100
#guard vat.embedded { good := .food, amount := 1050 } == 50
#guard vat.embedded { good := .petrol, amount := 1100 } == 0

-- 2025 fix guards (builder 5): prices that hold exactly 10 000 before ISC and IVA; named wine at 8 % vol retains its category rate
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard iscDue { good := .cigarettes, amount := 13420, quantity := 1000000 } == [2200]
#guard iscDue { good := .beer, amount := 11990, quantity := 1000000, abvBp := 500 } == [900]
#guard iscDue { good := .beer, amount := 11880, quantity := 1000000, abvBp := 40 } == [800]
#guard iscDue { good := .spirits, amount := 12210, quantity := 1000000, abvBp := 4000 } == [1100]
#guard iscDue { good := .wine, amount := 12210, quantity := 1000000, abvBp := 1250 } == [1100]
#guard iscDue { good := .wine, amount := 12210, quantity := 1000000, abvBp := 800 } == [1100]
#guard iscDue { good := .beer, amount := 11990, quantity := 1000000, abvBp := 1500 } == [900]

section O5BPins
open TaxKernel.Global
private def o5bDue : CustomsOutcome → Option (Int × Int)
  | .due v d _ => some (v, d) | _ => none
private def o5bG : CanonGlobal := { (default : CanonGlobal) with year := 2026 }
private def o5bQ (q : Int) : Lean.Json := Lean.Json.mkObj [("quantity", Lean.toJson q)]
-- provenance: statute (Decreto 7229/2026 art. 1 base 1.888,89 PYG/l from 14 Nov 2026; Decreto 3109/2019 Annex 11 gasoil 18 %:
-- 1 234,567 l x 1 888,89 = 2 331 961,26 -> 2 331 961; x 18 % = 419 753,03 -> 419 753 (whole-unit floor))
#guard o5bDue (dieselOutcome o5bG { good := .diesel, amount := 1 } { sub := "dieselTypeIII", imported := true, date := DateIn.ofString "2026-11-14" } (o5bQ 1234567)) == some (2331961, 419753)
-- provenance: statute (Decreto 3349/2020 art. 2 base 3.777,78 PYG/l, in force through 13 Nov 2026; gasoil 18 %:
-- 1 234,567 l x 3 777,78 = 4 663 922,52 -> 4 663 922; x 18 % = 839 506,05 -> 839 506)
#guard o5bDue (dieselOutcome o5bG { good := .diesel, amount := 1 } { sub := "dieselTypeIII", imported := true, date := DateIn.ofString "2026-11-13" } (o5bQ 1234567)) == some (4663922, 839506)
-- provenance: statute (Decreto 3349/2020 art. 2 Diesel Marino base 3.777,78 PYG/l; gasoil 18 %:
-- 2 345,678 l x 3 777,78 = 8 861 455,43 -> 8 861 455; x 18 % = 1 595 061,98 -> 1 595 061)
#guard o5bDue (dieselOutcome o5bG { good := .diesel, amount := 1 } { sub := "marineDiesel", imported := true } (o5bQ 2345678)) == some (8861455, 1595061)
-- provenance: statute (Decreto 3109/2019 Annex 9(1) cervezas sin alcohol 8 %: 1 234 567 x 8 % = 98 765,36 -> 98 765)
#guard o5bDue (zeroBeerOutcome { good := .beer, amount := 1, abvBp := 0 } { sub := "statutoryExciseValue" } (Lean.Json.mkObj [("abvBp", Lean.toJson (0:Int)), ("amount", Lean.toJson (1234567:Int))])) == some (1234567, 98765)
-- provenance: statute (Decreto 3109/2019 Annex 9(1) "hasta el 0,5% Vol." 8 %: at exactly 0,5 % vol, 11 880 incl. IVA 10 % and ISC 8 %
-- -> base 10 000, ISC 800; at 0,51 % vol Annex 9(2) 9 %: 10 800 / 1,09 = 9 908,26, ISC 891,74 -> 891)
#guard iscDue { good := .beer, amount := 11880, quantity := 1000000, abvBp := 50 } == [800]
#guard iscDue { good := .beer, amount := 11880, quantity := 1000000, abvBp := 51 } == [891]
-- provenance: statute (Decreto 3349/2020 art. 2 Diesel Marino base "tres mil setecientos setenta y siete con setenta y ocho
-- céntimos" = 3.777,78 PYG/l; Decreto 3109/2019 Annex 11 "Gasoil. 18%": 98 765,432 l x 3 777,78 = 373 114 073,70 -> 373 114 073;
-- x 18 % = 67 160 533,27 -> 67 160 533 (whole-unit floor; large quantity so each rounding step matters))
#guard o5bDue (dieselOutcome o5bG { good := .diesel, amount := 1 } { sub := "marineDiesel", imported := true } (o5bQ 98765432)) == some (373114073, 67160533)
end O5BPins

end PyGlobal.Consumption
