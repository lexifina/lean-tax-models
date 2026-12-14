import EcGlobal.Sub
import EcGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Ecuador 2025: IVA (5111); ICE (5121) unsupported

Source: Ley de Régimen Tributario Interno, official SRI consolidation "Última reforma: 24 de octubre de 2025" (PDF metadata 2025-10-31; SHA-256 850ced1bc295596c2519dfdae69363f91a19c9e728b7d663e7ca631a064b4a32; https://www.sri.gob.ec/o/sri-portlet-biblioteca-alfresco-internet/descargar/67a341b5-cb7d-4de3-bd9b-b1f0a25b603d/Ley%20de%20R%c3%a9gimen%20Tributario%20Interno.pdf), which carries every 2024-2025 amendment note.
* **art. 65**: "La tarifa del impuesto al valor agregado es del 13%" … "En ningún caso la tarifa podrá ser inferior al
  13% ni mayor al 15%"; D.E. 470, Registro Oficial Suplemento 700 (10 Dec 2024): "se mantiene la modificación de la tarifa general … del 13% al 15% para el año 2025": 15% (2025).
* **art. 55** (tarifa cero, goods): 1-3 food in its natural state, milk, bread, sugar, oils and listed staples (the
  basket's food line is read as these: processed food is taxed, flagged); 6 medicines; 7 "Papel bond, papel periódico
  y libros"; 11 "Energía Eléctrica".
* **art. 56** (tarifa cero, services): 1 passenger transport; 2 health; 3 rent of housing; 4 water, sewerage; 5
  education. (Num. 11, financial services, derogated by DLE 742 of 2023: their present treatment not read.)
* **ICE, art. 82**: the Grupo I ad valorem table is "ver Registro Oficial Suplemento 111 de 31 de diciembre de 2019,
  página 17" (not in the text) and the specific rates for cigarettes and alcohol are adjusted every year (art. 82,
  Disposición: "ajustada anualmente"): unsupported.
-/

namespace EcGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon EcGlobal

def vat : Vat :=
  { name := "Impuesto al Valor Agregado", standard := 1500,
    classOf := fun gd => match gd with
      | .food | .medicines | .books | .newspapers | .electricity | .water | .transport | .health | .rent | .education => .zero
      | .financial | .insurance => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

def vatStatute : String := "LRTI art. 65 (2025: 15%; text: \"La tarifa del impuesto al valor agregado es del 13%\"; \"En ningún caso la tarifa podrá ser inferior al 13% ni mayor al 15%\"; D.E. 470, R.O. Suplemento 700, 10 Dec 2024: 15% for 2025); arts. 55 num. 1-3, 6, 7, 11 and 56 num. 1-5; SRI official consolidation (last reform 24 Oct 2025, PDF metadata 2025-10-31, SHA-256 850ced1bc295596c2519dfdae69363f91a19c9e728b7d663e7ca631a064b4a32): https://www.sri.gob.ec/o/sri-portlet-biblioteca-alfresco-internet/descargar/67a341b5-cb7d-4de3-bd9b-b1f0a25b603d/Ley%20de%20R%c3%a9gimen%20Tributario%20Interno.pdf"

/-- SRI LRTI2025 arts55/56/65: explicit qualified domestic supplies through24October2025. No input credits or threshold inference. -/
def ecDate (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
    && (month < 10 || (month == 10 && day <= 24))
  | _ => false

def ecLineDate (raw : Lean.Json) (g : CanonGlobal) : String :=
  let date := TaxKernel.K.«date».str raw
  if date == "" then TaxKernel.K.«date».str g.raw else date

def ecRate (good : Good) (sub : String) : Option Int :=
  match good, sub with
  | .other, "ecOrdinaryDomestic" => some 1500
  | .food, "ecNaturalFoodArticle55" => some 0
  | .food, "ecProcessedFoodOutsideLists" => some 1500
  | .food, "ecDomesticMilkArticle55" => some 0
  | .food, "ecDomesticCannedTuna" => some 0
  | .food, "ecRefinedOliveOil" => some 1500
  | .food, "ecEdibleOilNotOlive" => some 0
  | .food, "ecBread" => some 0
  | .food, "ecPasta" => some 0
  | .books, "ecPrintedBook" => some 0
  | .newspapers, "ecNewsprintPaperStock" => some 0
  | .newspapers, "ecPrintedNewspaperOutsideLists" => some 1500
  | .other, "ecInsulinPump" => some 0
  | .other, "ecPacemaker" => some 0
  | .medicines, "ecMedicineOnApplicableList" => some 0
  | .electricity, "ecElectricEnergy" => some 0
  | .transport, "ecDomesticLandPassenger" => some 0
  | .transport, "ecDomesticWaterPassenger" => some 0
  | .transport, "ecDomesticAirPassengerOutsideSpecialRules" => some 1500
  | .rent, "ecExclusiveResidentialRegulatoryConditions" => some 0
  | .rent, "ecCommercialPremises" => some 1500
  | .rent, "ecAgriculturalLand" => some 0
  | .water, "ecPublicPotableWaterService" => some 0
  | .education, "ecEducationAllLevels" => some 0
  | .health, "ecHealthService" => some 0
  | .health, "ecChildDayCare" => some 0
  | .health, "ecElderlyHome" => some 0
  | .insurance, "ecLifeHealthPersonalAccidentArticle56" => some 0
  | .insurance, "ecGeneralPropertyOutsideArticle56" => some 1500
  | .financial, "ecAuthorizedSecuritiesService" => some 0
  | .financial, "ecFinancialServiceOutsideZeroLists" => some 1500
  | .other, "ecQualifiedSocialHousingConstruction" => some 0
  | .other, "ecListedConstructionMaterialLocalTransfer" => some 500
  | .hotels, "ecRegisteredLicensedHotelQualifyingForeignTourist" => some 0
  | .hotels, "ecHotelWithoutTourismRegistration" => some 1500
  | _, _ => none

def ecDue (good : Good) (raw : Lean.Json) (date : String) (value : Int) (inclusive : Bool) : Option Int :=
  if !ecDate date || value < 0 then none else
  do
    let bp ← ecRate good (TaxKernel.K.«sub».str raw)
    some (divR .down (value*bp) (if inclusive then BP+bp else BP))

def ecScopedStatute : String := "Ecuador LRTI55/56/65 and unnumbered article after55; decree470/2024; SRI consolidation24October2025; https://www.sri.gob.ec/o/sri-portlet-biblioteca-alfresco-internet/descargar/67a341b5-cb7d-4de3-bd9b-b1f0a25b603d/Ley%20de%20R%C3%A9gimen%20Tributario%20Interno.pdf"

def ecBasketActive (g : CanonGlobal) : Bool :=
  (consumptionX g).any fun (_,x) => EcGlobal.EcScope.ofText x.sub == .scoped

def ecBasketAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    ecDue s.good line (ecLineDate line g) s.amount true

def ecBasketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && ecDate (TaxKernel.K.«date».str g.raw)
  && (consumptionX g).all (fun (s,x) => s.amount >= 0 && !x.imported)
  && (ecBasketAmounts g).all (·.isSome)

def ecBasket (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
  if !ecBasketActive g then
    [vat.basketCharge g.consumption vatStatute]
  else if !ecBasketReady g then [] else
    [charge .vat vat.name (isum (g.consumption.map (·.amount))) id
      (fun _ => isum ((ecBasketAmounts g).map (·.getD 0)))
      (eventTag := some .basket) (bearer := .consumer) (statute := ecScopedStatute)]

def ecVatRegime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def ecBusinessActive (g : CanonGlobal) : Bool := (ecVatRegime g).startsWith "ec"
def ecBusinessAmounts (g : CanonGlobal) : List (Option Int) :=
  let raw := TaxKernel.K.«sales».arr (g.raw.getObjValD TaxKernel.K.«company».name)
  g.company.sales.zipIdx.map fun (s,i) =>
    let line := (raw[i]?).getD Lean.Json.null
    ecDue s.good line (ecLineDate line g) s.net false
def ecBusinessReady (g : CanonGlobal) : Bool :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  g.year == 2025 && ecDate (TaxKernel.K.«date».str g.raw)
  && ecVatRegime g == "ecOrdinary2025" && TaxKernel.K.«vatDomesticResident».bool co false
  && g.company.inputs.isEmpty && TaxKernel.K.«inputVat».int co 0 == 0
  && g.company.sales.all (fun s => s.net >= 0 && !s.exported)
  && (ecBusinessAmounts g).all (·.isSome)
def ecBusiness (g : CanonGlobal) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty then [] else
  if !ecBusinessActive g then [vat.businessCharge g.company vatStatute] else
  if !ecBusinessReady g then [] else
  [charge .vat vat.name (isum (g.company.sales.map (·.net))) id
    (fun _ => isum ((ecBusinessAmounts g).map (·.getD 0)))
    (eventTag := some .supplies) (bearer := .consumer) (statute := ecScopedStatute)]

def vatF : Family :=
  { (vatFamily "Impuesto al Valor Agregado" vat vatStatute .vat .central) with
    run := fun _ g _ => ecBasket g ++ ecBusiness g }

/-! 2025 fix (builder 5, research c2025/ec.json entry 3): ICE specific tariffs of LRTI art. 82, indexed each December by SRI
resolution from the November CPI. 2025 (Resolucion NAC-DGERCGC24-00000043, text not read: values from a secondary source,
consistent with the 2026 values divided by the recited CPI factor 1,0105347; B): cigarettes USD 0,16 each; alcohol and
alcoholic drinks USD 10,30, industrial beer 13,48, craft beer (sub "craft") 1,54 per litre of pure alcohol. The ad valorem
part of alcohol above the reference price (Grupo I) is not read: lower bound. Sugared drinks (per 100 g of added sugar
over 25 g per litre) and plastic bags: no proportional sugar rule / no input: grade C. -/
def iceRules (cig alc beer craft : Int) (src : String) : List ExciseRule :=
  [{ good := .cigarettes, name := "ICE (cigarrillos)", perUnitNum := cig, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ s!": USD 0,{cig} per cigarette" },
   { good := .spirits, name := "ICE (alcohol y bebidas alcoholicas)", onPureAlcohol := true, perUnitNum := alc, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ ": per litre of pure alcohol (specific part; ad valorem part not modelled)" },
   { good := .wine, name := "ICE (alcohol y bebidas alcoholicas)", onPureAlcohol := true, perUnitNum := alc, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ ": per litre of pure alcohol (specific part; ad valorem part not modelled)" },
   { good := .beer, sub := EcGlobal.EcSub.«craft».text, name := "ICE (cerveza artesanal)", onPureAlcohol := true, perUnitNum := craft, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ ": craft beer per litre of pure alcohol" },
   { good := .beer, name := "ICE (cerveza industrial)", onPureAlcohol := true, perUnitNum := beer, perUnitDen := 100, statute := "LRTI art. 82; " ++ src ++ ": industrial beer per litre of pure alcohol (specific part; ad valorem part not modelled)" }]
def ice25 : List ExciseRule := iceRules 16 1030 1348 154 "SRI Res. NAC-DGERCGC24-00000043 (2025; values from a secondary source)"
/-- Ecuador LRTI arts76(12)(a),(b),82; SRI Res.NAC-DGERCGC24-00000043/44 solearticles, effective1January2025: ordinaryimportedindustrialbeer USD13.48/litrepurealcohol, wine/spiritsUSD10.30/litrepurealcohol, plus75percentofcertifiedex-customsvalueoverUSD4.67/litrebeverage. Explicitqualifiedimports, no localingredient relief or exemptimportentitlement. https://www.sri.gob.ec/impuesto-consumos-especiales -/
def ecImportDuty2025 (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if g.year != 2025 || !x.imported || s.amount < 0 || s.quantity <= 0 ||
     s.abvBp <= 0 || s.abvBp > 10000 then none else
  let specific : Int :=
    if s.good == .beer && EcGlobal.EcSub.ofText x.sub == EcGlobal.EcSub.«ecIndustrialBeerExCustoms» then 1348
    else if (s.good == .wine || s.good == .spirits) &&
      EcGlobal.EcSub.ofText x.sub == EcGlobal.EcSub.«ecAlcoholicBeverageExCustoms» then 1030
    else 0
  if specific == 0 then none else
  let excess := pos (s.amount * 100000 - s.quantity * 467)
  some (divR .down (s.quantity * s.abvBp * specific + excess * 7500) 1000000000)

def ecImportCharges2025 (rules : List ExciseRule) (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s,x) =>
    match ecImportDuty2025 g s x with
    | some due => [charge .excise "ICE (imported alcoholic beverages)" s.amount id (fun _ => due)
        (event := "taxable import") (bearer := .consumer)
        (statute := "Ecuador LRTI arts76(12)(a),(b),82; SRI Res.NAC-DGERCGC24-00000043/44 solearticles, effective1January2025: ordinaryimportedindustrialbeer USD13.48/litrepurealcohol, wine/spiritsUSD10.30/litrepurealcohol, plus75percentofcertifiedex-customsvalueoverUSD4.67/litrebeverage. Explicitqualifiedimports, no localingredient relief or exemptimportentitlement. https://www.sri.gob.ec/impuesto-consumos-especiales")]
    | none => ((rules.filter (fun r => r.appliesTo g.year s x)).take 1).map
        (fun r => r.toCharge g.year s x)

def iceF (rules : List ExciseRule) : Family :=
  { name := "5121 ICE (tarifas especificas: cigarrillos, alcohol, cerveza)", covers := [.excise], run := fun _ g _ => ecImportCharges2025 rules g }
def iceNotes (g : CanonGlobal) : List String :=
  (if (consumptionX g).any (fun (s,x) => (s.good == .spirits || s.good == .wine || s.good == .beer) && (ecImportDuty2025 g s x).isNone) then ["ICE on alcohol and beer: specific part only (the ad valorem part above the reference price is not read: lower bound); a line without its strength pays nothing"] else [])
  ++ (if g.consumption.any (fun s => s.good == .nonAlcoholic || s.good == .tobaccoOther) then ["ICE on sugared drinks (USD 0,18 per 100 g of added sugar over 25 g/l) and other tobacco: not charged (grade C)"] else [])

def families : List Family := [vatF, iceF ice25]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G, pass 12): Constitución art. 301: \"Sólo por iniciativa de la Función Ejecutiva y mediante ley sancionada por la Asamblea Nacional se podrá establecer, modificar, exonerar o extinguir impuestos\" (`ec/law/const_art-301.md`). no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: LRTI arts. 55, 56, 65; LRTI art. 37 (25 %); LRTI arts. 37, 39, 39.2 num. 4; 1.x model (see its summary.json); LRTI art. innumerado (enajenación de acciones), art. 9 num. 14, 24; IESS Resolución C.D. 515 de 2016, Disposición Transitoria Primera)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if (ecBasketActive g && !ecBasketReady g) || (ecBusinessActive g && g.entity == .company && !g.company.sales.isEmpty && !ecBusinessReady g) then
    ["5111 grade C: qualified domestic2025 status through24October required; input credits, unknown classes and exports unpriced"] else []) ++
  iceNotes g ++
  when (!ecBasketActive g && g.consumption.any fun s => s.good == .financial || s.good == .insurance) "financial services and insurance: art. 56 num. 11 derogated (2023), present treatment not read: not charged"
  ++ when (g.consumption.any fun s => s.good == .cigarettes || s.good == .tobaccoOther || s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .nonAlcoholic) "ICE (LRTI art. 82): Grupo I table published only in R.O. S. 111 (2019) and specific rates adjusted yearly: not charged"
  ++ when (!ecBasketActive g && !g.consumption.isEmpty) "food read as natural/basic food (art. 55 num. 1-3, zero); processed food not on the list is taxed at 15 %"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1150 } == 150
#guard vat.embedded { good := .food, amount := 1150 } == 0
#guard vat.embedded { good := .education, amount := 1150 } == 0

-- 2025 fix guards (builder 5): 100 cigarettes x 0,16 = 16; 100 l of spirits at 40 % = 40 l x 10,30 = 412; 1 000 l of beer
-- at 5 % = 50 l: industrial x 13,48 = 674, craft x 1,54 = 77
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (ice25[0]!).dutyOn { good := .cigarettes, amount := 50, quantity := 100000 } {} == 16
#guard (ice25[1]!).dutyOn { good := .spirits, amount := 2000, quantity := 100000, abvBp := 4000 } {} == 412
#guard (ice25[4]!).dutyOn { good := .beer, amount := 3000, quantity := 1000000, abvBp := 500 } {} == 674
#guard (ice25[3]!).dutyOn { good := .beer, amount := 3000, quantity := 1000000, abvBp := 500 } {} == 77

/- "VAT is levied at the rates of either 15% or 0% on the transfer of goods, import of goods, and the rendering of services" (PwC Ecuador, Corporate - Other taxes, last reviewed 23 Jul 2026). Standard rate only. -/
-- provenance: independent (secondary: PwC, Worldwide Tax Summaries Ecuador, 2026)
#guard vat.standard == 1500

end EcGlobal.Consumption
