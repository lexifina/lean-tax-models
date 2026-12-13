import CuGlobal.Pit
import CuGlobal.VehicleSales
import TaxKernel.Global2.Vehicle
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Cuba 2025: impuestos sobre las Ventas y los Servicios (5112); Impuesto Especial a Productos y Servicios (5121)

Sources: Ley 113 "Del Sistema Tributario" (2012) as modified to 2021 (`world/B13-caribbean/cu/law/l113.txt`) and the
2025 budget law, **Ley 174** de 2024 (Gaceta Oficial GOC-2024-O127, 30/12/2024; `ley174_presupuesto2025.pdf`), which
sets the year's rates (grade A).
* Ley 113 art. 132, 135: the sales tax on goods for use and consumption, base "el importe total de las ventas";
  art. 146-150 the services tax, base "el total de los ingresos".
* **Ley 174 art. 74**: "Se grava en el año 2025 con los impuestos sobre las Ventas y los Servicios a las personas
  jurídicas, por la comercialización minorista de bienes y la prestación de servicios a la población, aplicando un tipo
  impositivo del diez por ciento (10 %)"; art. 76-78 the same 10 % for MSMEs, cooperatives, natural persons and
  associations; **art. 80** telecommunications by ETECSA 5 %; **art. 81** books, newspapers, educational materials not
  taxed; **art. 82** electricity transmission not taxed; **art. 83.1** exonerated: a) the rationed family basket, b)
  liquefied gas, d) medicines in community pharmacies, j) state passenger transport.
* The tax is a share of the sales value the household pays: 10 % (5 %) of the amount.
* **Impuesto Especial** (Ley 113 art. 140-145; Ley 174 art. 85): rates per product set by the Minister of Finance and
  Prices: unsupported.
-/

namespace CuGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon CuGlobal

/-- Rate helper for already classified lines. The computation filter excludes unread service
classes and unresolved transport classifications; their helper zeros are not exemptions. -/
def rateOf (g : Good) : Int :=
  match g with
  | .books | .newspapers | .health => 0
  | .financial | .insurance => 0
  | _ => 1000

/-- Ordinary domestic rental services: Ley113 arts146-150 "arrendamiento";
2025 Ley174 arts74,76-78 and 2026 Ley181 arts58,60-62: "diez por ciento (10 %)". -/
def rentalStatute (g : CanonGlobal) : String :=
  if g.year == 2026 then
    "; rental services: Ley113 arts146-150,153(b); Ley181 (2026) arts58,60-62 (10%)"
  else
    "; rental services: Ley113 arts146-150,153(b); Ley174 (2025) arts74,76-78 (10%)"

/-- Ley113art146: "transporte de carga y pasajeros". General rate10% in
2025Ley174arts74,76-78 and2026Ley181arts58,60-62. Each annualart83.1(j)/67.1(j)
exempts specified state passenger services, "excepto la empresa de Servicios a Trabajadores".
Actual provider/service/route facts classify the service; missing classes are not computed. -/
def transportIssue (j : Lean.Json) : Option String :=
  let provider := TaxKernel.K.«cuTransportProvider».str j
  let service := TaxKernel.K.«cuTransportService».str j
  let route := TaxKernel.K.«cuTransportRoute».str j
  if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") || route == "international" then
    some "foreign or international service outside the domestic scope"
  else if !(["selfEmployed", "nonAgriculturalCooperative", "mipyme", "stateService", "serviciosATrabajadores"].contains provider) then
    some "provider class absent or outside the supported transport classes"
  else if service != "passenger" && service != "cargo" then
    some "passenger/cargo service class absent or unknown"
  else if provider == "stateService" && service == "passenger" &&
      !(["urban", "suburban", "rural", "intermunicipal", "planTurquino", "domesticSea", "domesticRail", "domesticAir"].contains route) then
    some "state passenger route/mode outside the expressly classified exemption"
  else none

def transportRate (j : Lean.Json) : Option Int :=
  if (transportIssue j).isSome then none
  else if TaxKernel.K.«cuTransportProvider».str j == "stateService" && TaxKernel.K.«cuTransportService».str j == "passenger" then some 0
  else some 1000

def spendJson (g : CanonGlobal) (i : Nat) : Lean.Json :=
  (TaxKernel.K.«consumption».arr g.raw).toList.getD i Lean.Json.null

def supplyJson (g : CanonGlobal) (i : Nat) : Lean.Json :=
  let j := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null
  (TaxKernel.K.«sales».arr j).toList.getD i Lean.Json.null

/-- Ley113 arts146-150: domestic communications at the ordinary rate. The annual
ETECSA exception is limited to telecommunications supplied by that company. -/
def communicationIssue (j : Lean.Json) : Option String :=
  let provider := TaxKernel.K.«cuCommunicationProvider».str j
  let service := TaxKernel.K.«cuCommunicationService».str j
  let role := TaxKernel.K.«cuCommunicationRole».str j
  if TaxKernel.K.«foreign».bool j || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") then
    some "foreign service outside the domestic scope"
  else if role != "" && role != "principal" then
    some "agent commission or unclassified supplier role outside the direct-service scope"
  else if !(["", "otherDomestic", "etecsa"].contains provider) then
    some "provider class outside the ordinary domestic and ETECSA classes"
  else if !(["", "telecommunications", "postal", "courier", "otherCommunication"].contains service) then
    some "communication service class not modelled"
  else if provider == "etecsa" && service != "telecommunications" then
    some "ETECSA line does not identify the telecommunications service"
  else none

/-- 2025 Ley174 art80 and2026 Ley181 art64: "cinco por ciento (5 %)" for
"Servicios de telecomunicaciones que brinda la Empresa de Telecomunicaciones de Cuba".
Ordinary services: "diez por ciento (10 %)" in2025arts74,76-78/2026arts58,60-62. -/
def communicationRate (j : Lean.Json) : Option Int :=
  if (communicationIssue j).isSome then none
  else if TaxKernel.K.«cuCommunicationProvider».str j == "etecsa" then some 500
  else some 1000

def communicationStatute (g : CanonGlobal) : String :=
  "; communication services: Ley113 arts146-150,153(b); " ++
    (if g.year == 2026 then "Ley181 (2026) arts58,60-62,64"
     else "Ley174 (2025) arts74,76-78,80") ++
    "; ordinary domestic10%, ETECSA telecommunications5%; exceptional classes not computed"

/-- Annual exceptions depend on the actual product, channel or service/provider.
A broad consumption heading does not establish those narrower facts. -/
def classifiedSaleGood (good : Good) : Bool :=
  [.medicines, .gas, .electricity, .education].contains good

def classifiedSaleIssue (good : Good) (j : Lean.Json) : Option String :=
  if good == .medicines then
    if ["", "communityPharmacy", "otherRetail"].contains (TaxKernel.K.«cuMedicineChannel».str j) then none
    else some "medicine sales channel or special programme not modelled"
  else if good == .gas then
    if ["", "liquefied", "nonLiquefied"].contains (TaxKernel.K.«cuGasForm».str j) then none
    else some "gas product form not modelled"
  else if good == .education then
    if ["", "service", "educationalMaterial", "scientificMaterial", "culturalMaterial"].contains (TaxKernel.K.«cuEducationSupply».str j) then none
    else some "educational supply class not modelled"
  else if good == .electricity then
    let provider := TaxKernel.K.«cuElectricityProvider».str j
    let service := TaxKernel.K.«cuElectricityService».str j
    if !(["", "unionElectrica", "otherDomestic"].contains provider) then
      some "electricity provider class not modelled"
    else if !(["", "transmission", "otherElectricity"].contains service) then
      some "electricity service class not modelled"
    else if provider == "unionElectrica" && service != "transmission" then
      some "Union Electrica line does not identify the transmission service"
    else none
  else none

/-- 2025 Ley174 arts81-83.1(b),(d);2026 Ley181 arts65-67.1(b),(d):
"materiales educacionales y científicos", materials related to educational/cultural
 development; "transmisión de energía eléctrica" by Union Electrica companies;
"el gas licuado"; "medicamentos de venta en farmacias comunitarias".
Otherwise the annual general rule is "diez por ciento (10 %)". -/
def classifiedSaleRate (good : Good) (j : Lean.Json) : Option Int :=
  if (classifiedSaleIssue good j).isSome then none
  else if (good == .medicines && TaxKernel.K.«cuMedicineChannel».str j == "communityPharmacy") ||
      (good == .gas && TaxKernel.K.«cuGasForm».str j == "liquefied") ||
      (good == .education && ["educationalMaterial", "scientificMaterial", "culturalMaterial"].contains (TaxKernel.K.«cuEducationSupply».str j)) ||
      (good == .electricity && TaxKernel.K.«cuElectricityProvider».str j == "unionElectrica" && TaxKernel.K.«cuElectricityService».str j == "transmission") then some 0
  else some 1000

def classifiedSaleStatute (g : CanonGlobal) : String :=
  "; classified sales/services: Ley113 arts132-138,146-150,153(b); " ++
    (if g.year == 2026 then "Ley181 (2026) arts58,60-62,65-67.1(b),(d)"
     else "Ley174 (2025) arts74,76-78,81-83.1(b),(d)") ++
    "; ordinary10%; specified materials, community-pharmacy medicines, liquefied gas and UNE transmission exempt"

/-- Res18/2025 (2025) and Res348/2025 (2026), First/Second/Eighth/FinalSole:
"productos agropecuarios ... minorista", ordinary "diez por ciento (10 %)",
"precios centralizados ... cinco por ciento (5 %)", and exempt "productos
agropecuarios normados con destino a dietas medicas cuyos precios se establecen
por este Ministerio". Source/conditions: owners/CU/AGRICULTURAL_RETAIL_REVIEW.md.
Provincial/municipal pricing acts are not inferred from a locality or generic food heading. -/
def agriculturalFoodClass (j : Lean.Json) : Bool :=
  ["agriculturalRetail", "rationedMedicalDiet"].contains (TaxKernel.K.«cuFoodSaleClass».str j)

def agriculturalFoodIssue (j : Lean.Json) : Option String :=
  if TaxKernel.K.«cuSaleStage».str j != "retail" || !(TaxKernel.K.«cuWholesaleDestination».str j).isEmpty then
    some "agricultural retail stage absent or inconsistent with wholesale facts"
  else if TaxKernel.K.«cuFoodSaleClass».str j == "rationedMedicalDiet" then
    if TaxKernel.K.«cuMedicalDietPriceAuthority».str j == "mfp" then none
    else some "rationed agricultural medical-diet supply has no established MFP price-setting fact"
  else
    let outlet := TaxKernel.K.«cuAgriculturalOutlet».str j
    if !(["agriculturalMarket", "producerPoint", "fair", "retailUnit"].contains outlet) then
      some "agricultural retail outlet outside the classified statutory channels"
    else if outlet == "producerPoint" && !(["creditAndServicesCooperative", "agriculturalProductionCooperative", "otherProducer", "individualProducer", "nonAgriculturalCooperative", "mipyme"].contains (TaxKernel.K.«cuAgriculturalProducerClass».str j)) then
      some "agricultural producer sales point has no classified producer status"
    else if outlet == "fair" && !TaxKernel.K.«cuAgriculturalEventAuthorized».bool j then
      some "agricultural fair or event authorization not established"
    else if outlet == "retailUnit" && !TaxKernel.K.«cuAgriculturalRetailCertified».bool j then
      some "agricultural retail unit certification by the designated authority not established"
    else if !(["market", "centralized"].contains (TaxKernel.K.«cuAgriculturalPriceRegime».str j)) then
      some "agricultural price regime absent or outside the classified national scope; local price acts not evaluated"
    else none

def agriculturalFoodStatute (g : CanonGlobal) : String :=
  "; " ++ (if g.year == 2026 then "Res348/2025 (2026)" else "Res18/2025 (2025)") ++
    " First-Second/Eighth/FinalSole: ordinary agricultural retail10%, centralized-price products5%, rationed agricultural medical-diet products priced by MFP exempt; actual channel/stage facts required"

/-- National food exemptions: 2025Ley174art83.1(a),(b),(g),(h), separately
2026Ley181art67.1(a),(b),(g),(h): "La canasta familiar normada", "la venta liberada
o regulada de la papa", "programa de Sistema de Alimentación Familiar", "merienda escolar".
The annual ordinary rate remains "diez por ciento (10 %)" without an exception class. -/
def foodIssue (j : Lean.Json) : Option String :=
  if agriculturalFoodClass j then agriculturalFoodIssue j
  else if ["", "ordinaryMarket", "rationedFamilyBasket", "potatoes", "familyFoodSystem", "schoolSnack"].contains (TaxKernel.K.«cuFoodSaleClass».str j) then none
  else some "food product or programme class not modelled"

def foodRate (j : Lean.Json) : Option Int :=
  if (foodIssue j).isSome then none
  else if TaxKernel.K.«cuFoodSaleClass».str j == "rationedMedicalDiet" then some 0
  else if TaxKernel.K.«cuFoodSaleClass».str j == "agriculturalRetail" && TaxKernel.K.«cuAgriculturalPriceRegime».str j == "centralized" then some 500
  else if ["rationedFamilyBasket", "potatoes", "familyFoodSystem", "schoolSnack"].contains (TaxKernel.K.«cuFoodSaleClass».str j) then some 0
  else some 1000

def foodStatute (g : CanonGlobal) : String :=
  "; food sales: " ++
    (if g.year == 2026 then "Ley181 (2026) arts58,60-62,67.1(a),(b),(g),(h)"
     else "Ley174 (2025) arts74,76-78,83.1(a),(b),(g),(h)") ++
    "; ordinary10%; specified rationed-family-basket food, potatoes, family-food-programme and school-snack supplies exempt"

def ordinaryLineRate (good : Good) (j : Lean.Json) : Int :=
  if good == .transport then (transportRate j).getD 0
  else if good == .communication then (communicationRate j).getD 0
  else if good == .food then (foodRate j).getD 0
  else if classifiedSaleGood good then (classifiedSaleRate good j).getD 0 else rateOf good

/-- Res161/2026 First: "cinco por ciento (5 %) ... comercialización minorista ...
Anexo Único ... establecimientos ... certificados por la entidad a la cual se subordina".
FinalThird: "a partir de su publicación" (Gaceta64, 4 August2026).
The fiscal Annex lists the products below; MINCIN Res16's wider commercial Annex
is not the fiscal list. National CU; source URL/hash and conditions: owners/CU/RETAIL_MARKET_REVIEW.md. -/
def marketFoodProducts : List String :=
  ["dairy", "picadillo", "hamburger", "chicken", "sausage", "egg", "vegetableOil",
   "tomatoPureeOrPreserves", "pasta", "noodles", "granos", "rice", "sugar",
   "wheatFlour", "instantSoup", "coffee"]

def marketOtherProducts : List String :=
  ["detergent", "soap", "toiletPaper", "deodorant", "toothpaste"]

def marketLine (j : Lean.Json) : Bool := TaxKernel.K.«cuRetailChannel».str j == "neighborhoodMarket"

def marketDate (g : CanonGlobal) (j : Lean.Json) : Option (Nat × Nat × Nat) :=
  let date := TaxKernel.K.«date».str j
  isoYmd? (if date.isEmpty then TaxKernel.K.«eventDate».str g.raw else date)

def marketInForce (g : CanonGlobal) (j : Lean.Json) : Bool :=
  g.year == 2026 && (marketDate g j).any fun (y,m,d) => y == 2026 && (m > 8 || (m == 8 && d >= 4))

def marketCertified (j : Lean.Json) : Option Bool :=
  (j.getObjVal? TaxKernel.K.«cuMarketCertified».name).toOption.bind fun v => v.getBool?.toOption

def marketProductListed (good : Good) (j : Lean.Json) : Bool :=
  (good == .food && marketFoodProducts.contains (TaxKernel.K.«cuMarketProduct».str j)) ||
  (good == .other && marketOtherProducts.contains (TaxKernel.K.«cuMarketProduct».str j))

def marketIssue (g : CanonGlobal) (good : Good) (j : Lean.Json) : Option String :=
  if !marketLine j || g.year != 2026 || ordinaryLineRate good j == 0 then none
  else if (marketDate g j).isNone || (marketDate g j).any (fun (y,_,_) => y != g.year) then
    some "retail-market transaction date absent, invalid or outside the input year"
  else if !marketInForce g j then none
  else if TaxKernel.K.«cuSaleStage».str j != "retail" then
    some "wholesale or unknown retail-market transaction stage not modelled"
  else if (marketCertified j).isNone then
    some "actual retail-outlet certification status not supplied"
  else if marketCertified j == some false then none
  else if TaxKernel.K.«cuMarketProduct».str j == "otherProduct" then none
  else if marketProductListed good j then none
  else some "retail-market product absent, inconsistent with goods class or outside the classified fiscal list"

def lineRate (g : CanonGlobal) (good : Good) (j : Lean.Json) : Int :=
  let ordinary := ordinaryLineRate good j
  if ordinary == 0 then 0
  else if marketLine j && marketInForce g j && marketCertified j == some true && marketProductListed good j then 500
  else ordinary

def marketStatute : String :=
  "; Res161/2026 First/Annex/FinalThird: certified retail-market outlet, listed product, 5% from2026-08-04; ordinary treatment otherwise"

/-- Res161/2026 Second: "Exonerar ... a los actores económicos no estatales,
por la comercialización mayorista ... Anexo Único ... se destinan al proyecto".
FinalThird commences on publication, 4 August2026. Ordinary wholesale supplies
of the supported classes remain "diez por ciento (10 %) ... total de sus ventas"
under Ley174art76 (2025) / Ley181art60 (2026). Evidence: owners/CU/WHOLESALE_MARKET_REVIEW.md. -/
def wholesaleDeclared (j : Lean.Json) : Bool := !(TaxKernel.K.«cuWholesaleDestination».str j).isEmpty

def wholesaleSupplier (g : CanonGlobal) : String :=
  strField ((g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null) "cuSupplierClass"

/-- Res201/2026 Fourth: "ventas mayoristas de insumos y materias primas ...
empresas de Industrias Locales y los talleres donde laboran personas en situacion de discapacidad".
Fifth: "diferenciar en su contabilidad". FinalSecond: publication, 7 October2026.
These are transaction/buyer facts for a specific exemption; ordinary supplies remain taxed.
National Cuba; original text, URL/hash and condition mapping in owners/CU/WORKSHOP_SUPPLIES_REVIEW.md. -/
def workshopDestination (j : Lean.Json) : Bool :=
  ["localIndustryEnterprise", "workshop"].contains (TaxKernel.K.«cuWholesaleDestination».str j)

def suppliedBool (j : Lean.Json) (key : String) : Option Bool :=
  (j.getObjVal? key).toOption.bind fun v => v.getBool?.toOption

def workshopInForce (g : CanonGlobal) (j : Lean.Json) : Bool :=
  g.year == 2026 && (marketDate g j).any fun (y,m,d) => y == 2026 && (m > 10 || (m == 10 && d >= 7))

def workshopIssue (g : CanonGlobal) (j : Lean.Json) : Option String :=
  if g.year != 2026 then none
  else if suppliedBool j "cuBuyerEmploysDisabledWorkers" == some false ||
      TaxKernel.K.«cuWholesaleUse».str j == "finishedGoods" then none
  else if (marketDate g j).isNone || (marketDate g j).any (fun (y,_,_) => y != g.year) then
    some "workshop-supply date absent, invalid or outside the input year"
  else if !workshopInForce g j then none
  else if (suppliedBool j "cuBuyerEmploysDisabledWorkers").isNone then
    some "actual buyer employment of persons with disabilities not supplied"
  else if !(["input", "rawMaterial"].contains (TaxKernel.K.«cuWholesaleUse».str j)) then
    some "workshop supply not identified as an input or raw material"
  else if suppliedBool j "cuSeparateAccounting" != some true then
    some "separate accounting for the specified supplies not established; effect on relief not computed"
  else none

def workshopExempt (g : CanonGlobal) (j : Lean.Json) : Bool :=
  workshopDestination j && workshopInForce g j &&
  suppliedBool j "cuBuyerEmploysDisabledWorkers" == some true &&
  ["input", "rawMaterial"].contains (TaxKernel.K.«cuWholesaleUse».str j) &&
  suppliedBool j "cuSeparateAccounting" == some true

def workshopStatute (g : CanonGlobal) : String :=
  if g.year == 2026 then
    "; Res201/2026 Fourth-Fifth/FinalSecond: separately accounted wholesale inputs/raw materials to specified local-industry enterprises/workshops employing persons with disabilities exempt from2026-10-07"
  else "; Res201/2026 is not in force in2025; no prior equivalent benefit adjudicated"

def wholesaleIssue (g : CanonGlobal) (good : Good) (j : Lean.Json) : Option String :=
  if !wholesaleDeclared j then none
  else if !(["privateMipyme", "nonAgriculturalCooperative"].contains (wholesaleSupplier g)) then
    some "wholesale supplier class absent or outside the supported non-state classes"
  else if TaxKernel.K.«cuSaleStage».str j != "wholesale" || marketLine j then
    some "wholesale stage absent or inconsistent with retail-outlet facts"
  else if good != .food && good != .other then
    some "wholesale product group outside the supported food/other-goods scope"
  else if good == .food && !(["", "ordinaryMarket"].contains (TaxKernel.K.«cuFoodSaleClass».str j)) then
    some "retail food-programme classification does not establish wholesale treatment"
  else if workshopDestination j then workshopIssue g j
  else if !(["neighborhoodMarket", "otherDomestic"].contains (TaxKernel.K.«cuWholesaleDestination».str j)) then
    some "wholesale destination class not modelled"
  else if TaxKernel.K.«cuWholesaleDestination».str j == "otherDomestic" || g.year != 2026 then none
  else if (marketDate g j).isNone || (marketDate g j).any (fun (y,_,_) => y != g.year) then
    some "wholesale transaction date absent, invalid or outside the input year"
  else if !marketInForce g j then none
  else if TaxKernel.K.«cuMarketProduct».str j == "otherProduct" || marketProductListed good j then none
  else some "wholesale product absent or inconsistent with the classified fiscal list"

def wholesaleMarketExempt (g : CanonGlobal) (good : Good) (j : Lean.Json) : Bool :=
  TaxKernel.K.«cuWholesaleDestination».str j == "neighborhoodMarket" &&
  (wholesaleIssue g good j).isNone && marketInForce g j && marketProductListed good j

def supplyRate (g : CanonGlobal) (good : Good) (j : Lean.Json) : Int :=
  if wholesaleDeclared j then (if wholesaleMarketExempt g good j || workshopExempt g j then 0 else 1000)
  else lineRate g good j

def wholesaleStatute (g : CanonGlobal) : String :=
  if g.year == 2026 then
    "; Ley181 (2026) art60:10% of total supplies; Res161/2026 Second/Annex/FinalThird: listed non-state wholesale goods destined to the project exempt from2026-08-04"
  else "; Ley174 (2025) art76:10% of total supplies; Res161/2026 is not in force in2025"

def transportStatute (g : CanonGlobal) : String :=
  "; transport services: Ley113 arts146-150,153(b); " ++
    (if g.year == 2026 then "Ley181 (2026) arts58,60-62,67.1(j)"
     else "Ley174 (2025) arts74,76-78,83.1(j)") ++
    "; general10%, specified state passenger services exempt; unclassified lines not computed"

/-- These service classes have no read domestic charging/exemption implementation. -/
def uncomputedService (good : Good) : Bool :=
  good == .financial || good == .insurance || good == .health

def computableLine (g : CanonGlobal) (good : Good) (j : Lean.Json) : Bool :=
  if (marketIssue g good j).isSome then false
  else if good == .transport then (transportRate j).isSome
  else if good == .communication then (communicationRate j).isSome
  else if good == .food then (foodRate j).isSome
  else if classifiedSaleGood good then (classifiedSaleRate good j).isSome else !uncomputedService good

def basketLines (g : CanonGlobal) : List (Spend × Nat) :=
  g.consumption.zipIdx.filter fun (s,i) =>
    (s.good != .food || s.amount != 0 || s.quantity != 0) &&
    (!marketLine (spendJson g i) || s.amount != 0 || s.quantity != 0) &&
    computableLine g s.good (spendJson g i)

def supplyLines (g : CanonGlobal) : List (Supply × Nat) :=
  g.company.sales.zipIdx.filter fun (s,i) =>
    (s.good != .food || s.net != 0 || TaxKernel.K.«quantity».int (supplyJson g i) != 0) &&
      (!marketLine (supplyJson g i) || s.net != 0 || TaxKernel.K.«quantity».int (supplyJson g i) != 0) &&
      (!wholesaleDeclared (supplyJson g i) || s.net != 0 || TaxKernel.K.«quantity».int (supplyJson g i) != 0) &&
      (s.exported || (if wholesaleDeclared (supplyJson g i) then (wholesaleIssue g s.good (supplyJson g i)).isNone
        else computableLine g s.good (supplyJson g i)))

def transportUnsupported (g : CanonGlobal) : List String :=
  (g.consumption.zipIdx.flatMap fun (s, i) =>
    if s.good != .transport || (s.amount == 0 && s.quantity == 0) then []
    else match transportIssue (spendJson g i) with
      | none => []
      | some why => [s!"5112 basket line {i + 1}: {why}; transport tax not computed"])
  ++ (if g.entity != .company then [] else g.company.sales.zipIdx.flatMap fun (s, i) =>
    if s.good != .transport || s.exported || (s.net == 0 && TaxKernel.K.«quantity».int (supplyJson g i) == 0) then []
    else match transportIssue (supplyJson g i) with
      | none => []
      | some why => [s!"5112 supply line {i + 1}: {why}; transport tax not computed"])

def communicationUnsupported (g : CanonGlobal) : List String :=
  (g.consumption.zipIdx.flatMap fun (s, i) =>
    if s.good != .communication || (s.amount == 0 && s.quantity == 0) then []
    else match communicationIssue (spendJson g i) with
      | none => []
      | some why => [s!"5112 basket line {i + 1}: {why}; communication tax not computed"])
  ++ (if g.entity != .company then [] else g.company.sales.zipIdx.flatMap fun (s, i) =>
    if s.good != .communication || s.exported || (s.net == 0 && TaxKernel.K.«quantity».int (supplyJson g i) == 0) then []
    else match communicationIssue (supplyJson g i) with
      | none => []
      | some why => [s!"5112 supply line {i + 1}: {why}; communication tax not computed"])

def classifiedSaleUnsupported (g : CanonGlobal) : List String :=
  (g.consumption.zipIdx.flatMap fun (s, i) =>
    if !classifiedSaleGood s.good || (s.amount == 0 && s.quantity == 0) then []
    else match classifiedSaleIssue s.good (spendJson g i) with
      | none => []
      | some why => [s!"5112 basket line {i + 1} ({s.good.name}): {why}; sales/service tax not computed"])
  ++ (if g.entity != .company then [] else g.company.sales.zipIdx.flatMap fun (s, i) =>
    if !classifiedSaleGood s.good || s.exported || (s.net == 0 && TaxKernel.K.«quantity».int (supplyJson g i) == 0) then []
    else match classifiedSaleIssue s.good (supplyJson g i) with
      | none => []
      | some why => [s!"5112 supply line {i + 1} ({s.good.name}): {why}; sales/service tax not computed"])

def foodLineNotice (g : CanonGlobal) (j : Lean.Json) (label : String) (amount quantity : Int) : List String :=
  if amount == 0 && quantity == 0 then []
  else if (marketIssue g .food j).isSome then [] else
  match foodIssue j with
  | some why => [s!"5112 {label} (food): {why}; sales/service tax not computed"]
  | none =>
      if (TaxKernel.K.«cuFoodSaleClass».str j).isEmpty then
        [s!"5112 {label} (food): " ++
          (if marketLine j && marketInForce g j && marketCertified j == some true then "retail-market computation" else "ordinary-market computation") ++
          "; rationed-family-basket eligibility not evaluated (" ++
          (if g.year == 2026 then "Ley181 (2026) art67.1(a))" else "Ley174 (2025) art83.1(a))")]
      else []

def foodUnsupported (g : CanonGlobal) : List String :=
  (g.consumption.zipIdx.flatMap fun (s,i) =>
    if s.good != .food then [] else
      foodLineNotice g (spendJson g i) s!"basket line {i + 1}" s.amount s.quantity)
  ++ (if g.entity != .company then [] else g.company.sales.zipIdx.flatMap fun (s,i) =>
    if s.good != .food || s.exported || wholesaleDeclared (supplyJson g i) then [] else
      foodLineNotice g (supplyJson g i) s!"supply line {i + 1}" s.net (TaxKernel.K.«quantity».int (supplyJson g i)))

/-- Ley113 arts146–149; Ley174 (2025) art77; Ley181 (2026) art61;
Res271/2024 arts7,19: domestic home-repair service receipts are taxed at 10%.
The service class and non-electronic payment are actual input facts. -/
def ownServiceIssue (g : CanonGlobal) (i : Income) (j : Lean.Json) : Option String :=
  if TaxKernel.K.«cuServiceKind».str j != "homeRepair" then
    some "self-employed service type not classified as domestic home repair"
  else if i.foreign || (!(TaxKernel.K.«sourceCountry».str j).isEmpty && (TaxKernel.K.«sourceCountry».str j).toUpper != "CU") ||
      TaxKernel.K.«currency».str j "CUP" != "CUP" then
    some "foreign service or currency outside the supported domestic CUP scope"
  else if (CuGlobal.VehicleSales.wholeCount j "person" (some 0)).isNone || i.person >= g.household.adults.length then
    some "service provider index invalid"
  else if i.amount < 0 then some "negative service receipts"
  else if TaxKernel.K.«cuServicePeriod».str j != "month" then some "monthly service receipt period not established" -- Res271/2024 art19
  else if i.amount % 10 != 0 then some "fractional-CUP service tax: monthly aggregation and payment rounding not modelled" -- Ley113 art149; Res271 art19
  else if !CuGlobal.VehicleSales.validDate g j then some "service date invalid or outside the rule year"
  else if TaxKernel.K.«cuTaxPaymentMethod».str j != "cash" then
    some "service-tax payment method absent or outside non-electronic cash scope"
  else none

def ownServiceCharges (g : CanonGlobal) : List Charge :=
  if g.entity != .household then [] else
  g.incomes.zipIdx.flatMap fun (i,n) =>
    let j := ((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Lean.Json.null
    if i.kind != .selfEmployment || i.amount == 0 || (ownServiceIssue g i j).isSome then []
    else [charge .salesTax "Impuesto sobre los Servicios (reparación de viviendas)" i.amount id
      (fun b => divR .down (1000 * pos b) BP) (event := s!"income {n + 1}") (bearer := .entity)
      (statute := "Ley113 arts146–149; Res271/2024 arts7,19; " ++
        (if g.year == 2026 then "Ley181 (2026) arts61,67.1(i)" else "Ley174 (2025) arts77,83.1(i)") ++
        "; domestic home repairs:10% of receipts; non-electronic payment")]

def ownServiceUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .household then [] else
  g.incomes.zipIdx.flatMap fun (i,n) =>
    let j := ((TaxKernel.K.«incomes».arr g.raw)[n]?).getD Lean.Json.null
    if i.kind != .selfEmployment || i.amount == 0 then [] else
    match ownServiceIssue g i j with
    | none => []
    | some why => [s!"5112 income {n + 1}: {why}; service tax not computed"]

def salesF : Family :=
  { name := "5112 impuestos sobre las Ventas y los Servicios", covers := [.salesTax],
    run := fun _ g _ =>
      let basket := basketLines g
      let supplies := supplyLines g
      (if basket.isEmpty then [] else
        [charge .salesTax "Impuestos sobre las Ventas y los Servicios" (isum (basket.map (fun (s,_) => s.amount))) id
          (fun _ => isum (basket.map fun (s, i) => divR .down (lineRate g s.good (spendJson g i) * pos s.amount) BP)) (eventTag := some .basket)
          (bearer := .consumer) (statute := "Ley 113 art. 132-150; Ley 174 (2025) art. 74, 76-78 (10 %), 80 (5 %), 81-83" ++
            (if basket.any (fun (s,_) => s.good == .rent) then rentalStatute g else "") ++
            (if basket.any (fun (s,_) => s.good == .transport) then transportStatute g else "") ++
            (if basket.any (fun (s,_) => s.good == .communication) then communicationStatute g else "") ++
            (if basket.any (fun (s,_) => s.good == .food) then foodStatute g else "") ++
            (if basket.any (fun (s,i) => s.good == .food && agriculturalFoodClass (spendJson g i)) then agriculturalFoodStatute g else "") ++
            (if basket.any (fun (s,_) => classifiedSaleGood s.good) then classifiedSaleStatute g else "") ++
            (if g.year == 2026 && basket.any (fun (_,i) => marketLine (spendJson g i)) then marketStatute else ""))])
      ++ (if g.entity == .company && !supplies.isEmpty then
        [charge .salesTax "Impuestos sobre las Ventas y los Servicios" (isum (supplies.map (fun (s,_) => s.net))) id
          (fun _ => isum (supplies.map fun (s, i) => if s.exported then 0 else divR .down (supplyRate g s.good (supplyJson g i) * pos s.net) BP))
          (eventTag := some .supplies) (bearer := .consumer) (statute := "Ley 174 (2025) art. 74, 76 (10 % of sales; no input credit)" ++
            (if supplies.any (fun (s,_) => s.good == .rent) then rentalStatute g else "") ++
            (if supplies.any (fun (s,_) => s.good == .transport) then transportStatute g else "") ++
            (if supplies.any (fun (s,_) => s.good == .communication) then communicationStatute g else "") ++
            (if supplies.any (fun (s,_) => s.good == .food) then foodStatute g else "") ++
            (if supplies.any (fun (s,i) => !s.exported && s.good == .food && agriculturalFoodClass (supplyJson g i)) then agriculturalFoodStatute g else "") ++
            (if supplies.any (fun (s,_) => classifiedSaleGood s.good) then classifiedSaleStatute g else "") ++
            (if g.year == 2026 && supplies.any (fun (s,i) => !s.exported && marketLine (supplyJson g i)) then marketStatute else "") ++
            (if supplies.any (fun (s,i) => !s.exported && wholesaleDeclared (supplyJson g i)) then wholesaleStatute g else "") ++
            (if supplies.any (fun (s,i) => !s.exported && workshopDestination (supplyJson g i)) then workshopStatute g else ""))] else []) ++ ownServiceCharges g }

def families : List Family := [salesF]

def absent : List Absent :=
  [{ oecd := .vat, why := "Cuba levies no value added tax: Ley 113 art. 132-150 tax retail sales and services on their gross value (Ley 174 (2025) art. 61 lists the year's taxes; none is a VAT)" }]

def notes : List String := []

def exciseClass (good : Good) : Bool :=
  [.cigarettes, .tobaccoOther, .beer, .wine, .spirits, .petrol, .diesel].contains good

def scopeNotices (g : CanonGlobal) (label : String) (good : Good) (amount quantity : Int) : List String :=
  if amount == 0 && quantity == 0 then [] else
  (if uncomputedService good then
    [s!"5112 {label} ({good.name}): service charging/exemption scope not modelled; no amount computed"] else [])
  ++ (if exciseClass good then
    [s!"5121 {label}: product/event-specific excise and payment treatment not modelled; no excise computed (Ley113arts140-145; " ++
      (if g.year == 2026 then "Ley181 (2026) art69)" else "Ley174 (2025) art85)")] else [])

def marketUnsupported (g : CanonGlobal) : List String :=
  (g.consumption.zipIdx.flatMap fun (s,i) =>
    if s.amount == 0 && s.quantity == 0 then [] else
    match marketIssue g s.good (spendJson g i) with
      | none => []
      | some why => [s!"5112 basket line {i + 1}: {why}; sales tax not computed"])
  ++ (if g.entity != .company then [] else g.company.sales.zipIdx.flatMap fun (s,i) =>
    if s.exported || (s.net == 0 && TaxKernel.K.«quantity».int (supplyJson g i) == 0) then [] else
    match marketIssue g s.good (supplyJson g i) with
      | none => []
      | some why => [s!"5112 supply line {i + 1}: {why}; sales tax not computed"])

def wholesaleUnsupported (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else g.company.sales.zipIdx.flatMap fun (s,i) =>
    if s.exported || (s.net == 0 && TaxKernel.K.«quantity».int (supplyJson g i) == 0) then [] else
    match wholesaleIssue g s.good (supplyJson g i) with
      | none => []
      | some why => [s!"5112 supply line {i + 1}: {why}; wholesale tax not computed"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (g.consumption.zipIdx.flatMap fun (s,i) =>
    scopeNotices g s!"basket line {i + 1}" s.good s.amount s.quantity)
  ++ (if g.entity != .company then [] else g.company.sales.zipIdx.flatMap fun (s,i) =>
    if s.exported then [] else scopeNotices g s!"supply line {i + 1}" s.good s.net (TaxKernel.K.«quantity».int (supplyJson g i)))
  ++ transportUnsupported g
  ++ communicationUnsupported g
  ++ classifiedSaleUnsupported g
  ++ foodUnsupported g
  ++ marketUnsupported g
  ++ wholesaleUnsupported g
  ++ ownServiceUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard rateOf .clothing == 1000
#guard rateOf .books == 0
#guard rateOf .communication == 1000

end CuGlobal.Consumption
