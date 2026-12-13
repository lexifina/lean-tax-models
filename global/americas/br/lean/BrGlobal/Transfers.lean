import BrGlobal.Place
import BrGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import BrGlobal.FamilyIds

/-!
# Brazil 2025 (São Paulo): IPTU (4100) and ITBI (4400)

Sources: Município de São Paulo, Legislação Municipal (legislacao.prefeitura.sp.gov.br, fetched 2026-11-21; `br/law/`):
Lei 6.989/1966 (IPTU) and Lei 11.154/1991 (ITBI), compiled texts with every wording and the amending law. Grade A for
the rates; the R$ band limits are those printed in Lei 15.889/2013 (flagged).
* **IPTU, Lei 6.989 art. 7º** (Lei 13.250/2001): "O imposto calcula-se à razão de 1,0% sobre o valor venal do imóvel,
  para imóveis utilizados exclusiva ou predominantemente como residência"; **art. 7º-A** (Lei 15.889/2013): on the
  portion of the valor venal in each band: "até R$ 150.000,00 - 0,3%; acima de R$ 150.000,00 até R$ 300.000,00 - 0,1%;
  acima de R$ 300.000,00 até R$ 600.000,00 + 0,1%; acima de R$ 600.000,00 até R$ 1.200.000,00 + 0,3%; acima de R$
  1.200.000,00 + 0,5%". Marginal rates 0.7 / 0.9 / 1.1 / 1.3 / 1.5 %.
* **art. 8º**: other built property 1,5 %; **art. 8º-A** (Lei 15.889/2013): -0,4 / -0,2 / 0,0 / +0,2 / +0,4 % on the same
  bands: 1.1 / 1.3 / 1.5 / 1.7 / 1.9 %. Land (Imposto Territorial, arts. 23, 27 “1,5% sobre o valor venal”, 28): computed for confirmed unbuilt urban `.land` in named São Paulo municipality with a cadastral value; other land remains uncomputed.
* **ITBI, Lei 11.154 art. 10** (Lei 16.098/2014): "II - nas demais transmissões, pela alíquota de 3% (três por cento)";
  I: SFH/PAR/HIS purchases up to R$ 600.000: 0,5 % on the financed value up to R$ 100.000 and 3 % on the rest (financing
  not in the line: flagged). Base: the higher of the price and the venal value of reference (art. 7): `higherOfAssessed`.

**Pass 9 (2026-11-21), IPVA (kernel 2.4.0 vehicles):** Lei SP 13.296/2008 (ALESP updated text) art. 9 as worded by Lei 17.473/2021 (from 2022): 1.5 % trucks; 2 % buses, single-cab pickups, motorcycles and the listed machinery classes; 4 % any other motor vehicle (the former 3 % for alcohol/gas/electric engines was repealed by Lei 17.293/2020); art. 7 base: the valor venal; art. 13 VIII: exempt over 20 years. The vehicle's value is taken as the valor venal; kind strings "truck", "motorcycle", "bus", "minibus", "pickupSingleCab" select the lower rates; machinery needs a listed class or confirmed similar class for 2 %, otherwise art. 9 III applies to a motor vehicle. Art. 13 VII relief requires the stated machine type or use and an exemption-recognition assertion.

**Pass 14 (kernel 2.6.0): new vehicles by the month.** Lei 13.296 art. 3 II (taxable event of a new vehicle: its first acquisition by the consumer), art. 7 II (base: the invoice value) and art. 11 with its sole paragraph (proportional to the months left in the year, the month of the event included): one rule per month of first registration in 2025 and rate class; the 1 January rules (art. 3 I) select vehicles first registered up to 2024. A vehicle without `firstRegYear`, or a 2025 vehicle without `firstRegMonth`, is grade C.
-/

namespace BrGlobal.Transfers
open TaxKernel TaxKernel.Global AmerCommon BrGlobal

/-- IPTU, residential: art. 7º 1,0 % with the art. 7º-A bands (marginal). -/
def resSched : Schedule := Schedule.ofList [(0, 70), (150000, 90), (300000, 110), (600000, 130), (1200000, 150)]

-- provenance: property (well-formedness of the parameter record)
theorem resSched_valid : TaxKernel.Schedule.wf resSched = true := by decide
/-- IPTU, other built property: art. 8º 1,5 % with the art. 8º-A bands. -/
def otherSched : Schedule := Schedule.ofList [(0, 110), (150000, 130), (300000, 150), (600000, 170), (1200000, 190)]

-- provenance: property (well-formedness of the parameter record)
theorem otherSched_valid : TaxKernel.Schedule.wf otherSched = true := by decide

def iptu : PropertyTax :=
  { name := "IPTU (São Paulo)", sched := otherSched, homeSched := some resSched, kinds := [.home, .realEstate] }

-- provenance: property (well-formedness of the parameter record)
theorem iptu_valid : TaxKernel.Global.PropertyTax.wf iptu = true := by decide
/- Lei municipal 6.989/1966 art. 23 taxes “bem imóvel não construído, localizado
na zona urbana do Município”. Art. 27 sets “1,5% sobre o valor venal”; art. 28
(Lei 15.889/2013) applies marginal adjustments of “- 0,4%”, “- 0,2%”,
“0,0%”, “+ 0,2%”, “+ 0,4%” at R$150.000, R$300.000, R$600.000 and
R$1.200.000. The resulting rates equal otherSched for 2025 and 2026. -/
def territorial : PropertyTax :=
  { name := "Imposto Territorial Urbano (São Paulo)", sched := otherSched, kinds := [.land] }

-- provenance: property (well-formedness of the parameter record)
theorem territorial_valid : TaxKernel.Global.PropertyTax.wf territorial = true := by decide
/-- The code SP and the named municipality use the existing São Paulo convention; an
explicit other place never selects its municipal or State tariff. -/
def spPlace (r : String) : Bool := r == "" || r == "SP" || r == "São Paulo" || r == "Sao Paulo"

def vehicleJson (g : CanonGlobal) (k : Nat) : Lean.Json :=
  let assets := (g.assets.zipIdx.filter fun (a, _) => a.kind == .vehicle).map fun (_, i) => assetJson g i
  let companyVehicles := if g.entity == .company then (TaxKernel.K.«vehicles».arr (g.raw.getObjValD TaxKernel.K.«company».name)).toList else []
  (assets ++ companyVehicles).getD k Lean.Json.null

def vehicleFlag (g : CanonGlobal) (k : Nat) (field : String) : Bool :=
  boolField (vehicleJson g k) field

/-- Lei municipal 15.889/2013 art. 14, in force from 2014: “ficam remitidos os créditos
decorrentes do lançamento do IPTU com valor total inferior a R$ 20,00 (vinte reais), sendo
emitida notificação sem valor a pagar.” Multiple properties of one owner require the
assessment grouping, so only an unambiguous single-property record takes this remission. -/
/- Municipal Lei 17.719/2021 arts. 2 and 4 governs 2025; Lei 18.330/2025
arts. 2 and 4 governs 2026. Only a confirmed cadastral assessment of a selected
built property receives the year-specific relief. The per-asset assertions state
cadastral valuation, highest-relief property/possessor selection, exclusion of
condominium garages and commercial parking, and residential type/pattern/use. -/
def iptuReliefFacts (g : CanonGlobal) (a : Asset) (i : Nat) : Bool :=
  let j := assetJson g i
  let selectedCount := (g.assets.zipIdx.filter fun (b, k) =>
    b.person == a.person && TaxKernel.K.«iptuSelectedMaximumReliefProperty».bool (assetJson g k)).length
  (g.year == 2025 || g.year == 2026) && a.assessed > 0 &&
    TaxKernel.K.«iptuBuiltProperty».bool j && TaxKernel.K.«iptuCadastralValueConfirmed».bool j &&
    TaxKernel.K.«iptuSelectedMaximumReliefProperty».bool j && selectedCount == 1 &&
    TaxKernel.K.«iptuNotGarageOrCommercialParking».bool j

def iptuBuiltExempt (g : CanonGlobal) (a : Asset) (i : Nat) : Bool :=
  let j := assetJson g i
  let v := iptu.value a
  let generalLimit := if g.year == 2025 then 120000 else 150000
  let residentialLimit := if g.year == 2025 then 230000 else 260000
  iptuReliefFacts g a i &&
    (v <= generalLimit ||
      (a.kind == .home && TaxKernel.K.«iptuResidentialType12PatternABC».bool j &&
       generalLimit < v && v <= residentialLimit))

/- Municipal São Paulo Lei 17.719/2021 art. 3 (exercise 2025): I “R$ 360.000,00
... e 2 (duas) vezes o valor venal ... superior a R$ 120.000,00 ... inferior a
R$ 180.000,00”; II “R$ 690.000,00 ... superior a R$ 230.000,00 ... inferior a
R$ 345.000,00”. Lei 18.330/2025 art. 3 (exercise 2026): I “R$ 450.000,00 ...
superior a R$ 150.000,00 ... inferior a R$ 225.000,00”; II “R$ 780.000,00 ...
superior a R$ 260.000,00 ... inferior a R$ 390.000,00”. Art. 4 in both laws
requires one maximum-benefit property and excludes garages and commercial parking.
The discount reduces the cadastral value on which the property tax is assessed. -/
def iptuDiscountedValue (g : CanonGlobal) (a : Asset) (i : Nat) : Int :=
  let v := iptu.value a
  if !iptuReliefFacts g a i then v else
  let j := assetJson g i
  let specialResidential := a.kind == .home && TaxKernel.K.«iptuResidentialType12PatternABC».bool j
  if specialResidential then
    let lo := if g.year == 2025 then 230000 else 260000
    let hi := if g.year == 2025 then 345000 else 390000
    let sum := if g.year == 2025 then 690000 else 780000
    if lo < v && v < hi then v - (sum - 2 * v) else v
  else
    let lo := if g.year == 2025 then 120000 else 150000
    let hi := if g.year == 2025 then 180000 else 225000
    let sum := if g.year == 2025 then 360000 else 450000
    if lo < v && v < hi then v - (sum - 2 * v) else v

def iptuDiscountedAsset (g : CanonGlobal) (a : Asset) (i : Nat) : Asset :=
  { a with assessed := iptuDiscountedValue g a i }

/- Municipal São Paulo Lei 15.889/2013 art. 9º caput: “A diferença
nominal entre o crédito tributário total do IPTU do exercício do lançamento
e o do exercício anterior fica limitada”. Article 9º I: residential
“a 10% (dez por cento) ... nos demais exercícios” in 2025 and 2026;
II: other built property “a 15% (quinze por cento) ... nos exercícios de
2015 a 2025”. Lei 18.330/2025 art. 10 changes II to “a 10% (dez por
cento) ... nos exercícios seguintes” for 2026. Art. 9º §§1–5 require
cadastral recomputation, exclude
value-based exemptions from the comparison and distinguish excess land and
unbuilt property. This narrow branch requires explicit no-change, no-exemption,
no-excess-land, built-use and prior comparable-credit assertions; otherwise the
ordinary current-year assessment remains. The input credit is whole BRL. -/
def iptuCapFacts (g : CanonGlobal) (a : Asset) (i : Nat) : Bool :=
  let j := assetJson g i
  let useConfirmed :=
    (a.kind == .home && TaxKernel.K.«iptuResidentialUseConfirmed».bool j) ||
    (a.kind == .realEstate && TaxKernel.K.«iptuNonResidentialUseConfirmed».bool j)
  (g.year == 2025 || g.year == 2026) && a.assessed > 0 && useConfirmed &&
    TaxKernel.K.«iptuBuiltProperty».bool j && TaxKernel.K.«iptuCadastralValueConfirmed».bool j &&
    TaxKernel.K.«iptuPriorComparableCreditConfirmed».bool j &&
    TaxKernel.K.«iptuPriorComparableCredit».int j (-1) > 0 &&
    TaxKernel.K.«iptuNoCadastralChange».bool j &&
    TaxKernel.K.«iptuNoValueBasedExemption».bool j &&
    TaxKernel.K.«iptuNoExcessLand».bool j && TaxKernel.K.«iptuNoOtherRelief».bool j &&
    !iptuBuiltExempt g a i && iptuDiscountedValue g a i == iptu.value a

def iptuCappedDue (g : CanonGlobal) (a : Asset) (i : Nat) (gross : Int) : Int :=
  if !iptuCapFacts g a i then gross else
  let prior := TaxKernel.K.«iptuPriorComparableCredit».int (assetJson g i) (-1)
  let increase := if a.kind == .home then 10 else if g.year == 2025 then 15 else 10
  min gross (prior + prior * increase / 100)

/- The land-specific tariff needs affirmative urban, unbuilt and cadastral facts;
the named municipality prevents treating a State code as São Paulo city. -/
def iptuLandFacts (g : CanonGlobal) (a : Asset) (i : Nat) : Bool :=
  let j := assetJson g i
  (g.year == 2025 || g.year == 2026) && a.kind == .land &&
    (BrGlobal.BrPlace.ofText a.region == BrGlobal.BrPlace.saoPaulo || BrGlobal.BrPlace.ofText a.region == BrGlobal.BrPlace.saoPaulo) && a.assessed > 0 &&
    TaxKernel.K.«iptuUnbuiltLand».bool j && !TaxKernel.K.«iptuBuiltProperty».bool j &&
    TaxKernel.K.«iptuUrbanZoneConfirmed».bool j && TaxKernel.K.«iptuCadastralValueConfirmed».bool j &&
    TaxKernel.K.«iptuTaxpayerPropertyInterestConfirmed».bool j

def iptuDue (g : CanonGlobal) (a : Asset) (i : Nat) : Int :=
  let sameOwner := (g.assets.filter fun b =>
    (iptu.kinds.contains b.kind || b.kind == .land) && spPlace b.region && b.person == a.person).length
  let gross := (if iptuLandFacts g a i then territorial else iptu).amount (iptuDiscountedAsset g a i)
  let assessedDue := if iptuBuiltExempt g a i then 0 else iptuCappedDue g a i gross
  if sameOwner == 1 && assessedDue < 20 then 0 else assessedDue

/-- Lei municipal 6.989/1966 arts. 2º and 23 distinguish built and
unbuilt urban property in São Paulo municipality. -/
def iptuF : Family :=
  { name := "4100 IPTU São Paulo", covers := [.propertyRecurrent],
    run := fun _ g _ =>
      (g.assets.zipIdx.filter fun (a, i) =>
        (iptu.kinds.contains a.kind && spPlace a.region) || iptuLandFacts g a i).map fun (a, i) =>
        let land := iptuLandFacts g a i
        let levy := if land then territorial else iptu
        let billed := iptuDiscountedAsset g a i
        charge .propertyRecurrent levy.name (levy.value a) (fun _ => levy.base billed) (fun _ => iptuDue g a i)
          (event := s!"asset {i + 1}") (level := .local)
          (statute := if land then
              "Lei municipal 6.989/1966 arts. 23, 27, 28 (Lei 15.889/2013); IPTU territorial urbano"
            else "Lei municipal 6.989/1966 arts. 2º, 7º, 7º-A, 8º, 8º-A (Lei 15.889/2013)" ++
              (if iptuBuiltExempt g a i then
                (if g.year == 2025 then "; Lei municipal 17.719/2021 arts. 2º e 4º (2025)"
                 else "; Lei municipal 18.330/2025 arts. 2º e 4º (2026)")
               else if iptuDiscountedValue g a i != iptu.value a then
                (if g.year == 2025 then "; Lei municipal 17.719/2021 arts. 3º e 4º (2025)"
                 else "; Lei municipal 18.330/2025 arts. 3º e 4º (2026)") else "") ++
              (if iptuCappedDue g a i (iptu.amount billed) < iptu.amount billed then
                (if g.year == 2025 then "; Lei municipal 15.889/2013 art. 9º I-II (2025)"
                 else "; Lei municipal 15.889/2013 art. 9º I-II (Lei 18.330/2025 art. 10; 2026)")
               else "")) }

def itbi : TransferDuty := { name := "ITBI (São Paulo)", sched := Schedule.flat 300, higherOfAssessed := true }

-- provenance: property (well-formedness of the parameter record)
theorem itbi_valid : TaxKernel.Global.TransferDuty.wf itbi = true := by decide
/-- Lei municipal 11.154/1991 art. 1º parágrafo único: “imóveis situados no território deste Município”. -/
def itbiF : Family :=
  { name := "4400 ITBI São Paulo", id := some BrGlobal.FamilyIds.fam4400ItbiSaoPaulo, covers := [.transactions],
    run := fun _ g _ =>
      (g.purchases.zipIdx.filter fun (p, _) => itbi.kinds.contains p.kind && spPlace p.region).map fun (p, i) =>
        charge .transactions itbi.name p.price (fun _ => itbi.base p) (fun _ => itbi.amount p)
          (event := s!"purchase {i + 1}") (level := .local)
          (statute := "Lei municipal 11.154/1991 art. 1º parágrafo único, art. 10 II (3 %, Lei 16.098/2014), art. 7 (valor venal de referência)") }

/-- IPVA SP 2025 (Lei 13.296 art. 9, 13 VIII): the first rule that computes applies (vehicleTaxFamily firstOnly). -/
def ipvaOld : VehicleTax := { name := "IPVA (SP): over 20 years, exempt", regTo := 2004, level := .state, statute := "Lei SP 13.296/2008 art. 13 VIII: exempt, vehicles over 20 years from manufacture (first registration is a proxy only when manufacture year is not supplied)" }
/-- Lei SP 13.296/2008 art. 13 VIII: “veículo com mais de 20 (vinte)
anos de fabricação”. A positive manufacture year governs when supplied; an
earlier first registration is inconsistent with it. Without a valid manufacture
year the first-registration year remains a conservative old-age proxy. -/
def ipvaManufactureYear (g : CanonGlobal) (k : Nat) : Int :=
  TaxKernel.K.«manufactureYear».int (vehicleJson g k) (-1)

def ipvaManufactureYearValid (g : CanonGlobal) (k : Nat) : Bool :=
  0 < ipvaManufactureYear g k && ipvaManufactureYear g k <= (g.year : Int)

def ipvaManufactureAgeEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  let m := ipvaManufactureYear g k
  ipvaManufactureYearValid g k && m + 20 < (g.year : Int) &&
    (v.firstRegYear == 0 || m <= (v.firstRegYear : Int))

def ipvaManufactureAgeExempt : VehicleTax :=
  { name := "IPVA (SP): more than 20 years from manufacture, exempt", level := .state,
    statute := "Lei SP 13.296/2008 art. 13 VIII: vehicle with more than 20 years from manufacture; stated manufacture year" }

/-- Lei SP 13.296/2008 art. 13 I–II: "máquinas utilizadas essencialmente
para fins agrícolas" and "veículo ferroviário". Machine use or railway status
and, conservatively, recognition under § 1º are per-vehicle assertions. -/
def ipvaAgriRailExempt : VehicleTax :=
  { name := "IPVA (SP): qualified agricultural machine or railway vehicle exempt", level := .state,
    statute := "Lei SP 13.296/2008 art. 13 I–II: machine used essentially for agriculture or railway vehicle; § 1º recognition asserted when required" }

def ipvaAgriRailExemptEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  vehicleFlag g k "ipvaArt13ExemptionRecognized" &&
    ((v.kind == .machinery && vehicleFlag g k "ipvaEssentialAgriculturalUse") ||
      (([.rail, .railVehicle, .locomotive, .machinery] : List TaxKernel.Global.VehicleKind).contains v.kind &&
        vehicleFlag g k "ipvaRailVehicle"))

/-- Lei SP 13.296/2008 transitional art. 4 (Lei 18.065/2024): buses and trucks exclusively
powered by hydrogen or natural gas (including biomethane) are exempt in 2025–2029. -/
def ipvaAltFuel : VehicleTax :=
  { name := "IPVA (SP): exclusive hydrogen or natural-gas bus/truck, exempt", kinds := [.bus, .truck],
    level := .state, statute := "Lei SP 13.296/2008 transitional art. 4 (Lei 18.065/2024): 2025–2029 buses or trucks exclusively powered by hydrogen or natural gas, including biomethane" }

def ipvaAltFuelEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  2025 <= g.year && g.year <= 2029 && ([.bus, .truck] : List TaxKernel.Global.VehicleKind).contains v.kind &&
    (v.fuel == .hydrogen || v.fuel == .cng) && vehicleFlag g k "ipvaExclusiveFuel"
/-- State of São Paulo, 2025 and 2026. Held official ALESP Lei 13.296/2008 art. 9 § 3º,
2021 wording effective 1 January 2022 (br/law/alesp_lei13296_2008.html,
https://www.al.sp.gov.br/repositorio/legislacao/lei/2008/lei-13296-23.12.2008.html,
fetched 2026-11-21, SHA-256 a1bb5bdd6f2cd65c9427f2a1e7dec03ccec245b5ad448b19447546515f3b42ac):
"Será aplicada, excepcionalmente, a alíquota de 3% (três por cento) para veículos
fabricados até 31 de dezembro de 2008 que utilizarem motor especificado para
funcionar exclusivamente a gasolina, quando adaptado para funcionar de maneira
combinada com gás natural veicular ou gás natural comprimido". The manufacture
year, original engine and combined conversion are separate per-vehicle facts.
The normal over-20-year exemption remains prior in the family order. -/
def ipvaGasConversion : VehicleTax :=
  { regTo := 2024, name := "IPVA (SP) 3 %: qualified natural-gas conversion",
    parts := [(.value, QtyTable.perUnit 300 10000)], level := .state,
    statute := "Lei SP 13.296/2008 art. 9 § 3º (Lei 17.473/2021, effective 2022): 3 % for a vehicle manufactured by 2008 with an originally gasoline-only engine adapted for combined GNV or CNG use; all facts stated" }

def ipvaGasConversionEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  let m := ipvaManufactureYear g k
  ipvaManufactureYearValid g k && m <= 2008 &&
    (v.firstRegYear == 0 || m <= (v.firstRegYear : Int)) &&
    v.fuel == .cng && vehicleFlag g k "ipvaOriginalGasolineOnlyEngine" &&
    vehicleFlag g k "ipvaCombinedNaturalGasAdaptation"

def ipvaTruck : VehicleTax := { regTo := 2024, name := "IPVA (SP) 1.5 %", kinds := [.truck], parts := [(.value, QtyTable.perUnit 150 10000)], level := .state, statute := "Lei SP 13.296/2008 art. 9 I (Lei 17.473/2021): 1.5 % trucks" }
/-- Lei SP 13.296/2008 art. 9 II(c): “motocicletas, ciclomotores,
motonetas, triciclos e quadriciclos” at 2 % in 2025 and 2026. -/
def smallMotoKinds : List TaxKernel.Global.VehicleKind := [.motorcycle, .motocicleta, .moped, .ciclomotor, .scooter, .motoneta]
def ipvaTwoPercentKinds : List TaxKernel.Global.VehicleKind :=
  smallMotoKinds ++ [.tricycle, .triciclo, .quadricycle, .quadriciclo, .bus, .minibus, .pickupSingleCab]
def ipva2 : VehicleTax := { regTo := 2024, name := "IPVA (SP) 2 %", kinds := ipvaTwoPercentKinds, parts := [(.value, QtyTable.perUnit 200 10000)], level := .state, statute := "Lei SP 13.296/2008 art. 9 II a-d (Lei 17.473/2021): 2 %, including motocicletas, ciclomotores, motonetas, triciclos e quadriciclos" }
/-- Lei SP 13.296/2008 art. 9 II(d): "máquinas de terraplenagem, empilhadeiras,
guindastes, locomotivas, tratores e similares" take 2 %; art. 9 III leaves other
motor vehicles at 4 %. The exact machine class must be stated for this branch. -/
def ipvaMachineClass (g : CanonGlobal) (k : Nat) : String :=
  TaxKernel.K.«ipvaMachineClass».str (vehicleJson g k)

def ipvaMachineryRateEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  let c := ipvaMachineClass g k
  v.kind == .machinery &&
    (["earthmoving", "forklift", "crane", "locomotive", "tractor"].contains c ||
      (c == "similar" && vehicleFlag g k "ipvaMachinerySimilarConfirmed"))

def ipvaMachinery2 : VehicleTax :=
  { regTo := 2024, name := "IPVA (SP) 2 %: classified machinery", kinds := [.machinery],
    parts := [(.value, QtyTable.perUnit 200 10000)], level := .state,
    statute := "Lei SP 13.296/2008 art. 9 II(d): 2 % for earthmoving machines, forklifts, cranes, locomotives, tractors and confirmed similar machines" }

/-- Lei SP 13.296/2008 art. 13 VII: "máquina de terraplanagem, empilhadeira,
guindaste e demais máquinas utilizadas na construção civil ou por estabelecimentos
industriais ou comerciais, para monte e desmonte de cargas". For another machine,
the use assertion covers the exact statutory use; the recognition assertion covers
the administrative step of art. 13 § 1º when it applies. -/
def ipvaMachineryExempt : VehicleTax :=
  { name := "IPVA (SP): qualified machinery exempt", kinds := [.machinery], level := .state,
    statute := "Lei SP 13.296/2008 art. 13 VII and § 1º: named machinery or another machine in the stated construction/industrial/commercial load-handling use, with exemption recognition asserted" }

def ipvaMachineryExemptEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  let c := ipvaMachineClass g k
  v.kind == .machinery && vehicleFlag g k "ipvaMachineryExemptionRecognized" &&
    (["earthmoving", "forklift", "crane"].contains c ||
      (c != "" && vehicleFlag g k "ipvaQualifyingMachineryUse"))

/-- Lei SP 13.296/2008 art. 13 IV, VI and §§ 1–3. A taxi claim must state
the professional owner's single vehicle and its professional use. A bus claim
must state exclusive authorized urban/metropolitan passenger service; for an
individual, the one-vehicle autonomous-driver condition is additional. Both
need regular registration/licensing at the taxable event and recognition when
the exemption is not general. Two same-person claims cannot both be single. -/
def ipvaArt13PublicExempt : VehicleTax :=
  { name := "IPVA (SP): qualified public passenger service exempt", level := .state,
    statute := "Lei SP 13.296/2008 art. 13 IV or VI, § 1º (recognition when non-general), § 2º items 1–2 (registration/licensing and lease) and § 3º (individual bus owner: one qualified autonomous-driver vehicle)" }

def ipvaArt13RegularAndRecognized (g : CanonGlobal) (k : Nat) : Bool :=
  vehicleFlag g k "ipvaRegularAtTaxableEvent" &&
    vehicleFlag g k "ipvaArt13ExemptionRecognized"

def ipvaTaxiExemptEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  g.entity != .company && vehicleFlag g k "ipvaTaxiProfessionalUseQualified" &&
    ipvaArt13RegularAndRecognized g k &&
    (g.vehicles.zipIdx.filter fun (w, j) =>
      w.person == v.person && vehicleFlag g j "ipvaTaxiProfessionalUseQualified").length == 1

def ipvaBusExemptEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  ([.bus, .minibus] : List TaxKernel.Global.VehicleKind).contains v.kind &&
    vehicleFlag g k "ipvaExclusiveAuthorizedUrbanService" &&
    ipvaArt13RegularAndRecognized g k &&
    (g.entity == .company ||
      (vehicleFlag g k "ipvaAutonomousDriverQualified" &&
        (g.vehicles.zipIdx.filter fun (w, j) =>
          w.person == v.person && ([.bus, .minibus] : List TaxKernel.Global.VehicleKind).contains w.kind &&
            vehicleFlag g j "ipvaAutonomousDriverQualified").length == 1))

def ipvaArt13PublicEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  ipvaTaxiExemptEligible g v k || ipvaBusExemptEligible g v k

/-- Lei SP 13.296/2008 art. 13 IX and § 4º (from 2024): a school-
transport vehicle owned and used professionally by an autonomous driver,
with the municipal concession/permit, appropriate driving licence and DETRAN-SP
registration. The one-vehicle limit is counted by beneficiary person. Section
2's separate taxable-event regularity condition covers IV–VI and X, not IX. -/
def ipvaSchoolExempt : VehicleTax :=
  { name := "IPVA (SP): qualified professional school transport exempt", level := .state,
    statute := "Lei SP 13.296/2008 art. 13 IX and § 4º (Lei 17.623/2023, effective 2024): one school-transport vehicle of a professional autonomous driver with municipal concession/permit, appropriate driving licence and DETRAN-SP registration; § 1º recognition asserted when required" }

def ipvaSchoolExemptEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  g.entity != .company && vehicleFlag g k "ipvaSchoolTransportProfessionalQualified" &&
    vehicleFlag g k "ipvaSchoolMunicipalPermitDetranQualified" &&
    vehicleFlag g k "ipvaArt13ExemptionRecognized" &&
    (g.vehicles.zipIdx.filter fun (w, j) =>
      w.person == v.person && vehicleFlag g j "ipvaSchoolTransportProfessionalQualified").length == 1

def ipva4 : VehicleTax := { regTo := 2024, name := "IPVA (SP) 4 %", parts := [(.value, QtyTable.perUnit 400 10000)], level := .state, statute := "Lei SP 13.296/2008 art. 9 III (Lei 17.473/2021): 4 % any other motor vehicle" }
/-- Lei SP 13.296/2008 art. 9 § 1 (Lei 17.473/2021): the class-III 4 %
vehicle's rate is 1 % for an eligible rental-company vehicle registered in São Paulo.
The per-vehicle input flag asserts rental destination, ownership/lease, State registration,
at least 50 % rental revenue and executive recognition under § 2. -/
def ipvaRental : VehicleTax :=
  { regTo := 2024, name := "IPVA (SP) 1 % rental fleet", parts := [(.value, QtyTable.perUnit 100 10000)],
    level := .state, statute := "Lei SP 13.296/2008 art. 9 § 1 (1 % on class-III rental vehicles registered in SP) and § 2 (at least 50 % rental revenue and executive recognition); qualified facts stated" }

def ipvaRentalEligible (g : CanonGlobal) (v : Vehicle) (k : Nat) : Bool :=
  g.entity == .company && v.kind != .machinery && !ipvaTruck.kinds.contains v.kind && !ipva2.kinds.contains v.kind &&
    vehicleFlag g k "ipvaRentalFleetQualified"
/-- art. 3 II-X, 7 II, 11: a vehicle first acquired in month k + 1 of 2025 pays `rateBp` x value x (12 - k) / 12. -/
def ipvaNew (t : VehicleTax) (rateBp : Int) : List VehicleTax := (List.range 12).map fun (k : Nat) =>
  { t with
      name := s!"{t.name} (first acquired in month {k + 1} of 2025: {12 - k}/12)", regTo := 0, occasion := .registration,
      proRata := false, «when» := [(.firstRegMonth, (k : Int), (k : Int) + 1)],
      parts := [(.value, QtyTable.perUnit (rateBp * (12 - (k : Int))) 120000)],
      statute := t.statute ++ s!"; art. 3 II and 11 (with sole paragraph): {12 - k}/12 of the year, the month of acquisition included; art. 7 II: invoice value" }

def ipvaTs : List VehicleTax := [ipvaOld, ipvaTruck, ipva2, ipva4] ++ ipvaNew ipvaTruck 150 ++ ipvaNew ipva2 200 ++ ipvaNew ipva4 400
/-- Lei estadual 13.296/2008 art. 4º: São Paulo IPVA is due at the owner's domicile
or residence “neste Estado”. Preserve original vehicle indices in mixed-place inputs. -/
def spVehicleCharges (ts : List VehicleTax) (g : CanonGlobal) : List Charge :=
  g.vehicles.zipIdx.flatMap fun (v, k) =>
    if !spPlace v.region then [] else
    ((ts.filter (·.computesIn g v)).take 1).map (·.toChargeIn g v k)

def ipvaF : Family :=
  { (vehicleTaxFamily "IPVA (São Paulo)" ipvaTs (firstOnly := true)) with
    run := fun _ g _ =>
      g.vehicles.zipIdx.flatMap fun (v, k) =>
        if !spPlace v.region then [] else
        let ts :=
          (if ipvaManufactureYearValid g k then
            (if ipvaManufactureAgeEligible g v k then [ipvaManufactureAgeExempt] else [])
           else [ipvaOld]) ++
          (if ipvaAgriRailExemptEligible g v k then [ipvaAgriRailExempt] else []) ++
          (if ipvaArt13PublicEligible g v k then [ipvaArt13PublicExempt] else []) ++
          (if ipvaSchoolExemptEligible g v k then [ipvaSchoolExempt] else []) ++
          (if ipvaMachineryExemptEligible g v k then [ipvaMachineryExempt] else []) ++
          (if ipvaAltFuelEligible g v k then [ipvaAltFuel] else []) ++
          (if ipvaGasConversionEligible g v k then [ipvaGasConversion] ++ ipvaNew ipvaGasConversion 300 else []) ++
          (if ipvaRentalEligible g v k then [ipvaRental] ++ ipvaNew ipvaRental 100 else []) ++
          (if ipvaMachineryRateEligible g v k then [ipvaMachinery2] ++ ipvaNew ipvaMachinery2 200 else []) ++
          ipvaTs.drop 1
        ((ts.filter (·.computesIn g v)).take 1).map (·.toChargeIn g v k) }

def families : List Family := [iptuF, itbiF, ipvaF]

def absent : List Absent :=
  []

def notes : List String := []

/-- Missing vehicle facts only for records to which the São Paulo State family applies. -/
def spVehicleUnknown (ts : List VehicleTax) (g : CanonGlobal) : List String :=
  g.vehicles.zipIdx.filterMap fun (v, k) =>
    if !spPlace v.region || ts.any (·.computesIn g v) then none else
    match (ts.filter (·.selects g.year v)).head? with
    | some t => some s!"{t.oecd.code} IPVA (São Paulo): vehicle {k + 1} ({v.source}, {v.kind}): {", ".intercalate ((t.missing g.year v).map (·.name) ++ t.lacks27 g v)} not given (grade C)"
    | none => none

def unsupported (_ : List String) (g : CanonGlobal) : List String := when ((g.assets.zipIdx).any fun (a, i) =>
    spPlace a.region && a.kind == .land && !iptuLandFacts g a i)
    "Imposto Territorial Urbano (Lei 6.989 arts. 23, 27, 28, 29): urban zone, unbuilt status, taxpayer interest, named São Paulo municipality and cadastral assessment not all confirmed; amount not computed"
  ++ when (g.assets.any fun a => spPlace a.region && (a.kind == .home || a.kind == .realEstate)) "IPTU: value uses assessed when supplied, else market value; municipal cadastral valuation, residential exemptions and annual billed-tax increase caps are not independently verified"
  ++ when (g.assets.any fun a => iptu.kinds.contains a.kind && spPlace a.region &&
    (g.assets.filter fun b => iptu.kinds.contains b.kind && spPlace b.region && b.person == a.person).length > 1)
    "IPTU (São Paulo): the small-credit remission on multiple properties of one owner needs the assessment grouping"
  ++ when (g.purchases.any fun p => spPlace p.region && p.firstHome) "ITBI: the SFH/PAR/HIS rate (0,5 % on the financed part up to R$ 100.000, art. 10 I) needs the financed value: 3 % charged"
  ++ when (g.vehicles.any fun v => spPlace v.region) "IPVA (SP): a blank vehicle region uses the São Paulo convention; an explicitly stated other place receives no São Paulo charge. Value taken as the valor venal of art. 7; transitional art. 4 applied only for stated exclusive hydrogen/natural-gas buses or trucks; the indexed-value hybrid exemption of transitional art. 5 is not applied; art. 9 § 1 rental 1 % applies only when per-vehicle qualified fleet facts are stated; a vehicle first acquired in 2025 pays by the month of first registration (art. 3 II, 11), the 1 January rules read firstRegYear (up to 2024): no year, or a 2025 vehicle without a month, is grade C; a used vehicle brought from another State in 2025 (art. 3 IX, also proportional) is taken as a 1 January vehicle"
  ++ when ((g.vehicles.zipIdx).any fun (v, k) => spPlace v.region && ([.bus, .truck] : List TaxKernel.Global.VehicleKind).contains v.kind &&
      (v.fuel == .hydrogen || v.fuel == .cng) && !vehicleFlag g k "ipvaExclusiveFuel")
    "IPVA (SP): transitional art. 4 (2025–2029) exemption requires exclusively hydrogen or natural-gas power; exclusivity not stated, ordinary rate charged"
  ++ when ((g.vehicles.zipIdx).any fun (v, k) => spPlace v.region && v.kind == .machinery &&
      !ipvaMachineryRateEligible g v k && !ipvaMachineryExemptEligible g v k)
    "IPVA (SP): generic machinery defaults to art. 9 III ordinary 4 % when no other exemption applies; art. 9 II(d) 2 % requires a named or confirmed similar class, and art. 13 VII relief requires exact type/use and recognition facts"
  ++ spVehicleUnknown ipvaTs g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard iptu.amount { kind := .home, value := 500000 } == 4600
#guard iptu.amount { kind := .realEstate, value := 500000 } == 6600
#guard itbi.amount { kind := .home, price := 800000 } == 24000
#guard itbi.amount { kind := .home, price := 800000, assessed := 900000 } == 27000
#guard ipva4.amount 2025 { value := 100000 } == 4000
#guard ipva2.amount 2025 { kind := "motorcycle", value := 100000 } == 2000
#guard ipvaTruck.amount 2025 { kind := "truck", value := 100000 } == 1500
#guard ipvaMachinery2.amount 2025 { kind := "machinery", value := 100000 } == 2000
#guard ipvaMachineryExempt.amount 2025 { kind := "machinery", value := 100000 } == 0
#guard ipvaArt13PublicExempt.amount 2025 { kind := "bus", value := 100000 } == 0
#guard ipvaManufactureAgeExempt.amount 2025 { kind := "car", value := 100000 } == 0
#guard ipvaAgriRailExempt.amount 2025 { kind := "machinery", value := 100000 } == 0
#guard ipvaSchoolExempt.amount 2025 { kind := "car", value := 100000 } == 0
-- new car (4 %) acquired in March 2025, invoice 100.000: 4.000 x 10/12 = 3.333,3
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ipvaNew ipva4 400).getD 2 ipva4).amount 2025 { value := 100000, firstRegYear := 2025, firstRegMonth := 3, newReg := true } == 3333
-- new motorcycle (2 %) November, 30.000: 600 x 2/12 = 100
#guard ((ipvaNew ipva2 200).getD 10 ipva2).amount 2025 { kind := "motorcycle", value := 30000, firstRegYear := 2025, firstRegMonth := 11, newReg := true } == 100
-- new truck (1.5 %) July, 500.000: 7.500 x 6/12 = 3.750
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((ipvaNew ipvaTruck 150).getD 6 ipvaTruck).amount 2025 { kind := "truck", value := 500000, firstRegYear := 2025, firstRegMonth := 7, newReg := true } == 3750
#guard ipva4.computes 2025 { value := 100000, firstRegYear := 2025, firstRegMonth := 3, newReg := true } == false
#guard ipva4.computes 2025 { value := 100000, firstRegYear := 2020 } == true
#guard (ipvaTs.filter (·.computes 2025 { value := 100000, firstRegYear := 2025, firstRegMonth := 3, newReg := true })).length == 1
#guard (ipvaTs.filter (·.computes 2025 { value := 100000, firstRegYear := 2025, newReg := true })).isEmpty

end BrGlobal.Transfers
