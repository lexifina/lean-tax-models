import CoGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import CoGlobal.FamilyIds
import CoGlobal.ChargeIds

/-!
# Colombia 2025: impuesto sobre la renta de personas jurídicas (1200)

Source: Estatuto Tributario (Secretaría del Senado; `co/law/et/estatuto_tributario_pr010.txt`).
* **art. 240** (Ley 2277 de 2022 art. 10): "La tarifa general del impuesto sobre la renta aplicable a las sociedades
  … será del treinta y cinco por ciento (35%)". The surcharges for financial institutions (par. 2) and the minimum
  tax (par. 6, tasa mínima de tributación 15 %).
* **art. 408** (Ley 2010 de 2019 art. 98): payments abroad of interest, commissions, fees, royalties, rents, personal
  services, technical services and assistance: "la tarifa de retención será del veinte por ciento (20%)"; **art. 245**
  (Ley 2277 de 2022 art. 4): dividends to foreign companies and non-residents 20 % (`co/law/et/estatuto_tributario_pr016.txt`,
  `pr010.txt`; Senado consolidation updated 15 Nov 2026). The 33 % on management fees (art. 408 inc. 7), the 1 % on
  reinsurance and the reduced rates for long-term loans are not modelled.
-/

namespace CoGlobal.Corporate
open TaxKernel TaxKernel.Global AmerCommon CoGlobal

def regime : CorpRegime :=
  { name := "Impuesto sobre la renta (personas jurídicas)", sched := Schedule.flat 3500 }

-- provenance: property (well-formedness of the parameter record)
theorem regime_valid : TaxKernel.Global.CorpRegime.wf regime = true := by decide

def citStatute : String := "Estatuto Tributario art. 240 (35 %)"

def wht : Wht :=
  { name := "Withholding tax (non-residents)", rules := [{ kind := .interest, rateBp := 2000, statute := "ET art. 408 inc. 1 (20 %)", chargeId := some CoGlobal.ChargeIds.WhtInterestNonResidents }, { kind := .royalty, rateBp := 2000, statute := "ET art. 408 inc. 1 (20 %)" }, { kind := .services, rateBp := 2000, statute := "ET art. 408 incs. 1-2 (20 %)" }, { kind := .dividend, rateBp := 2000, statute := "ET art. 245 (Ley 2277 de 2022 art. 4: 20 %)" }] }

-- provenance: property (well-formedness of the parameter record)
theorem wht_valid : TaxKernel.Global.Wht.wf wht = true := by decide

/- G-gft2-CO (30 Nov 2026). Régimen simple de tributación (SIMPLE), Estatuto Tributario arts. 903-916 (Senado
consolidation, `co/law/et/estatuto_tributario_pr036.txt`). Art. 905 num. 2: a person whose gross income of the
previous year was below 100.000 UVT may be a SIMPLE taxpayer (a legal person whose shareholders are natural persons,
num. 1); registration is an option (art. 909). Art. 908 (Ley 2277 de 2022 art. 44): "La tarifa del impuesto unificado
bajo el régimen simple de Tributación ... depende de los ingresos brutos anuales y de la actividad empresarial", the
consolidated rate applying to the year's gross income: numeral 2 ("Actividades comerciales al por mayor y detal;
servicios técnicos y mecánicos ..."): 1,6 % below 6.000 UVT, 2,0 % to 15.000, 3,5 % to 30.000, 4,5 % to 100.000;
numeral 1 (shops, minimarkets, hairdressers) 1,2 / 2,8 / 4,4 / 5,6 %; numeral 3 (food and drink, transport) 3,1 /
3,4 / 4,0 / 4,5 %; professional services (numeral revived by Sentencia C-540-23) 5,9 / 7,3 / 12 / 14,5 %.
Applied in place of the income tax when `company.flags` holds "smallBusinessElected" (the art. 909 registration), with
the activity by flag "coSimpleShop", "coSimpleFood" or "coSimpleProfessional" (else numeral 2); the previous year's
gross income is `company.priorYearRevenue` (else this year's turnover). UVT 49.799 (2025, CoTax.uvt) and 52.374
(2026, DIAN Resolución 000238 de 2025 art. 1, as `CompanyWealth`). The consolidated rate includes the municipal
industry and commerce tax (ICA), which the general regime here does not charge; the numeral 6 recycling rates, the
8 % consumption tax of par. 1, the pension credit (art. 903 par. 4) and the excluded activities (art. 906) are not
applied. -/
def simpleUvt (y : Nat) : Int := if y == 2026 then 52374 else CoTax.uvt

def simpleRates (co : Company) : List Int :=
  if co.flags.contains "coSimpleShop" then [120, 280, 440, 560]
  else if co.flags.contains "coSimpleFood" then [310, 340, 400, 450]
  else if co.flags.contains "coSimpleProfessional" then [590, 730, 1200, 1450]
  else [160, 200, 350, 450]

def simpleRate (g : CanonGlobal) : Int :=
  let u := simpleUvt g.year
  let t := g.company.turnover
  let r := simpleRates g.company
  if t < 6000 * u then r.getD 0 0 else if t < 15000 * u then r.getD 1 0
  else if t < 30000 * u then r.getD 2 0 else r.getD 3 0

def simpleApplies (g : CanonGlobal) : Bool :=
  let u := simpleUvt g.year
  g.company.flags.contains "smallBusinessElected" && decide (0 < g.company.turnover)
    && decide (g.company.turnover < 100000 * u)
    && decide (TaxKernel.K.«priorYearRevenue».int (g.raw.getObjValD TaxKernel.K.«company».name) g.company.turnover < 100000 * u)

def simpleCharge (g : CanonGlobal) : Charge :=
  charge .cit "Impuesto unificado bajo el régimen simple de tributación (SIMPLE)" g.company.turnover id
    (fun x => divR .down (simpleRate g * pos x) BP)
    (statute := "Estatuto Tributario arts. 905, 908 (Ley 2277 de 2022 art. 44), 909: SIMPLE consolidated rate on gross income (elected)")

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard simpleRates {} == [160, 200, 350, 450] && simpleUvt 2026 == 52374 && simpleUvt 2025 == 49799

/-- L057 (reviewer D11): the typed identity of the ordinary income-tax charge (regime.citCharge); ShareLoss,
CompanyOccasionalGains and DirectForeignTaxCredit select it by this id. -/
def citId : ChargeId := ⟨"co.cit"⟩

def citF : Family :=
  { name := "1200 Impuesto sobre la renta (personas jurídicas)", id := some CoGlobal.FamilyIds.fam1200ImpuestoSobreLaRentaPersonasJurid, covers := [.cit, .incomeOther],
    run := fun _ g _ =>
      if g.entity != .company then [] else
      (if simpleApplies g then [simpleCharge g] else [(regime.citCharge g.company citStatute).withId citId])
      ++ wht.charges g.company }

/-! ## Impuesto de industria y comercio (ICA) and avisos y tableros, Bogotá D.C. (2 Dec 2026)

Ley 14 de 1983 arts. 32, 33 (a municipal tax on the gross income of industrial, commercial and service activities)
and art. 37 (avisos y tableros, 15 % of the tax). Bogotá: Decreto Distrital 352 de 2002 art. 53 = Acuerdo 65 de 2002
art. 3 («Tarifa 2003 y siguientes (Por mil)»): industrial 4,14 / 6,9 / 8 / 11,04; commercial 4,14 / 6,9 / 13,8 / 11,04;
services 4,14 / 6,9 / 13,8 / 7 / 9,66; financial 11,04; as changed by Acuerdo 780 de 2020 arts. 6, 7 («Tarifa 2024 y
siguientes»: pharmaceutical manufacture 12,14; professional consulting and building contractors 8,66; consulting in a
liberal profession 7,66; civil engineering works 7,6; telecommunications 10,62; financial 13,1; delivery platforms
11,04). Art. 59 of the Decreto: avisos y tableros «tomando como base el impuesto a cargo total de industria y comercio
a la cual se aplicará una tarifa fija del 15%». The CIIU tariff of Acuerdo 1084 de 2026 art. 21 (Decreto Distrital 517
de 2026 art. 79) applies to yearly filers «desde el 1° de enero de 2027» and is not coded here.
Inputs: `company.icaMunicipality` = "bogota", `company.icaActivity` (a class below), `company.icaSigns` (true: the
taxpayer displays signs); base `company.turnover` (ingresos netos of the year). Without the municipality no charge. -/
def icaPerHundredThousand (a : String) : Option Int :=
  match a with
  | "industrialFoodFootwearClothing" => some 414
  | "industrialSteelTransportEquipment" => some 690
  | "industrialBookPublishing" => some 800
  | "industrialPharmaceutical" => some 1214
  | "industrialOther" => some 1104
  | "commerceFoodBooksMedicines" => some 414
  | "commerceBuildingMaterialsVehicles" => some 690
  | "commerceTobaccoLiquorFuelJewellery" => some 1380
  | "commerceOther" => some 1104
  | "serviceTransportPublishingBroadcasting" => some 414
  | "serviceCinema" => some 690
  | "serviceProfessionalConsultingBuildingContractors" => some 866
  | "serviceLiberalProfessionConsulting" => some 766
  | "serviceCivilEngineeringWorks" => some 760
  | "serviceTelecommunications" => some 1062
  | "serviceRestaurantHotelPawnSecurity" => some 1380
  | "servicePrivateSchool" => some 700
  | "serviceDeliveryPlatform" => some 1104
  | "serviceOther" => some 966
  | "financial" => some 1310
  | _ => none

def icaF : Family :=
  { name := "5113 Impuesto de industria y comercio, avisos y tableros (Bogotá)", covers := [.salesTax],
    run := fun _ g _ =>
      if g.entity != .company || simpleApplies g then [] else -- SIMPLE: the unified tax includes the ICA (ET art. 908)
      let co := g.raw.getObjValD TaxKernel.K.«company».name
      if TaxKernel.K.«icaMunicipality».str co != "bogota" then [] else
      match icaPerHundredThousand (TaxKernel.K.«icaActivity».str co) with
      | none => []
      | some r =>
        let base := pos g.company.turnover
        let ica := (base * r + 50000) / 100000
        let av := if TaxKernel.K.«icaSigns».bool co then (ica * 15 + 50) / 100 else 0
        (if ica > 0 then [flatCharge .salesTax "Impuesto de industria y comercio (Bogotá)" ica (level := .local) (base := base)
            (statute := "Ley 14 de 1983 arts. 32, 33; Acuerdo 65 de 2002 art. 3 (Decreto Distrital 352 de 2002 art. 53); Acuerdo 780 de 2020 arts. 6, 7")] else []) ++
        (if av > 0 then [flatCharge .salesTax "Impuesto complementario de avisos y tableros (Bogotá, 15 %)" av (level := .local) (base := ica)
            (statute := "Ley 14 de 1983 art. 37; Decreto Distrital 352 de 2002 art. 59")] else []) }

def icaNotes (g : CanonGlobal) : List String :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity == .company && TaxKernel.K.«icaMunicipality».str co != "" &&
      (TaxKernel.K.«icaMunicipality».str co != "bogota" || (icaPerHundredThousand (TaxKernel.K.«icaActivity».str co)).isNone) then
    ["ICA: only the Bogotá tariff is coded (company.icaMunicipality = bogota with a company.icaActivity class of Acuerdo 65 de 2002 art. 3); not computed for this municipality or activity"]
  else []

def familiesBase0 : List Family := [citF, icaF]

def absent : List Absent :=
  []

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  icaNotes g ++
  when (g.entity == .company) "losses brought forward, interest limitation and participation exemptions not modelled: taxable profit = profit + add-backs − exempt income"
  ++ when (g.entity == .company && simpleApplies g) "SIMPLE (ET arts. 903-916, elected by flag smallBusinessElected): the consolidated rate includes the municipal ICA; activity numeral by flag (coSimpleShop, coSimpleFood, coSimpleProfessional, else numeral 2); recycling rates, the 8 % consumption tax, the pension credit and the art. 906 exclusions not applied"
  ++ when (g.entity == .company) "tasa mínima de tributación (art. 240 par. 6) and sector surcharges not modelled; payments abroad: 33 % on management fees (art. 408), 1 % reinsurance, reduced long-term-loan rates not modelled"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard regime.citTax { profit := 1000000 } == 350000
#guard wht.amount { kind := .interest, amount := 1000000 } == 200000
#guard wht.amount { kind := .royalty, amount := 1000000 } == 200000
#guard wht.amount { kind := .services, amount := 1000000 } == 200000
#guard wht.amount { kind := .dividend, amount := 1000000 } == 200000

/-- Estatuto Tributario art. 117: "El gasto por intereses devengado a favor de terceros será deducible en la parte que no
exceda la tasa más alta que se haya autorizado cobrar a los establecimientos bancarios"; art. 118-1: interest on debts
to related parties is deductible only "en cuanto el monto total promedio de las mismas ... no exceda el resultado de
multiplicar por dos (2) el patrimonio líquido" of 31 December of the previous year; "no será deducible la proporción
de los intereses que exceda el límite".
Company keys: `relatedLoanInterest` (interest paid to the owner or a related party, as deducted in the stated profit),
`relatedLoanPrincipal` and `marketInterestRateBp` (the ceiling rate the provision names, basis points a year);
`equity` (the equity the ceiling of 2 times is measured on).
The part not deductible is added back to the profit. Without the keys nothing changes. -/
def relatedInterestExcess (g : CanonGlobal) : Int :=
  if g.entity != .company then 0 else
  let co := match g.raw.getObjVal? TaxKernel.K.«company».name with | .ok j => j | _ => Lean.Json.null
  let interest := max (TaxKernel.K.«relatedLoanInterest».int co) 0
  let principal := max (TaxKernel.K.«relatedLoanPrincipal».int co) 0
  if interest == 0 then 0 else
  let overRate : Int := match co.getObjVal? TaxKernel.K.«marketInterestRateBp».name with
    | .ok _ => if principal > 0 then max (interest - principal * max (TaxKernel.K.«marketInterestRateBp».int co) 0 / 10000) 0 else 0
    | _ => 0
  let thin : Int := match co.getObjVal? TaxKernel.K.«equity».name with
    | .ok _ =>
      let eq := max (TaxKernel.K.«equity».int co) 0
      if principal > 2 * eq then (if principal > 0 then (interest - overRate) * (principal - 2 * eq) / principal else interest - overRate) else 0
    | _ => 0
  min interest (overRate + thin)

def withRelatedInterest (g : CanonGlobal) : CanonGlobal :=
  if relatedInterestExcess g == 0 then g
  else { g with company := { g.company with addBacks := g.company.addBacks + relatedInterestExcess g } }

def families : List Family :=
  familiesBase0.map fun f => { f with run := fun args g prev => f.run args (withRelatedInterest g) prev }

end CoGlobal.Corporate
