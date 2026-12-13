import EsGlobal.Model
import TaxKernel.Keys

/-!
# ES 2026 (Galicia): 100 % AJD stamp-duty deduction on business-premises mortgages & leasing
## Galicia Decreto Legislativo 1/2011, art. 17.Seis (cross-referencing art. 17.Cinco; drafting fault citing «apartado Siete anterior»)

Worker / model header: 4 Neon (job mfx62).

## Official statutory sources (in force for tax year 2026; Eight Checks)
1. **Comunidad Autónoma de Galicia — Decreto Legislativo 1/2011, de 28 de julio**, por el que se aprueba el texto
   refundido de las disposiciones legales de la Comunidad Autónoma de Galicia en materia de tributos cedidos por el
   Estado (BOE consolidated text):
   - URL: `https://www.boe.es/buscar/act.php?id=BOE-A-2011-18161`
   - Version date: `Última actualización publicada el 27/03/2026` (Art. 17 last updated `31/12/2025`, effective
     `01/01/2026`; Art. 15 last updated `27/03/2026` per STC 20/2026, BOE-A-2026-7122).
   - Verified copy SHA-256: `46ff037ff37112c09fc425aa5b975e6469ae972c4d9cf3095651c91b571f6d60`
2. **State — Real Decreto Legislativo 1/1993, de 24 de septiembre (TRLITPAJD)**, BOE consolidated text:
   - URL: `https://www.boe.es/buscar/act.php?id=BOE-A-1993-25359`
   - Held copy: `europe/es/law/itpajd.txt` (includes RDL 7/2026 of 20/03/2026 amendment to art. 45.I.B; arts. 29–31 and
     45.II unchanged for 2026).
   - SHA-256: `7f9bbaa5732f56d0c1a2217f9982f2ab67a0a45682a8f31e3406a005e72847c7`

## Sub-national jurisdiction
- **Comunidad Autónoma de Galicia** (autonomous community level; `.state`). Ceded AJD cuota variable (Ley 22/2009 art. 49).

## Operative wording & figures in force for 2026
- **Galicia DLeg 1/2011 art. 15.Uno** (general AJD cuota variable rate — `1.5 %`, 150 bp, 2026):
  «Con carácter general, en las primeras copias de escrituras o actas notariales sujetas a la modalidad de actos
  jurídicos documentados, cuota variable de los documentos notariales, del impuesto sobre transmisiones patrimoniales y
  actos jurídicos documentados, el tipo de gravamen aplicable será del 1,5%.»
- **Galicia DLeg 1/2011 art. 15.Seis** (SGR guarantee rate — `0.1 %`, 10 bp, 2026; territorial restriction struck down
  by STC 20/2026, BOE-A-2026-7122):
  «...el tipo de gravamen aplicable en las primeras copias de escrituras o actas notariales que formalicen la
  constitución, modificación y cancelación de derechos reales de garantía, cuando el sujeto pasivo sea una sociedad de
  garantía recíproca ... será del 0,1%.»
- **Galicia DLeg 1/2011 art. 17.Seis** (2026 — **100 % deduction, cap 1,500 EUR**; **statutory drafting fault**):
  - Paragraph 1 (mortgages & mortgage credits):
    «Se establece una deducción del 100 %, con un límite de 1.500 euros, en la cuota gradual de la modalidad de actos
    jurídicos documentados en el impuesto sobre transmisiones patrimoniales y actos jurídicos documentados, para el
    supuesto de primeras copias de escrituras notariales que documenten la constitución o modificación de préstamos o
    créditos hipotecarios destinados a financiar la adquisición de locales de negocio, beneficiada por la deducción
    señalada en el apartado Siete anterior.»
  - Paragraph 2 (financial leasing — Ley 26/1988 DA 7.ª.1):
    «Esta misma deducción, y con el mismo límite, se aplicará a la constitución o modificación de contratos de
    arrendamiento financiero a que se refiere el apartado 1 de la disposición adicional séptima de la Ley 26/1988, de 29
    de julio, sobre disciplina e intervención de las entidades de crédito, destinados a financiar locales de negocio,
    siempre que se cumplan los requisitos señalados en el apartado Siete anterior referidos a la constitución de la
    empresa o negocio y su mantenimiento, ubicación, plazos y afectación del bien. A estos efectos, para el plazo a que
    se refiere el apartado 2.b), se tomará como referencia la fecha del contrato de arrendamiento financiero.»
  - **Drafting fault**: art. 17.Seis twice cites «el apartado Siete anterior» (and «el apartado 2.b)» thereof). In DLeg
    1/2011 as in force in 2026, art. 17.Siete is *posterior* and governs rural land parcel aggregations/segregations
    («Siete. Deducción aplicable a las agregaciones, agrupaciones y segregaciones para posterior agregación o agrupación
    de fincas que contengan suelo rústico»), with no business-premises rule and no `apartado 2.b)`. The actual preceding
    provision is **art. 17.Cinco** («Cinco. Deducción en las adquisiciones de local de negocios para la constitución de
    una empresa o negocio profesional»).
- **Galicia DLeg 1/2011 art. 17.Cinco** (2026 — intended cross-reference target):
  - 17.Cinco.1: individual (`persona física`), LGT art. 35.4 entity, or any company with `≤ 5` partners/shareholders
    («siempre que el número de socios o partícipes no sea superior a cinco»); first-time registration in the census of
    entrepreneurs, professionals and withholders (RD 1065/2007 art. 3.2.a)); for companies/entities, all partners must
    be natural persons not currently or previously registered in that census; excludes real estate leasing
    («arrendamiento de inmuebles») and entities whose principal activity is wealth management («gestión de un patrimonio
    mobiliario o inmobiliario», LIP art. 4.8.º.Dos.a)).
  - 17.Cinco.2: (a) public deed declaring destination to economic activity; (b) business constitution within 6 months
    before or after acquisition deed (or leasing contract date under art. 17.Seis para 2); (c) principal management
    centre or fiscal domicile in Galicia maintained 3 years; (d) economic activity and investment maintained 3 years.
  - 17.Cinco.4: joint acquisition / co-ownership — deduction apportioned by ownership share (`coOwnershipSharePct`),
    1,500 EUR limit applied jointly.
- **State TRLITPAJD (RDLeg 1/1993) arts. 29, 30.1, 31.2, 45.II** (2026):
  - Art. 30.1: AJD base on mortgage deeds is guaranteed obligation/capital including interest, indemnities, penalties
    (`base`); if not expressly stated, capital plus 3 years' interest (`principal + 3 * annualInterest`).
  - Art. 31.2: cuota variable applies to first copies of notarial deeds of valuable inscribable acts not subject to
    ISD / TPO / OS.
  - Art. 29 para 2 & art. 45.II para 2 (RDL 17/2018): for mortgage loans (`préstamo con garantía hipotecaria`), the
    lender (`prestamista`) is taxpayer and tax benefits do not apply unless expressly provided otherwise (exposed via
    `applyArt45IIExclusion`, default `false`).

## Conditions audit
- Year 2026 scope (`g.year == 2026`): modelled.
- Autonomous Community of Galicia (`region` in Galicia): modelled (input flag, default `"Galicia"`).
- First copy of notarial deed (`firstCopyNotarialDeed`, TRLITPAJD art. 31.2): modelled (input flag, default `true`).
- Operation kind (`operationKind`: `"mortgageLoan"`, `"mortgageCredit"`, `"financialLease"`): modelled (input flag).
- Business premises acquisition (`businessPremisesAcquisition`): modelled (input flag, default `true`).
- Acquisition benefited by art. 17.Cinco (mortgages/credits, `acquisitionBenefitedArt17Cinco`): modelled (input flag, default `true`).
- Number of partners `≤ 5` (`partnersCount`): modelled (input integer, default `1`).
- First-time census registration by natural-person partners (`allPartnersFirstTimeIndividuals`): modelled (input flag, default `true`).
- Exclusion of real estate leasing (`realEstateLeasingActivity`): modelled (input flag, default `false`).
- Exclusion of wealth-management entity (`wealthManagementEntity` or `company.flags` `"entidadPatrimonial"`): modelled.
- Public deed economic-activity declaration (`publicDeedEconomicDeclaration`, art. 17.Cinco.2.a)): modelled (input flag, default `true`).
- 6-month business constitution window (`withinSixMonthsWindow`, art. 17.Cinco.2.b)): modelled (input flag, default `true`).
- Galicia domicile/management centre maintained 3 years (`galiciaDomicileMaintained3Y`, art. 17.Cinco.2.c)): modelled (input flag, default `true`).
- Economic activity & investment maintained 3 years (`activityAndInvestmentMaintained3Y`, art. 17.Cinco.2.d)): modelled (input flag, default `true`).
- Co-ownership joint cap apportionment (`coOwnershipSharePct`, art. 17.Cinco.4): modelled (input integer `0..100`, default `100`).
- Drafting fault toggle (`strictCitation`, default `false`): modelled — `false` reads «apartado Siete anterior» as art. 17.Cinco; `true` applies literal text (art. 17.Siete = rural land aggregation -> 0 EUR deduction).
- State RDL 17/2018 lender-as-taxpayer exclusion (`applyArt45IIExclusion`, default `false`): modelled (input flag).
- Art. 17.Cinco.3 ISD coordination (arts. 7.Ocho / 8.Ocho base reduction): not modelled (inter vivos acquisition/financing only; separate ISD event).

## Input keys (on `company.galiciaAjdFinancing` or top-level `galiciaAjdFinancing` JSON object; silent when absent)
- `base` (Int, EUR): AJD cuota variable taxable base under TRLITPAJD art. 30.1 (total guaranteed mortgage liability
  `responsabilidad hipotecaria` or declared financial-leasing amount). If omitted or `≤ 0`, falls back to
  `principal + 3 * max annualInterest 0` when `principal > 0`.
- `principal` (Int, optional), `annualInterest` (Int, optional): TRLITPAJD art. 30.1 fallback base.
- `region` (String, default `"Galicia"`): accepts `"Galicia"`, `"GA"`, `"galicia"`, `"ga"`.
- `operationKind` (String, default `"mortgageLoan"`): `"mortgageLoan"`, `"mortgageCredit"`, `"financialLease"`, or `"other"`.
- `sgrTaxpayer` (Bool, default `false`): Galicia DLeg 1/2011 art. 15.Seis `0.1 %` rate when taxpayer is an SGR.
- `strictCitation` (Bool, default `false`): when `false`, purposive reading maps «apartado Siete anterior» to art.
  17.Cinco (100 % deduction up to 1,500 EUR); when `true`, literal cross-reference to art. 17.Siete yields 0 EUR.
- `firstCopyNotarialDeed` (Bool, default `true`)
- `businessPremisesAcquisition` (Bool, default `true`)
- `acquisitionBenefitedArt17Cinco` (Bool, default `true`)
- `partnersCount` (Int, default `1`)
- `allPartnersFirstTimeIndividuals` (Bool, default `true`)
- `realEstateLeasingActivity` (Bool, default `false`)
- `wealthManagementEntity` (Bool, default `false`)
- `publicDeedEconomicDeclaration` (Bool, default `true`)
- `withinSixMonthsWindow` (Bool, default `true`)
- `galiciaDomicileMaintained3Y` (Bool, default `true`)
- `activityAndInvestmentMaintained3Y` (Bool, default `true`)
- `coOwnershipSharePct` (Int, default `100`, clamped to `0..100`)
- `applyArt45IIExclusion` (Bool, default `false`)
-/

namespace EsGlobal.Y2026.Req62GaliciaAjd
open TaxKernel TaxKernel.Global Lean

/-- Galicia DLeg 1/2011 art. 15.Uno general AJD cuota variable rate: 1.5 % (150 bp of 10,000). -/
def rateGeneralBp : Int := 150

/-- Galicia DLeg 1/2011 art. 15.Seis SGR guarantee AJD cuota variable rate: 0.1 % (10 bp of 10,000). -/
def rateSgrBp : Int := 10

/-- Galicia DLeg 1/2011 art. 17.Seis deduction rate: 100 % of AJD cuota variable. -/
def deductionPct : Int := 100

/-- Galicia DLeg 1/2011 art. 17.Seis maximum deduction cap: 1,500 EUR. -/
def maxDeductionCap : Int := 1500

/-- Galicia DLeg 1/2011 art. 17.Cinco.1 maximum number of partners/shareholders: 5. -/
def maxPartners : Int := 5

/-- The financing operation (L057, reviewer D4 2026-12-12: was a String compared with literals; a value outside the list
is `other`, outside the deduction's scope as before, its text kept for the statute line). -/
inductive OperationKind where
  | mortgageLoan | mortgageCredit | financialLease | other (text : String)
  deriving Repr, BEq, Inhabited

def OperationKind.ofString : String → OperationKind
  | "mortgageLoan" => .mortgageLoan | "mortgageCredit" => .mortgageCredit | "financialLease" => .financialLease
  | s => .other s

def OperationKind.name : OperationKind → String
  | .mortgageLoan => "mortgageLoan" | .mortgageCredit => "mortgageCredit" | .financialLease => "financialLease"
  | .other s => s

instance : ToString OperationKind := ⟨OperationKind.name⟩

structure Config where
  base : Int
  region : String
  operationKind : OperationKind
  sgrTaxpayer : Bool
  strictCitation : Bool
  firstCopyNotarialDeed : Bool
  businessPremisesAcquisition : Bool
  acquisitionBenefitedArt17Cinco : Bool
  partnersCount : Int
  allPartnersFirstTimeIndividuals : Bool
  realEstateLeasingActivity : Bool
  wealthManagementEntity : Bool
  publicDeedEconomicDeclaration : Bool
  withinSixMonthsWindow : Bool
  galiciaDomicileMaintained3Y : Bool
  activityAndInvestmentMaintained3Y : Bool
  coOwnershipSharePct : Int
  applyArt45IIExclusion : Bool
  deriving Repr, BEq

private def intField (j : Json) (k : String) (d : Int) : Int :=
  match j.getObjValAs? Int k with
  | .ok v => v
  | .error _ =>
    match j.getObjValAs? Float k with
    | .ok f => Int.ofNat (Float.toUInt64 f).toNat
    | .error _ => d

private def boolField (j : Json) (k : String) (d : Bool) : Bool :=
  match j.getObjValAs? Bool k with
  | .ok v => v
  | .error _ => d

private def strField (j : Json) (k : String) (d : String) : String :=
  match j.getObjValAs? String k with
  | .ok v => v
  | .error _ => d

private def companyJson (g : CanonGlobal) : Json :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok j => j
  | .error _ => Json.null

private def configJson? (g : CanonGlobal) : Option Json :=
  let fromCompany : Option Json :=
    if g.entity != .company then none
    else match (companyJson g).getObjVal? TaxKernel.K.«galiciaAjdFinancing».name with
      | .ok j => if j.isNull then none else some j
      | .error _ => none
  match fromCompany with
  | some j => some j
  | none =>
    match g.raw.getObjVal? TaxKernel.K.«galiciaAjdFinancing».name with
    | .ok j => if j.isNull then none else some j
    | .error _ => none

def isGaliciaRegion (r : String) : Bool :=
  ["Galicia", "GA", "galicia", "ga"].contains r


def isFinancingOp (op : OperationKind) : Bool :=
  match op with | .other _ => false | _ => true

def parseConfig? (g : CanonGlobal) : Option Config :=
  if g.year != 2026 then none else
  match configJson? g with
  | none => none
  | some cfg =>
    let rawBase := intField cfg TaxKernel.K.«base».name 0
    let principal := intField cfg TaxKernel.K.«principal».name 0
    let annInt := max (intField cfg TaxKernel.K.«annualInterest».name 0) 0
    -- TRLITPAJD art. 30.1: guaranteed amount, or capital + 3 years' interest if not expressly stated.
    let base := if rawBase > 0 then rawBase else if principal > 0 then principal + 3 * annInt else 0
    let patrimonial :=
      (g.entity == .company && g.company.flags.contains "entidadPatrimonial") ||
      boolField cfg TaxKernel.K.«wealthManagementEntity».name false
    let share := min 100 (max 0 (intField cfg TaxKernel.K.«coOwnershipSharePct».name 100))
    some
      { base := base
        region := strField cfg TaxKernel.K.«region».name "Galicia"
        operationKind := OperationKind.ofString (strField cfg TaxKernel.K.«operationKind».name "mortgageLoan")
        sgrTaxpayer := boolField cfg TaxKernel.K.«sgrTaxpayer».name false
        strictCitation := boolField cfg TaxKernel.K.«strictCitation».name false
        firstCopyNotarialDeed := boolField cfg TaxKernel.K.«firstCopyNotarialDeed».name true
        businessPremisesAcquisition := boolField cfg TaxKernel.K.«businessPremisesAcquisition».name true
        acquisitionBenefitedArt17Cinco := boolField cfg TaxKernel.K.«acquisitionBenefitedArt17Cinco».name true
        partnersCount := intField cfg TaxKernel.K.«partnersCount».name 1
        allPartnersFirstTimeIndividuals := boolField cfg TaxKernel.K.«allPartnersFirstTimeIndividuals».name true
        realEstateLeasingActivity := boolField cfg TaxKernel.K.«realEstateLeasingActivity».name false
        wealthManagementEntity := patrimonial
        publicDeedEconomicDeclaration := boolField cfg TaxKernel.K.«publicDeedEconomicDeclaration».name true
        withinSixMonthsWindow := boolField cfg TaxKernel.K.«withinSixMonthsWindow».name true
        galiciaDomicileMaintained3Y := boolField cfg TaxKernel.K.«galiciaDomicileMaintained3Y».name true
        activityAndInvestmentMaintained3Y := boolField cfg TaxKernel.K.«activityAndInvestmentMaintained3Y».name true
        coOwnershipSharePct := share
        applyArt45IIExclusion := boolField cfg TaxKernel.K.«applyArt45IIExclusion».name false }

/-- Applicable Galicia AJD cuota variable rate in basis points (art. 15.Uno = 150 bp; art. 15.Seis SGR = 10 bp). -/
def ajdRateBp (c : Config) : Int :=
  if c.sgrTaxpayer then rateSgrBp else rateGeneralBp

/-- Gross AJD cuota variable in Galicia (EUR, rounded down to whole euros).
Returns 0 if not a first copy of a notarial deed (TRLITPAJD art. 31.2) or base ≤ 0. -/
def grossAjd (c : Config) (b : Int) : Int :=
  if !c.firstCopyNotarialDeed || b ≤ 0 then 0
  else divR .down (b * ajdRateBp c) BP

/-- Effective statutory deduction cap after art. 17.Cinco.4 co-ownership apportionment (EUR). -/
def effectiveCap (c : Config) : Int :=
  divR .down (maxDeductionCap * c.coOwnershipSharePct) 100

/-- Whether all substantive conditions of Galicia DLeg 1/2011 art. 17.Seis and art. 17.Cinco are satisfied
(excluding the art. 17.Seis literal cross-reference drafting fault). -/
def meetsSubstantiveConditions (c : Config) : Bool :=
  isGaliciaRegion c.region &&
  c.firstCopyNotarialDeed &&
  isFinancingOp c.operationKind &&
  c.businessPremisesAcquisition &&
  (c.operationKind == .financialLease || c.acquisitionBenefitedArt17Cinco) &&
  c.partnersCount ≥ 1 && c.partnersCount ≤ maxPartners &&
  c.allPartnersFirstTimeIndividuals &&
  !c.realEstateLeasingActivity &&
  !c.wealthManagementEntity &&
  c.publicDeedEconomicDeclaration &&
  c.withinSixMonthsWindow &&
  c.galiciaDomicileMaintained3Y &&
  c.activityAndInvestmentMaintained3Y &&
  !(c.applyArt45IIExclusion && c.operationKind == .mortgageLoan)

/-- Galicia DLeg 1/2011 art. 17.Seis AJD deduction (EUR): 100 % of gross cuota variable, capped at `effectiveCap`
(1,500 EUR at 100 % ownership). Returns 0 when substantive conditions fail or when `strictCitation = true`
(literal text cites «apartado Siete anterior», i.e. rural land parcel aggregation, rather than art. 17.Cinco). -/
def deductionAmount (c : Config) (gross : Int) : Int :=
  if gross ≤ 0 || !meetsSubstantiveConditions c || c.strictCitation then 0
  else
    let full := divR .down (gross * deductionPct) 100
    min full (effectiveCap c)

def statuteNote (c : Config) (gross ded : Int) : String :=
  let rateTxt := if c.sgrTaxpayer then "0,1 % (art. 15.Seis SGR, STC 20/2026)" else "1,5 % (art. 15.Uno)"
  if !c.firstCopyNotarialDeed then
    "TRLITPAJD art. 31.2: not a first copy of a notarial deed — AJD cuota variable 0 EUR"
  else if !isFinancingOp c.operationKind then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Seis: operationKind={c.operationKind} outside mortgage loan/credit or financial leasing scope (deduction 0 EUR)"
  else if !c.businessPremisesAcquisition then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Seis: financing not destined for acquisition of business premises (deduction 0 EUR)"
  else if c.operationKind != .financialLease && !c.acquisitionBenefitedArt17Cinco then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Seis para 1: underlying premises acquisition not benefited by art. 17.Cinco deduction (deduction 0 EUR)"
  else if c.partnersCount < 1 || c.partnersCount > maxPartners then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Cinco.1: partnersCount={c.partnersCount} outside 1..5 limit (deduction 0 EUR)"
  else if !c.allPartnersFirstTimeIndividuals then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Cinco.1: partners/taxpayer not first-time natural persons in RD 1065/2007 census (deduction 0 EUR)"
  else if c.realEstateLeasingActivity then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Cinco.1: real estate leasing activity expressly excluded (deduction 0 EUR)"
  else if c.wealthManagementEntity then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Cinco.1 / LIP art. 4.8.º.Dos.a): wealth-management entity excluded (deduction 0 EUR)"
  else if !c.publicDeedEconomicDeclaration || !c.withinSixMonthsWindow || !c.galiciaDomicileMaintained3Y || !c.activityAndInvestmentMaintained3Y then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Cinco.2: public deed declaration, 6-month constitution window, or 3-year Galicia domicile/activity maintenance not met (deduction 0 EUR)"
  else if c.applyArt45IIExclusion && c.operationKind == .mortgageLoan then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & State TRLITPAJD art. 29 para 2 / art. 45.II para 2 (RDL 17/2018): lender-taxpayer mortgage loan benefit excluded (deduction 0 EUR)"
  else if c.strictCitation then
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}) & art. 17.Seis (strictCitation=true): literal text cites «apartado Siete anterior» (art. 17.Siete regulates rural land aggregation, not business premises; intended ref. is art. 17.Cinco) — deduction 0 EUR, gross={gross} EUR"
  else
    s!"Galicia DLeg 1/2011 art. 15 ({rateTxt}), art. 17.Seis (100 % AJD deduction, cap {effectiveCap c} EUR; statutory ref. «apartado Siete anterior» mapped to art. 17.Cinco) & TRLITPAJD art. 30.1: op={c.operationKind}, gross={gross} EUR, deduction={ded} EUR, due={gross - ded} EUR"

set_option linter.unusedVariables false in
def charges (args : List String) (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match parseConfig? g with
  | none => []
  | some c =>
    if c.base ≤ 0 || !isGaliciaRegion c.region then [] else
    let gross := grossAjd c c.base
    let ded := deductionAmount c gross
    [charge .transactions
      "AJD (Galicia): financiación de local de negocio para constitución de empresa (DLeg 1/2011 art. 17.Seis)"
      c.base id (fun b => grossAjd c b)
      (credit := ded) (refundable := false) (event := "deed") (level := .state) (bearer := .entity)
      (statute := statuteNote c gross ded)]

def family : Family :=
  { name := "4400 AJD Galicia business-premises financing deduction (DLeg 1/2011 art. 17.Seis, 2026)",
    covers := [],
    run := charges }

def unsupported (g : CanonGlobal) : List String :=
  match parseConfig? g with
  | none => []
  | some c =>
    if !isGaliciaRegion c.region then
      [s!"4400 Galicia DLeg 1/2011 art. 17.Seis: region={c.region} is outside Comunidad Autónoma de Galicia; Galicia AJD rule not applied"]
    else if c.strictCitation && meetsSubstantiveConditions c && c.base > 0 then
      ["4400 Galicia DLeg 1/2011 art. 17.Seis (strictCitation=true): drafting fault — provision cites «apartado Siete anterior» (rural land aggregation) instead of art. 17.Cinco (business premises); literal reading yields 0 EUR deduction (up to 1,500 EUR lost)"]
    else []

/-! ## Verification guards (2026 statutory boundary tests) -/

private def sampleConfig (base : Int) (op : String := "mortgageLoan") (strict : Bool := false) : Config :=
  { base := base
    region := "Galicia"
    operationKind := OperationKind.ofString op
    sgrTaxpayer := false
    strictCitation := strict
    firstCopyNotarialDeed := true
    businessPremisesAcquisition := true
    acquisitionBenefitedArt17Cinco := true
    partnersCount := 2
    allPartnersFirstTimeIndividuals := true
    realEstateLeasingActivity := false
    wealthManagementEntity := false
    publicDeedEconomicDeclaration := true
    withinSixMonthsWindow := true
    galiciaDomicileMaintained3Y := true
    activityAndInvestmentMaintained3Y := true
    coOwnershipSharePct := 100
    applyArt45IIExclusion := false }

-- 1. Below cap: 80,000 EUR mortgage -> 1.5 % = 1,200 EUR gross, 100 % deduction = 1,200 EUR, due = 0 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossAjd (sampleConfig 80000) 80000 == 1200
#guard deductionAmount (sampleConfig 80000) 1200 == 1200

-- 2. Exact cap boundary: 100,000 EUR mortgage -> 1.5 % = 1,500 EUR gross, deduction = 1,500 EUR, due = 0 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossAjd (sampleConfig 100000) 100000 == 1500
#guard deductionAmount (sampleConfig 100000) 1500 == 1500

-- 3. Above cap: 150,000 EUR mortgage -> 1.5 % = 2,250 EUR gross, deduction capped at 1,500 EUR, due = 750 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossAjd (sampleConfig 150000) 150000 == 2250
#guard deductionAmount (sampleConfig 150000) 2250 == 1500

-- 4. Drafting fault (`strictCitation = true`): literal citation of «apartado Siete anterior» -> 0 EUR deduction (full 1,500 EUR loss)
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deductionAmount (sampleConfig 150000 "mortgageLoan" true) 2250 == 0
#guard deductionAmount (sampleConfig 100000 "mortgageLoan" true) 1500 == 0

-- 5. Financial leasing (art. 17.Seis para 2): does not depend on separate acquisitionBenefitedArt17Cinco flag
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deductionAmount { sampleConfig 120000 "financialLease" with acquisitionBenefitedArt17Cinco := false } 1800 == 1500

-- 6. Mortgage credit without art. 17.Cinco acquisition deduction -> 0 EUR deduction
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deductionAmount { sampleConfig 120000 "mortgageCredit" with acquisitionBenefitedArt17Cinco := false } 1800 == 0

-- 7. SGR rate (art. 15.Seis, 0.1 %): 200,000 EUR -> gross 200 EUR, 100 % deduction = 200 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard grossAjd { sampleConfig 200000 with sgrTaxpayer := true } 200000 == 200
#guard deductionAmount { sampleConfig 200000 with sgrTaxpayer := true } 200 == 200

-- 8. Co-ownership cap split (art. 17.Cinco.4): 50 % share -> cap 750 EUR
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard effectiveCap { sampleConfig 150000 with coOwnershipSharePct := 50 } == 750
#guard deductionAmount { sampleConfig 150000 with coOwnershipSharePct := 50 } 2250 == 750

-- 9. Partner count boundary (art. 17.Cinco.1): 5 partners allowed, 6 partners disallowed
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deductionAmount { sampleConfig 100000 with partnersCount := 5 } 1500 == 1500
#guard deductionAmount { sampleConfig 100000 with partnersCount := 6 } 1500 == 0

-- 10. Statutory exclusions: prior census registration, real estate leasing, wealth-management entity, 6-month / 3-year rules
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deductionAmount { sampleConfig 100000 with allPartnersFirstTimeIndividuals := false } 1500 == 0
#guard deductionAmount { sampleConfig 100000 with realEstateLeasingActivity := true } 1500 == 0
#guard deductionAmount { sampleConfig 100000 with wealthManagementEntity := true } 1500 == 0
#guard deductionAmount { sampleConfig 100000 with withinSixMonthsWindow := false } 1500 == 0
#guard deductionAmount { sampleConfig 100000 with galiciaDomicileMaintained3Y := false } 1500 == 0
#guard deductionAmount { sampleConfig 100000 with activityAndInvestmentMaintained3Y := false } 1500 == 0

-- 11. State TRLITPAJD art. 45.II para 2 optional toggle: blocks mortgageLoan, leaves mortgageCredit & financialLease eligible
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard deductionAmount { sampleConfig 100000 "mortgageLoan" with applyArt45IIExclusion := true } 1500 == 0
#guard deductionAmount { sampleConfig 100000 "mortgageCredit" with applyArt45IIExclusion := true } 1500 == 1500
#guard deductionAmount { sampleConfig 100000 "financialLease" with applyArt45IIExclusion := true } 1500 == 1500

-- 12. Non-Galicia region: out of scope
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard !meetsSubstantiveConditions { sampleConfig 100000 with region := "Madrid" }

-- provenance: property (art. 17.Cinco.4 apportions by ownership share, a percentage: a stated share above 100 is read as 100, a negative one as 0, absent as 100)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":100000,\"profit\":10000,\"galiciaAjdFinancing\":{\"base\":100000,\"coOwnershipSharePct\":150}}}" with | .ok j => (match parseGlobal j with | .ok g => (parseConfig? g).map (·.coOwnershipSharePct) | .error _ => none) | .error _ => none) == some 100 && (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":100000,\"profit\":10000,\"galiciaAjdFinancing\":{\"base\":100000,\"coOwnershipSharePct\":-5}}}" with | .ok j => (match parseGlobal j with | .ok g => (parseConfig? g).map (·.coOwnershipSharePct) | .error _ => none) | .error _ => none) == some 0 && (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":100000,\"profit\":10000,\"galiciaAjdFinancing\":{\"base\":100000,\"coOwnershipSharePct\":37}}}" with | .ok j => (match parseGlobal j with | .ok g => (parseConfig? g).map (·.coOwnershipSharePct) | .error _ => none) | .error _ => none) == some 37 && (match Lean.Json.parse "{\"id\":\"t\",\"year\":2026,\"entity\":\"company\",\"company\":{\"turnover\":100000,\"profit\":10000,\"galiciaAjdFinancing\":{\"base\":100000}}}" with | .ok j => (match parseGlobal j with | .ok g => (parseConfig? g).map (·.coOwnershipSharePct) | .error _ => none) | .error _ => none) == some 100

end EsGlobal.Y2026.Req62GaliciaAjd
