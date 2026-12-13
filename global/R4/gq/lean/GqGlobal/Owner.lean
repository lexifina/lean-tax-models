import GqGlobal.Sub
import GqGlobal.Place
import GqGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# GQ owner corrections, 2025 and 2026

Ley 1/2024 (19 November 2024), BOE print held at
world/B08-central-africa-fr/gq/law/rescue3/; official copy, secondary host:
https://jonesandsacristan.es/assets/uploads/leytributaria.pdf
SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27.
Art. 248: "El Impuesto sobre Sucesiones y Donaciones, es un tributo ... que grava
los incrementos patrimoniales obtenidos a título lucrativo por personas físicas".
Nil historical revenue is not a statutory exemption. The rate and exemption
conditions remain unmodelled; neither year declares this tax not levied.

INSESO BOE compilation, retrieved 26 November 2026 from the institution:
https://www.inseso.org/descargas/normativas/seguridad-social
SHA256 7fa7d3a9b020fb0a43187b14acb4a27c56f5e4e4f80ab28476f594d19a5cd82f.
Decreto 13/1985 arts. 1-2: "26% sobre los Salarios"; "Aportación De la Empresa"
19,5 + 2,0 = 21,5; "Aportación del Asegurado" 4,5.
Reglamento 100/1990 art. 88: "carácter periódico y fijo" and "sin que pueda ser
inferior al mínimo legal que corresponda en cada caso". This citation replaces
the older secondary citation; it does not change the payroll calculation.
The current-year minimum and special coverage cases remain unread/unmodelled.
-/

namespace GqGlobal.Owner
open TaxKernel TaxKernel.Global

def insesoSource : String :=
  "INSESO official BOE compilation, https://www.inseso.org/descargas/normativas/seguridad-social (retrieved 2026-11-26; SHA256 7fa7d3a9b020fb0a43187b14acb4a27c56f5e4e4f80ab28476f594d19a5cd82f): Decreto 13/1985 arts. 1-2, employer 19,5 + 2,0 = 21,5%; Reglamento 100/1990 arts. 88-90, fixed periodic earnings with a legal minimum; current-year minimum and special coverage not modelled; fixed employer rate carried on both 2025 and 2026 keys"

/-- Ley 1/2024 art. 233(2): "Entre residentes: 5%"; "Entre residentes y no
residentes y entre no residentes: 10%". Ordinary taxable property acquisitions
on the canonical purchases list. Existing nonResident means any party is not
resident for this tariff; missing/false retains the ordinary resident rate.
Both 2025 and 2026 use this fixed provision; 2026 amendments remain unverified.
Cadastral valuation, exemptions and the art. 233(3) private-deed increment are
not inferred by this residence-rate correction. -/
def itpCharges (g : CanonGlobal) : List Charge :=
  (g.purchases.zipIdx.filter (fun (p, _) => [AssetKind.home, .realEstate, .land].contains p.kind)).map fun (p, i) =>
    charge .transactions "Impuesto sobre Transmisiones Patrimoniales (inmuebles)"
      (max p.price p.assessed) id
      (fun y => divR .down ((if p.nonResident then 1000 else 500) * pos y) BP)
      (event := s!"purchase {i + 1}")
      (statute := "Ley 1/2024 (19 November 2024), art. 233(2)(a)-(b): taxable ordinary property transfer, 5% between residents and 10% if either party is nonresident; held BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; existing declared/assessed base approximation; cadastral valuation, exemptions and private-deed increase not modelled; fixed rule carried on 2025 and 2026, 2026 amendments unverified")

def itpNote : String :=
  "Ley 1/2024 art. 233(2): ordinary taxable property purchases, 5% between residents and 10% if purchases.nonResident states either party is nonresident; cadastral valuation (art. 232(2)), exemptions (art. 231) and private-deed 20% rate increase (art. 233(3)) not modelled"

/-- Article 110(1) business-profit inclusion is an exception on this record. -/
def rentInBusiness (g : CanonGlobal) (i : Nat) : Bool :=
  match (TaxKernel.K.«incomes».arr g.raw)[i]? with
  | none => false
  | some r => TaxKernel.K.«includedInBusinessProfit».bool r

/-- Articles 114(1), 115(1), 117(1): domestic ordinary net rent records are
additive to the canonical net-rent aggregate. Foreign records require their
own nexus/treaty-credit treatment and are listed without a charge here. -/
def foldRentRecords (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let rent := sumInts ((g.incomes.zipIdx.filter (fun (r, i) =>
    r.kind == .rent && !r.foreign && !(rentInBusiness g i))).map (fun (r, _) => r.amount))
  if rent == 0 then c else
    { c with rentalIncome := c.rentalIncome + rent, raw := c.raw.setObjVal! TaxKernel.K.«rentalIncome».name (Lean.toJson (c.rentalIncome + rent)) }

def rentNotes (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  (if g.incomes.any (fun r => r.kind == .rent && r.foreign) then
    ["1100 foreign rental income: IRCI territorial nexus and treaty-credit conditions (Ley 1/2024 arts. 114, 115(2)) not modelled; foreign rent records are not priced"] else []) ++
  (if g.incomes.zipIdx.any (fun (r, i) => r.kind == .rent && rentInBusiness g i) then
    ["rental records included in taxable business profits (Ley 1/2024 art. 110): excluded from separate IRCI; business-profit treatment remains with the applicable regime"] else [])

/-- Ley 1/2024 art. 210(5): "valor catastral ... veinticinco Millones
(25.000.000)" and "la suma de todas sus propiedades no exceda el monto indicado".
The existing assets list supplies the owner's complete property inventory and
assessed supplies cadastral value. A market value does not establish eligibility.
This fixed provision is used for 2025 and carried on 2026; amendments unverified. -/
def ibiOwner (g : CanonGlobal) (a : Asset) : Nat :=
  if g.entity == .company then 0 else a.person

def ibiOwnerKnown (g : CanonGlobal) (a : Asset) : Bool :=
  g.entity == .company || a.person < max 1 g.household.adults.length

def ibiProperties (g : CanonGlobal) (owner : Nat) : List Asset :=
  g.assets.filter (fun a => a.kind.isRealEstate && ibiOwner g a == owner)

def ibiCadastralKnown (g : CanonGlobal) (owner : Nat) : Bool :=
  (ibiProperties g owner).all (fun a => a.assessed >= 0)

def ibiCadastralTotal (g : CanonGlobal) (owner : Nat) : Int :=
  sumInts ((ibiProperties g owner).map (fun a => pos a.assessed))

/-- Ordinary urban Malabo/Bata treatment requires a declared locality. Other
localities need art. 211's provincial/district/urban-district classification. -/
def ibiPlaceKnown (a : Asset) : Bool :=
  GqGlobal.GqPlace.ofText a.region == GqGlobal.GqPlace.malabo || GqGlobal.GqPlace.ofText a.region == GqGlobal.GqPlace.bata

/-- Article 213(1): "30% de la suma de los valores del terreno y de la
construcción"; art. 214(1): "0,05% sobre la base liquidable". The inherited
one-step fraction is 15/100000 of the supplied statutory property valuation. -/
def ibiSource : String :=
  "Ley 1/2024 (19 November 2024), arts. 210(5), 213(1), 214(1): ordinary private urban property in Malabo/Bata; owner cadastral portfolio at most 25,000,000 XAF exempt, otherwise existing 0.05% of 30% valuation; assets.assessed supplies cadastral/statutory value, property list complete per owner; other exemptions and valuation evidence not modelled; held BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed provision carried on both 2025/2026, 2026 amendments unverified"

def ibiCharges (g : CanonGlobal) : List Charge :=
  (g.assets.zipIdx.filter (fun (a, _) => a.kind.isRealEstate)).filterMap fun (a, i) =>
    let owner := ibiOwner g a
    if !(ibiOwnerKnown g a) || !(ibiCadastralKnown g owner) then none else
    let exempt := ibiCadastralTotal g owner <= 25000000
    if !exempt && !(ibiPlaceKnown a) then none else
    some (charge .propertyRecurrent
      "Impuesto sobre Bienes Inmuebles, urban property (0,05 % of 30 % of land and building value)"
      a.assessed (fun v => if exempt then 0 else v)
      (fun v => divR .down (15 * pos v) 100000)
      (event := s!"asset {i + 1}") (level := .local)
      (statute := ibiSource ++ (if exempt then "; art. 210(5): owner portfolio exempt" else "; owner portfolio above exemption limit")))

def ibiNotes (g : CanonGlobal) : List String :=
  (g.assets.zipIdx.filter (fun (a, _) => a.kind.isRealEstate)).flatMap fun (a, i) =>
    let owner := ibiOwner g a
    if !(ibiOwnerKnown g a) then
      [s!"4100 IBI on asset {i + 1}: owner attribution not modelled; person is outside this household"]
    else if !(ibiCadastralKnown g owner) then
      [s!"4100 IBI on asset {i + 1}: cadastral values for the owner's property inventory are missing (Ley 1/2024 art. 210(5)); not modelled; market value does not determine exemption"]
    else if ibiCadastralTotal g owner > 25000000 && !(ibiPlaceKnown a) then
      [s!"4100 IBI on asset {i + 1}: locality {a.region} is missing or not modelled; art. 211 provincial/district/urban-district classification required"]
    else []

/-- Ley 1/2024 arts. 179(1), 184(1)-(2), 201(1)-(2): "patrimonio neto de
las personas físicas"; "titularidad jurídica"; communal assets "por mitad a
cada uno ... salvo que se justifique otra cuota"; "mínimo exento ... Trescientos
Millones (300.000.000)". Existing assets.person supplies the individual legal
owner; entries for joint property must supply each legal share and its debt.
This correction preserves the existing valuation/tariff, with a separate
allowance and scale for each owner. Fixed 2025 rule carried on 2026, unverified. -/
def wealthOwnerKnown (g : CanonGlobal) : Bool :=
  g.assets.all (fun a => a.person < max 1 g.household.adults.length)

/-- Ley 1/2024 art. 187(1): "Por el mayor valor" of cadastral,
administrative/market and acquisition values. Retains the greatest known
market/supplied statutory value; acquisition evidence may be embedded in the
supplied statutory value, but is not separately computed.
Art. 188(1): own deposits "se valorarán por el saldo ... en la fecha del devengo".
For accounts the supplied assessed value already represents that statutory
balance. Other classes retain their supplied statutory valuation. -/
def wealthKnownValue (a : Asset) : Asset :=
  if a.kind.isRealEstate then { a with assessed := max a.assessed a.value }
  else a

def wealthOwnerCharges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !(wealthOwnerKnown g) then [] else
  (List.range (max 1 g.household.adults.length)).flatMap fun i =>
    (GqGlobal.patrimonio.run [] { g with assets := (g.assets.filter (fun a => a.person == i)).map wealthKnownValue } []).map fun c =>
      { c with event := s!"adult {i + 1}", statute := c.statute ++ "; Ley 1/2024 (19 November 2024), arts. 179, 184, 201-202: individual legal owner from assets.person, minimum 300,000,000 XAF per person, separate existing marginal tariff; joint interests require declared legal shares; arts. 187(1), 188(1): property at greatest known market/supplied statutory value, own deposits retain supplied statutory balance (art. 188) or existing market-value proxy; property acquisition consideration not separately modelled unless embodied in supplied statutory value; other valuation/debt/exemptions/foreign nexus/credits not modelled; held BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 rule carried on 2026, amendments unverified" }

def wealthOwnerNotes (g : CanonGlobal) : List String :=
  if g.entity != .company && !(wealthOwnerKnown g) then
    ["4200 wealth: legal owner attribution is outside this household; entire portfolio not modelled (Ley 1/2024 art. 184); no allowance inferred"]
  else if g.entity != .company && g.assets.any (fun a => a.kind.isRealEstate) then
    ["4200 wealth property valuation (Ley 1/2024 art. 187(1)): greatest known market/supplied statutory value used; acquisition consideration not separately modelled unless included in supplied statutory value; complete administrative valuation not computed"]
  else []

/-- Forward the existing raw disposal facts to the household PIT component.
Top-level records take precedence; a 1.x household retains its own records.
No new confirmation input is required for an ordinary complete sale. -/
def foldPropertySales (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let records := TaxKernel.K.«disposals».arr g.raw
  if records.isEmpty then c else
    { c with raw := c.raw.setObjVal! TaxKernel.K.«disposals».name (.arr records) }

def isdSourceNote : String :=
  "4300 Impuesto sobre Sucesiones y Donaciones: not modelled; Ley 1/2024 art. 256(1)(a)-(d) rates read as 0.5% in held BOE page 167 (PDF page 168); unresolved national nexus, recipient relationship/legitimacy, whole inheritance share, debts/exemptions, repeat transfers and gift aggregation/cross-reference conditions (arts. 248-255); fixed 2025 source, 2026 amendments unverified; https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27"

/-- Ordinary additional domestic pension income (arts. 123/128) belongs
to the named adult. Foreign/invalid amounts and attribution are uncomputed.
The exemption amount is actual qualifying public GQ social-security receipt
already inside this record, not another payment or a general eligibility flag. -/
def pensionRecordsOf (g : CanonGlobal) (person : Nat) : List (Income × Nat) :=
  g.incomes.zipIdx.filter (fun (r, _) =>
    r.kind == .pension && r.person == person && !r.foreign && r.amount >= 0)

def pensionRecordExempt (g : CanonGlobal) (r : Income) (i : Nat) : Int :=
  match (TaxKernel.K.«incomes».arr g.raw)[i]? with
  | none => 0
  | some j => min (pos r.amount) (pos (TaxKernel.K.«gqStateSocialSecurityPensionAmount».int j))

def foldPensionRecords (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  if !(g.incomes.any (fun r => r.kind == .pension && !r.foreign &&
      r.person < c.adults.length && r.amount > 0)) then c else
  let data := c.adults.zipIdx.map fun (a, i) =>
    let records := pensionRecordsOf g i
    let extra := sumInts (records.map (fun (record : Income × Nat) => record.1.amount))
    let rawAdult := match (TaxKernel.K.«adults».arr c.raw)[i]? with
      | some (.obj j) => Lean.Json.obj j
      | _ => Lean.Json.mkObj [("age", Lean.toJson a.age), ("wages", Lean.toJson a.wages),
          ("selfEmployment", Lean.toJson a.selfEmployment), ("pension", Lean.toJson a.pension)]
    -- Clamp the original aggregate claim before adding new ordinary records.
    let originalExempt := min (pos a.pension)
      (pos (TaxKernel.K.«gqStateSocialSecurityPensionAmount».int rawAdult))
    let exempt := originalExempt + sumInts (records.map (fun (r, n) => pensionRecordExempt g r n))
    let adult := { a with pension := a.pension + extra }
    let updated := (rawAdult.setObjVal! TaxKernel.K.«pension».name (Lean.toJson adult.pension)).setObjVal!
      TaxKernel.K.«gqStateSocialSecurityPensionAmount».name (Lean.toJson exempt)
    (adult, updated)
  let raw := match c.raw with | .obj _ => c.raw | _ => Lean.Json.mkObj []
  { c with
    adults := data.map (fun x => x.1),
    raw := raw.setObjVal! TaxKernel.K.«adults».name (.arr ((data.map (fun x => x.2)).toArray)) }

def pensionRecordNotes (g : CanonGlobal) : List String :=
  if g.companyOnly then [] else
  (g.incomes.zipIdx.filter (fun (r, _) => r.kind == .pension && r.amount != 0)).flatMap fun (r, i) =>
    if r.person >= g.household.adults.length then
      [s!"1100 pension record {i + 1}: recipient outside household; not modelled"]
    else if r.amount < 0 then
      [s!"1100 pension record {i + 1}: negative receipt/correction not classified under ISS; not modelled"]
    else if r.foreign then
      [s!"1100 pension record {i + 1}: foreign pension nexus and convention-dependent credit (arts. 126, 128(4)); not modelled"]
    else []

/-- Ley 1/2024 art. 105(1)(b): "15% sobre las rentas percibidas por las
personas físicas y jurídicas no residentes". Replaces a preamble-only citation
for the existing declared nonresident dividend/interest payment calculation;
no rate, base, recipient, exemption or treaty treatment changes. Fixed 2025
provision carried on 2026; complete 2026 amendments remain unverified. -/
def nonresidentCapitalSource : String :=
  "Ley 1/2024 (19 November 2024), art. 105(1)(b): 15% sobre las rentas percibidas por las personas físicas y jurídicas no residentes; existing declared nonresident capital payments, GQ payer/source nexus under art. 103(1); exemptions, treaty relief and payment procedure not resolved by this citation correction; held official BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 provision carried on 2026, amendments unverified"

/-- Preserve the MF-folded capital amounts and the parsed record facts needed
by arts. 103-105. This route replaces any raw internal metadata; company-only
entities retain their existing corporate computation. -/
def capitalRecordFacts (g : CanonGlobal) (c : HouseholdLine) : HouseholdLine :=
  let records := (g.incomes.filter fun r => r.kind == .interest || r.kind == .dividend).map fun r =>
    Lean.Json.mkObj [("kind", Lean.toJson r.kind.name), ("amount", Lean.toJson r.amount),
      ("person", Lean.toJson r.person), ("foreign", Lean.toJson r.foreign),
      ("withheld", Lean.toJson r.withheld)]
  { c with raw := c.raw.setObjVal! TaxKernel.K.«_gqCapitalRecords».name (Lean.Json.arr records.toArray) }

/-- Ley 1/2024 art. 171(2)(d) lists actual client telecom services;
art. 176(5): "un 10% sobre cualquier servicio facturado al cliente, IVA excluido".
The existing supply net amount is the invoice excluding VAT; sub is its actual
service class, never a confirmation flag. Ordinary domestic client invoices
only; wholesale/resale, equipment, unallocated bundles and other classes are
not inferred. Fixed 2025 provision carried on 2026, amendments unverified. -/
def telecomInvoiceSub (g : CanonGlobal) (i : Nat) : String :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok c => match (TaxKernel.K.«sales».arr c)[i]? with
    | none => ""
    | some r => TaxKernel.K.«sub».str r
  | _ => ""

def telecomClassKnown (sub : String) : Bool :=
  ["fixedTelephony", "mobileTelephony", "satelliteTelephony", "internetAccess",
   "cableTelevision", "satelliteTelevision", "terrestrialTelevision", "telex",
   "fax", "dataTransmission"].contains sub

def telecomGoodKnown (s : Supply) : Bool :=
  [Good.communication, .recreation, .other].contains s.good

def telecomSource : String :=
  "Ley 1/2024 (19 November 2024), arts. 171(2)(d), 174, 176(5), 177(4): ordinary domestic client-invoiced fixed/mobile/satellite telephony, internet access, television, telex/fax/data services; 10% sobre cualquier servicio facturado al cliente, IVA excluido; existing company.sales.net is the invoice excluding VAT, sub states its actual service class; wholesale/resale, cross-border nexus, equipment/bundles and remittance timing not modelled; held official BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 provision carried on 2026, amendments unverified"

def telecomCharges (g : CanonGlobal) : List Charge :=
  g.company.sales.zipIdx.filterMap fun (s, i) =>
    if !(telecomClassKnown (telecomInvoiceSub g i)) || !(telecomGoodKnown s) ||
        s.exported || s.net < 0 then none else
    some (charge .excise "Impuesto especial (servicios de telecomunicaciones)"
      s.net id (fun y => divR .down (1000 * pos y) BP)
      (event := s!"sale {i + 1}") (statute := telecomSource))

def telecomInvoiceNotes (g : CanonGlobal) : List String :=
  (g.company.sales.zipIdx.filter fun (s, i) => s.net != 0 &&
    ([Good.communication, .recreation].contains s.good || telecomClassKnown (telecomInvoiceSub g i))).flatMap fun (s, i) =>
    let noteHeader := s!"5121 telecom invoice {i + 1} (Ley 1/2024 arts. 171, 176(5)): "
    if !(telecomClassKnown (telecomInvoiceSub g i)) then
      [noteHeader ++ "actual client-service class not established; broad communication/recreation, equipment, bundles and other service classes not modelled"]
    else if !(telecomGoodKnown s) then
      [noteHeader ++ "stated service class conflicts with broad goods class; not modelled"]
    else if s.exported then
      [noteHeader ++ "cross-border service nexus and consumption stage not modelled"]
    else if s.net < 0 then
      [noteHeader ++ "negative invoice correction/credit classification not modelled"]
    else []

/-- Ley 1/2024 art. 155(3): "Tipo reducido de 5%"; "Suministro de agua,
gas y electricidad para el consumo doméstico". Ordinary household gas and
electricity in the existing domestic basket use this rate; business supply/use
and generic bottled/network water classes are not inferred. Fixed 2025 rule
carried on 2026, amendments unverified; existing integer rounding retained. -/
def householdUtilityGood (gd : Good) : Bool :=
  gd == .gas || gd == .electricity

def householdUtilityVat : Vat :=
  { GqGlobal.vatX with classOf := fun gd =>
      if householdUtilityGood gd then .reduced else GqGlobal.vatX.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem householdUtilityVat_valid : TaxKernel.Global.Vat.wf householdUtilityVat = true := by decide

def householdUtilityVatSource : String :=
  "Ley 1/2024 (19 November 2024), art. 155(2)-(3): ordinary household domestic gas/electricity 5%, other ordinary current classes 15%; Suministro de agua, gas y electricidad para el consumo domestico; existing tax-inclusive household basket, integer rounding retained; water supply class, other reduced/exempt goods and diplomatic refunds not modelled; held BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 provision carried on 2026, amendments unverified"

/-- Ley 1/2024 art. 141(5): "Estarán exentos del IVA"; "composición,
impresión, importación y venta de diarios y revistas, con excepción de los
ingresos por publicidad". Existing newspapers is the ordinary goods class;
sub=advertising states the actual advertising exception, not an eligibility
confirmation. Fixed 2025 rule carried on 2026, amendments unverified. -/
def mediaSupplySub (g : CanonGlobal) (key : String) (i : Nat) : String :=
  match g.raw.getObjVal? TaxKernel.K.«company».name with
  | .ok c => match (arrField c key)[i]? with
    | none => ""
    | some r => TaxKernel.K.«sub».str r
  | _ => ""

def mediaBasket (g : CanonGlobal) : List Spend :=
  (consumptionX g).map fun (s, x) =>
    if s.good == .newspapers && GqGlobal.GqSub.ofText x.sub == GqGlobal.GqSub.«advertising» then { s with good := .other } else s

def mediaCompany (g : CanonGlobal) : Company :=
  { g.company with
    sales := g.company.sales.zipIdx.map fun (s, i) =>
      if s.good == .newspapers && mediaSupplySub g "sales" i == "advertising" then
        { s with good := .other } else s,
    inputs := g.company.inputs.zipIdx.map fun (s, i) =>
      if s.good == .newspapers && mediaSupplySub g "inputs" i == "advertising" then
        { s with good := .other } else s }

def newspaperVat : Vat :=
  { GqGlobal.vatX with classOf := fun gd =>
      if gd == .newspapers then .exempt else GqGlobal.vatX.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem newspaperVat_valid : TaxKernel.Global.Vat.wf newspaperVat = true := by decide

def householdMediaVat : Vat :=
  { householdUtilityVat with classOf := fun gd =>
      if gd == .newspapers then .exempt else householdUtilityVat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem householdMediaVat_valid : TaxKernel.Global.Vat.wf householdMediaVat = true := by decide

def mediaRecords (g : CanonGlobal) : Bool :=
  g.consumption.any (fun s => s.good == .newspapers) ||
  g.company.sales.any (fun s => s.good == .newspapers) ||
  g.company.inputs.any (fun s => s.good == .newspapers)

/-- Art. 159(2) denies all input credit for a complete exclusively exempt
domestic business. Other nonzero input VAT alongside newspaper sales needs
actual use, statutory revenue exclusions and export-credit conditions. -/
def mediaCreditUnknown (g : CanonGlobal) : Bool :=
  let co := mediaCompany g
  g.entity == .company && co.sales.any (fun s => s.good == .newspapers) &&
    newspaperVat.inputTax co.inputs != 0 &&
    !(co.sales.all (fun s => s.good == .newspapers && !s.exported) &&
      co.turnover == sumInts (co.sales.map (fun s => s.net)))

def mediaVatSource : String :=
  "Ley 1/2024 (19 November 2024), art. 141(5): Estaran exentos del IVA las operaciones de composicion, impresion, importacion y venta de diarios y revistas, con excepcion de los ingresos por publicidad; ordinary newspaper goods exempt, actual sub=advertising retains ordinary 15%; household domestic gas/electricity retains art.155(3)5%; art.159(2) no inputVAT deduction for a complete exclusively exempt domestic business; mixed-purpose/export credit with nonzero inputVAT not computed; held BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 provision carried on 2026, amendments unverified"

/-- Ley 1/2024 arts. 137-138: ordinary company VAT invoices do not
depend on aggregate turnover. A missing/zero turnover does not cancel actual
positive consideration. Existing ordinary registration/invoice/credit scope
is retained; no aggregate amount is invented. Fixed 2025 rule carried on 2026,
amendments unverified. -/
def invoiceVatCharge (v : Vat) (co : Company) (statute : String) : Charge :=
  if co.turnover <= 0 && co.sales.any (fun s => s.net > 0) then
    charge .vat v.name (sumInts (co.sales.map (fun s => s.net))) id
      (fun _ => v.outputTax co.sales -
        divR .down (v.inputTax co.inputs * v.proRataBp co.sales) BP)
      (eventTag := some .supplies) (bearer := .consumer)
      (statute := statute ++ "; Ley 1/2024 arts.137-138: ordinary registered company invoices remain subject to VAT independently of turnover; declared aggregate unchanged; held BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 carried on 2026, amendments unverified")
  else v.businessCharge co statute

def mediaVatCharges (g : CanonGlobal) : List Charge :=
  (if g.consumption.isEmpty then [] else
    [(if g.entity == .household then householdMediaVat else newspaperVat).basketCharge
      (mediaBasket g) mediaVatSource]) ++
  (if g.entity == .company && !g.company.sales.isEmpty && !(mediaCreditUnknown g) then
    [invoiceVatCharge newspaperVat (mediaCompany g) mediaVatSource] else [])

def mediaVatNotes (g : CanonGlobal) : List String :=
  if mediaCreditUnknown g then
    ["5111 newspaper business VAT (Ley 1/2024 arts.141(5),159-160): input-purpose allocation, proration exclusions or export input-credit conditions not modelled; net VAT not computed"]
  else []

/-- Ley 1/2024 art.155(4)(e): "Tipo de cero (0%)"; "La venta e
importación de libros escolares". Actual schoolTextbook is a product class;
it is not a general confirmation flag. Other books preserve their ordinary
class. Fixed 2025 carried on 2026, consolidation unverified. -/
def textbookRecords (g : CanonGlobal) : Bool :=
  (consumptionX g).any (fun (s, x) => s.good == .books && GqGlobal.GqSub.ofText x.sub == GqGlobal.GqSub.«schoolTextbook») ||
  (g.company.sales.zipIdx.any fun (s, i) =>
    s.good == .books && mediaSupplySub g "sales" i == "schoolTextbook") ||
  (g.company.inputs.zipIdx.any fun (s, i) =>
    s.good == .books && mediaSupplySub g "inputs" i == "schoolTextbook")

def textbookBasket (g : CanonGlobal) : List Spend :=
  (consumptionX g).map fun (s, x) =>
    if (s.good == .newspapers && GqGlobal.GqSub.ofText x.sub == GqGlobal.GqSub.«advertising») ||
        (s.good == .books && GqGlobal.GqSub.ofText x.sub != GqGlobal.GqSub.«schoolTextbook») then
      { s with good := .other } else s

def textbookCompany (g : CanonGlobal) : Company :=
  let co := mediaCompany g
  { co with
    sales := co.sales.zipIdx.map fun (s, i) =>
      if s.good == .books && mediaSupplySub g "sales" i != "schoolTextbook" then
        { s with good := .other } else s,
    inputs := co.inputs.zipIdx.map fun (s, i) =>
      if s.good == .books && mediaSupplySub g "inputs" i != "schoolTextbook" then
        { s with good := .other } else s }

def textbookVat : Vat :=
  { newspaperVat with classOf := fun gd =>
      if gd == .books then .zero else newspaperVat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem textbookVat_valid : TaxKernel.Global.Vat.wf textbookVat = true := by decide

def householdTextbookVat : Vat :=
  { householdMediaVat with classOf := fun gd =>
      if gd == .books then .zero else householdMediaVat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem householdTextbookVat_valid : TaxKernel.Global.Vat.wf householdTextbookVat = true := by decide

def textbookCreditUnknown (g : CanonGlobal) : Bool :=
  let co := textbookCompany g
  g.entity == .company && co.sales.any (fun s => s.good == .newspapers) &&
    textbookVat.inputTax co.inputs != 0 &&
    !(co.sales.all (fun s => s.good == .newspapers && !s.exported) &&
      co.turnover == sumInts (co.sales.map (fun s => s.net)))

def textbookVatSource : String :=
  "Ley 1/2024 (19 November 2024), art.155(4)(e): Tipo de cero (0%); La venta e importacion de libros escolares; actual good=books/sub=schoolTextbook zero-rated, other ordinary books art.155(2)15%; zero-rated textbook inputs carry zero inputVAT; household domestic utilities and newspaper/advertising classes retained under arts.155(3),141(5); mixed newspaper input-purpose/export credit arts.159-160 not computed where allocation is missing; no cash-refund entitlement inferred; held BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 carried on 2026, consolidation unverified"

def textbookVatCharges (g : CanonGlobal) : List Charge :=
  (if g.consumption.isEmpty then [] else
    [(if g.entity == .household then householdTextbookVat else textbookVat).basketCharge
      (textbookBasket g) textbookVatSource]) ++
  (if g.entity == .company && !g.company.sales.isEmpty && !(textbookCreditUnknown g) then
    [invoiceVatCharge textbookVat (textbookCompany g) textbookVatSource] else [])

def textbookVatNotes (g : CanonGlobal) : List String :=
  if textbookCreditUnknown g then
    ["5111 newspaper/textbook business VAT (Ley 1/2024 arts.141(5),155(4)(e),159-160): input-purpose allocation, proration exclusions or export input-credit conditions not modelled; net VAT not computed"]
  else []

/-- Ley 1/2024 art.155(3): "Tipo reducido de 5%"; "Suministro de
agua, gas y electricidad para el consumo doméstico". Actual pipedWater
identifies the supply; the ordinary household basket supplies domestic use.
Generic bottled/mineral water and business use are not inferred.
Fixed 2025 carried on 2026, consolidation unverified. -/
def pipedWaterRecords (g : CanonGlobal) : Bool :=
  g.entity == .household && (consumptionX g).any
    (fun (s, x) => s.good == .water && GqGlobal.GqSub.ofText x.sub == GqGlobal.GqSub.«pipedWater»)

def pipedWaterBasket (g : CanonGlobal) : List Spend :=
  (consumptionX g).map fun (s, x) =>
    if (s.good == .water && GqGlobal.GqSub.ofText x.sub != GqGlobal.GqSub.«pipedWater») ||
        (s.good == .newspapers && GqGlobal.GqSub.ofText x.sub == GqGlobal.GqSub.«advertising») ||
        (s.good == .books && GqGlobal.GqSub.ofText x.sub != GqGlobal.GqSub.«schoolTextbook») then
      { s with good := .other } else s

def householdPipedWaterVat : Vat :=
  { householdTextbookVat with classOf := fun gd =>
      if gd == .water then .reduced else householdTextbookVat.classOf gd }

-- provenance: property (well-formedness of the parameter record)
theorem householdPipedWaterVat_valid : TaxKernel.Global.Vat.wf householdPipedWaterVat = true := by decide

def pipedWaterVatSource : String :=
  "Ley 1/2024 (19 November 2024), art.155(3): Tipo reducido de 5%; Suministro de agua, gas y electricidad para el consumo domestico; actual good=water/sub=pipedWater in the ordinary domestic household basket5%; generic/bottled/mineral origin and business customer use not inferred; existing utility, school textbook and newspaper/advertising classes retained under arts.155(3)-(4)(e),141(5); existing tax-inclusive prices and whole-XAF calculation retained; held BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 carried on 2026, consolidation unverified"

def pipedWaterVatCharges (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty then [] else
    [householdPipedWaterVat.basketCharge (pipedWaterBasket g) pipedWaterVatSource]

/-- Ley 1/2024 art. 171(2)(b)(iv): "energéticas"; art. 176(3):
"un impuesto proporcional del 30%, incrementado de"; (b):
"Para bebidas energéticas 100 FCFA por litro". Actual product class and
positive millilitre volume are required. Art. 171 nonalcoholic strength is
less than one degree. Fixed 2025 carried on 2026; consolidation unverified.
Existing retail reconstruction is retained, not a new customs/factory base. -/
def energyDrinkSource : String :=
  "Ley 1/2024 (19 November 2024), arts.171(2)(b)(iv),172,174-176(3)(b): ordinary consumption/import basket, actual nonAlcoholic/energyDrink below one degree alcohol; un impuesto proporcional del 30%, incrementado de Para bebidas energeticas 100 FCFA por litro; positive quantity in millilitres, 1000 per litre; inherited retail tax-inclusive reconstruction and whole-XAF rounding retained, customs/ex-factory valuations and margins under175 not separately established; traveller/private-gift/transit exceptions under173-174 not inferred; held official BOE https://jonesandsacristan.es/assets/uploads/leytributaria.pdf, SHA256 442b86ac45004267dccc187db57c95492b197ea5cb559391a8026c52e5416b27; fixed 2025 carried on 2026, complete2026 consolidation unread"

def energyDrinkRate : R4.Exc :=
  { good := .nonAlcoholic, name := "Impuesto especial (bebidas energéticas)",
    perUnitNum := 100, advBp := 3000, vatBp := 1500,
    minAbvBp := -1, maxAbvBp := 99, statute := energyDrinkSource }

def energyDrinkRecords (g : CanonGlobal) : Bool :=
  (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic && GqGlobal.GqSub.ofText x.sub == GqGlobal.GqSub.«energyDrink»)

def energyDrinkCharges (g : CanonGlobal) : List Charge :=
  (consumptionX g).flatMap fun (s, x) =>
    if s.good == .nonAlcoholic && GqGlobal.GqSub.ofText x.sub == GqGlobal.GqSub.«energyDrink» then
      if s.quantity <= 0 || s.abvBp < 0 || s.abvBp >= 100 then [] else
        R4.exciseCharges [energyDrinkRate] [s] (strList g.raw "importedGoods")
    else R4.exciseCharges GqGlobal.accises [s] (strList g.raw "importedGoods")

def energyDrinkNotes (g : CanonGlobal) : List String :=
  if !(energyDrinkRecords g) then [] else
  (if (consumptionX g).any (fun (s, x) => s.good == .nonAlcoholic &&
      GqGlobal.GqSub.ofText x.sub == GqGlobal.GqSub.«energyDrink» && (s.quantity <= 0 || s.abvBp < 0 || s.abvBp >= 100)) then
    ["5121 energy drink: positive physical volume and nonalcoholic strength below one degree required under Ley1/2024 arts.171,176(3)(b); missing/inconsistent facts not priced"] else []) ++
  ["5121 actual energy drink30% plus100FCFA/litre under Ley1/2024 art.176(3)(b); inherited tax-inclusive retail reconstruction retained, customs/ex-factory valuation and margins under175 not separately established; traveller/private-gift/transit exceptions not modelled; fixed2025 carried on2026, consolidation unread"]

def withOwner (m : GlobalModel) : GlobalModel :=
  { m with
    absent := m.absent.filter (fun a => a.oecd != .estate),
    route := fun g => if g.companyOnly then m.route g else capitalRecordFacts g (foldPropertySales g (foldPensionRecords g (foldRentRecords g (m.route g)))),
    families := m.families.map fun f =>
      if f.isFamily GqGlobal.inseso then
        { f with run := fun args g p => (f.run args g p).map fun c => { c with statute := insesoSource } }
      else if f.isFamily GqGlobal.corporate then
        { f with run := fun args g p => (f.run args g p).map fun c =>
          if c.isId GqGlobal.ircmNonResidentId then
            { c with statute := nonresidentCapitalSource } else c }
      else if f.isFamily GqGlobal.itp then
        { f with run := fun _ g _ => itpCharges g }
      else if f.isFamily GqGlobal.ibi then
        { f with run := fun _ g _ => ibiCharges g }
      else if f.isFamily GqGlobal.patrimonio then
        { f with run := fun _ g _ => wealthOwnerCharges g }
      else if f.isFamily GqGlobal.vat then
        { f with run := fun args g p =>
          if pipedWaterRecords g then pipedWaterVatCharges g
          else if textbookRecords g then textbookVatCharges g
          else if mediaRecords g then mediaVatCharges g
          else if g.entity == .household && g.consumption.any (fun s => householdUtilityGood s.good) then
            (R4.vatFamily householdUtilityVat householdUtilityVatSource).run args g p
          else if g.entity == .company && g.company.turnover <= 0 &&
              g.company.sales.any (fun s => s.net > 0) then
            (if g.consumption.isEmpty then [] else
              [GqGlobal.vatX.basketCharge g.consumption "Ley 1/2024 art. 155 (15 %; 5 %; 0 %)"]) ++
            [invoiceVatCharge GqGlobal.vatX g.company "Ley 1/2024 art. 155 (15 %; 5 %; 0 %)"]
          else f.run args g p }
      else if f.isFamily GqGlobal.excise then
        { f with run := fun args g p =>
          (if energyDrinkRecords g then energyDrinkCharges g else f.run args g p) ++ telecomCharges g }
      else f,
    unsupported := fun args g =>
      let notes := m.unsupported args g
      (notes.map fun note =>
      if note == "Ley 1/2024 art. 233: 5 % between residents applied; 10 % when a party is non-resident (purchase nonResident flag not mapped)" then itpNote
      else if note.startsWith "4300 Impuesto sobre Sucesiones y Donaciones: not modelled" then
        isdSourceNote
      else if energyDrinkRecords g && note.startsWith "Ley 1/2024 art. 176 3): energy drinks" then
        "Ley1/2024 art.176(3): actual energyDrink class separated; other soft drinks30FCFA/l and water-exemption classes remain unmodelled"
      else note) ++ energyDrinkNotes g ++
      (if !(g.transfers.isEmpty && g.assets.isEmpty) &&
          !(notes.any (fun n => n.startsWith "4300 Impuesto sobre Sucesiones y Donaciones: not modelled")) then
        [isdSourceNote] else []) ++ rentNotes g ++ pensionRecordNotes g ++ ibiNotes g ++ wealthOwnerNotes g ++ telecomInvoiceNotes g ++ (if textbookRecords g then textbookVatNotes g else mediaVatNotes g) ++
      (if g.companyOnly then [] else GqTax.capitalIncomeNotes (capitalRecordFacts g (m.route g))) }

def dated : DatedModel :=
  { GqGlobal.MF.dated with
    base := withOwner GqGlobal.MF.dated.base,
    years := GqGlobal.MF.dated.years.map withOwner }

end GqGlobal.Owner

section L057D16
open TaxKernel TaxKernel.Global

-- provenance: property (L057 reviewer D16: on the MF models withOwner rewrites (2025 and every year) and on the base and 2026 models, the typed family tests select exactly the families the former name tests did, and each family occurs)
#guard ([GqGlobal.model, GqGlobal.Y2026.model, GqGlobal.MF.dated.base] ++ GqGlobal.MF.dated.years).all fun m =>
  (m.families.all fun f => f.isFamily GqGlobal.inseso == f.name.endsWith "INSESO employer contribution (21,5 % of wages, all branches, no ceiling)" &&
    f.isFamily GqGlobal.ibi == f.name.startsWith "4100 Impuesto sobre Bienes Inmuebles, urban property") &&
  m.families.any (·.isFamily GqGlobal.inseso) && m.families.any (·.isFamily GqGlobal.ibi)

end L057D16
