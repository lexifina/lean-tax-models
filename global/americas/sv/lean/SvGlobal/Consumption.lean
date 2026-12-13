import SvGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed
import SvGlobal.FamilyIds

/-!
# El Salvador 2025: Impuesto a la Transferencia de Bienes Muebles y a la Prestación de Servicios (5111); FOVIAL, tobacco, alcohol and soft-drink taxes (5121)

Source: Ley de Impuesto a la Transferencia de Bienes Muebles y a la Prestación de Servicios, D.L. 296 of 24 July 1992
(D.O. 143, T. 316, 31 July 1992), Asamblea Legislativa consolidated text (Índice Legislativo, `leyes-y-decretos/view/3544`,
fetched 2026-11-21; `sv/law/ley_iva_dl296_asamblea.pdf`, ARCHIVE_INDEX.tsv). Its reform list runs to D.L. 586 of 20 May
2026; the 2025-2026 entries are special-purpose decrees (projects, CEL contracts, renewable energy, statistics) that do not
touch arts. 46 or 54. Grade A.
* **Art. 54**: "LA TASA DEL IMPUESTO ES EL TRECE POR CIENTO" (reform (2), D.L. 370 of 1995); no reduced rate.
* **Art. 46 (exempt services, 2025 and 2026)**: the `sub` field on each basket, sale or input line attests all
  conditions of the applicable exemption; absent or mismatched tags leave ordinary domestic services at 13 %.
  * (a) `svQualifiedHealthProvider`: "De salud, prestados por instituciones públicas e instituciones de utilidad pública,
    calificadas por la Dirección General".
  * (b) `svResidentialLease`: lease, sublease or temporary grant of use or enjoyment of real estate
    "destinados a viviendas para la habitación".
  * (d) `svQualifiedPublicCulturalPerformance`: "De espectáculos públicos culturales calificados y autorizados
    por la Dirección General".
  * (e) `svAuthorizedEducation`: consideration for educational services paid to "INSTITUCIONES EDUCATIVAS PÚBLICAS
    O PRIVADAS AUTORIZADAS POR EL MINISTERIO DE EDUCACIÓN".
  * (f) `svEligibleDepositLoanInterest`: "PAGO O DEVENGO DE INTERESES" on deposits, other fund-raising or money loans
    by an eligible institution: SSF-supervised bank or other institution; savings and credit cooperative association or
    society; foreign financial institution authorised at home and previously qualified by BCR; or a public-law or
    public-utility corporation or foundation granted the income-tax exclusion by DGII under LISR art. 6 and making loans.
  * (g) `svEligibleSecuritiesInterest`: interest paid or accrued on securities issued and placed by the State or autonomous
    official institutions, or by private entities through a primary public offering on an authorised stock exchange.
  * (h) `svPublicWaterOrSewerage`: "DE SUMINISTRO DE AGUA, Y SERVICIO DE ALCANTARILLADO, PRESTADOS POR INSTITUCIONES PÚBLICAS".
  * (i) `svPublicLandPassengerTransport`: "De transporte público terrestre de pasajeros".
  * (j) `svPersonalInsurancePremium`: "SEGUROS DE PERSONAS, EN LO QUE SE REFIERE AL PAGO DE LAS PRIMAS";
    `svReinsurance`: "LOS REASEGUROS EN GENERAL".
  * (m) `svQualifiedRuralDomesticWater`: nonprofit potable water via a residential connection to a rural property
    where one or more families reside, supplied by a listed, legally constituted provider with the declaration of
    social interest under the ANDA tariff agreement.
* No exemption for food, medicines, electricity, fuel or books in the Act: all taxed at 13 %.
* **Arts. 22, 24, 28 and 55**: liability on business supplies; the small-trader exclusion “no tiene aplicación respecto de
  sociedades e importadores”. For the company entity, itemized sales and deductible inputs determine net VAT; no
  separate aggregate turnover input is required.
* **Arts. 71 and 66**: `svOccasionalFixedAssetTransfer` attests a domestic transfer of title to tangible fixed or capital
  property, “NO FORMAN PARTE DEL GIRO O ACTIVIDAD DEL CONTRIBUYENTE Y CARECEN DE HABITUALIDAD”. Supply
  `svFixedAssetUseMonths` as completed months assigned to that asset class, not months since purchase. At 48 months
  or more (“ANTES DE LOS CUATRO AÑOS DE ESTAR LOS BIENES AFECTADOS A DICHO ACTIVO” is the taxable exception)
  the transfer is non-subject, not exempt or zero-rated. Exclude the non-subject sale from proration only if
  `svNoAttributableInputCredit` asserts “NO EXISTEN CRÉDITOS FISCALES ATRIBUIBLES A LAS OPERACIONES NO SUJETAS”.

**Excises (pass 12, grade B - the compilations are of August 2022 and later reforms were not checked (FT reviewer 6); Ministerio de Hacienda "Índice Legislativo" compilations, an archived copy captures of 23 Aug 2022,
`sv/law/mh_dc58*.pdf`; reforms after August 2022 not checked):**
* **FOVIAL: Ley del Fondo de Conservación Vial (D.L. 208/2000) art. 26**: "EL VALOR DE LA CONTRIBUCIÓN DE CONSERVACIÓN
  VIAL SERÁ DE VEINTE CENTAVOS DE DÓLAR AMERICANO (US $0.20) POR GALÓN DE DIESEL, GASOLINAS O SUS MEZCLAS": 0.20 /
  3.785 per litre. **COTRANS** (US$ 0.10 per gallon, Ley transitoria de estabilización de tarifas del transporte) is not
  held: not charged (lower bound). **Ley de Impuesto Especial sobre Combustibles (D.L. 225/2009) art. 3**: ad valorem
  1 % / 0.5 % / 0 % by the international reference price of the barrel (above US$ 70: 0 %); the quarterly reference
  price is not an input: not charged, flagged.
* **Tobacco: Ley de Impuestos sobre Productos del Tabaco (D.L. 539/2004, reform D.L. 235/2009) art. 4**: A) "$0.0225
  por cada cigarro, cigarrillo, cigarrito"; B) "treinta y nueve por ciento (39%) sobre el precio sugerido de venta al
  consumidor declarado, excluyendo el [IVA] y el Impuesto Específico" - the ad valorem stays inside its own base, so it
  is 39 % of (price / 1.13 - specific) (custom line `tobDuty`). Puros/habanos 100 % and picado per gram: other tobacco
  not charged (flagged).
* **Alcohol: Ley Reguladora de la Producción y Comercialización del Alcohol y de las Bebidas Alcohólicas (D.L.
  640/1996, reforms D.L. 239/2009 and 462/2010) art. 43**: ad valorem 8 % on the suggested price "excluyendo los
  impuestos establecidos en la presente Ley y el [IVA]" (the kernel line's value before excise and VAT), plus the tax
  on alcohol content per 1 % vol per litre: cerveza 0.0900, vinos 0.0900, ron > 37 % and vodka > 37 % 0.0900, whisky,
  gin, licores 0.1600: US$ 9.00 per litre of pure alcohol for beer, wine and spirits (whisky, gin and liqueurs at
  US$ 16.00 flagged). A line without `abvBp` pays only the ad valorem part.
* **Soft drinks: Ley de Impuesto sobre las Bebidas Gaseosas, Isotónicas, Fortificantes o Energizantes, Jugos, Néctares,
  Refrescos y Preparaciones Concentradas (D.L. 237/2009) art. 4 B) 1**: 10 % on the suggested price excluding this tax
  and IVA (non-alcoholic drinks read as carbonated; juices and isotonic drinks 5 %, energy drinks + US$ 0.20 per litre,
  flagged).
-/

namespace SvGlobal.Consumption
open TaxKernel TaxKernel.Global AmerCommon SvGlobal

def vat : Vat :=
  { name := "Impuesto a la Transferencia de Bienes Muebles y a la Prestación de Servicios (IVA)", standard := 1300,
    classOf := fun gd => match gd with
      | .health | .rent | .education | .financial | .water | .transport | .insurance | .recreation => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem vat_valid : TaxKernel.Global.Vat.wf vat = true := by decide

inductive VatServiceRef where
  | securitiesInterest
  | ruralDomesticWater
  deriving BEq

private def vatServiceRef (good : Good) (line : Lean.Json) : Option VatServiceRef :=
  match good, TaxKernel.K.«sub».str line with
  | .financial, "svEligibleSecuritiesInterest" => some .securitiesInterest
  | .water, "svQualifiedRuralDomesticWater" => some .ruralDomesticWater
  | _, _ => none

def vatStatute (hasCulturalPerformance : Bool) (refs : List VatServiceRef) : String :=
  "D.L. 296/1992 art. 54 (13 %), art. 46 a), b), e), f), h), i), j) (exempt services); Asamblea consolidated text to D.L. 586/2026"
  ++ (if hasCulturalPerformance then "; art. 46 d): DGII-qualified and authorised public cultural performance" else "")
  ++ (if refs.contains .securitiesInterest then "; art. 46 g): qualifying securities interest" else "")
  ++ (if refs.contains .ruralDomesticWater then "; art. 46 m): qualifying nonprofit rural domestic potable water" else "")

def qualifiedVatService (good : Good) (category : String) : Bool :=
  match good with
  | .health => category == "svQualifiedHealthProvider"
  | .rent => category == "svResidentialLease"
  | .recreation => category == "svQualifiedPublicCulturalPerformance"
  | .education => category == "svAuthorizedEducation"
  | .financial => category == "svEligibleDepositLoanInterest" || category == "svEligibleSecuritiesInterest"
  | .water => category == "svPublicWaterOrSewerage" || category == "svQualifiedRuralDomesticWater"
  | .transport => category == "svPublicLandPassengerTransport"
  | .insurance => category == "svPersonalInsurancePremium" || category == "svReinsurance"
  | _ => false

def vatGood (good : Good) (line : Lean.Json) : Good :=
  if vat.classOf good == .exempt && !qualifiedVatService good (TaxKernel.K.«sub».str line) then .other else good

def vatSpend (g : CanonGlobal) : List (Spend × Option VatServiceRef) :=
  let raw := TaxKernel.K.«consumption».arr g.raw
  g.consumption.zipIdx.map fun (spend, index) =>
    let line := raw[index]?.getD Lean.Json.null
    let good := vatGood spend.good line
    ({ spend with good := good }, vatServiceRef good line)

structure BusinessVatSupply where
  supply : Supply
  nonSubject : Bool
  excludeFromProration : Bool
  serviceRef : Option VatServiceRef

def vatSupplies (supplies : List Supply) (raw : Array Lean.Json) : List BusinessVatSupply :=
  supplies.zipIdx.map fun (supply, index) =>
    let line := raw[index]?.getD Lean.Json.null
    let assignedMonths := ((line.getObjVal? TaxKernel.K.«svFixedAssetUseMonths».name).bind Lean.Json.getNat?).toOption.getD 0
    let nonSubject := !supply.exported && TaxKernel.K.«good».str line == "other" &&
      TaxKernel.K.«sub».str line == "svOccasionalFixedAssetTransfer" && decide (48 ≤ assignedMonths)
    let good := vatGood supply.good line
    { supply := { supply with good := good }, nonSubject := nonSubject,
      excludeFromProration := nonSubject && TaxKernel.K.«svNoAttributableInputCredit».bool line,
      serviceRef := vatServiceRef good line }

private def vatCompanyRaw (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null

def businessVatInputIssue (g : CanonGlobal) : Option String :=
  let rawCompany := vatCompanyRaw g
  let sales := TaxKernel.K.«sales».arr rawCompany
  let inputs := TaxKernel.K.«inputs».arr rawCompany
  let invalidList := fun key =>
    match rawCompany.getObjVal? key with
    | .error _ | .ok .null | .ok (.arr _) => false
    | _ => true
  let invalidNet := fun line : Lean.Json =>
    match line.getObjVal? TaxKernel.K.«net».name with
    | .ok (.num _) => false
    | _ => true
  let invalidExport := fun line : Lean.Json =>
    match line.getObjVal? TaxKernel.K.«export».name with
    | .error _ | .ok .null | .ok (.bool _) => false
    | _ => true
  let invalidText := fun (line : Lean.Json) key =>
    match line.getObjVal? key with
    | .error _ | .ok .null | .ok (.str _) => false
    | _ => true
  let invalidCategory := fun line => invalidText line "good" || invalidText line "sub"
  if invalidList "sales" || invalidList "inputs" then
    some "Business VAT is not calculated: sales and purchases must be lists when provided."
  else if sales.any invalidNet || inputs.any invalidNet then
    some "Business VAT is not calculated: each listed sale and purchase must include a numeric net amount."
  else if sales.any invalidExport then
    some "Business VAT is not calculated: a non-null export flag on a sale must be true or false."
  else if sales.any invalidCategory || inputs.any invalidCategory then
    some "Business VAT is not calculated: non-null good and sub fields on sales and purchases must be strings."
  else none

def vatCompany (g : CanonGlobal) : List BusinessVatSupply × List BusinessVatSupply :=
  let rawCompany := vatCompanyRaw g
  (vatSupplies g.company.sales (TaxKernel.K.«sales».arr rawCompany),
    vatSupplies g.company.inputs (TaxKernel.K.«inputs».arr rawCompany))

/-- Art. 64: represent the period balance exactly until reporting it in whole USD. -/
def vatPeriodBalance (sales inputs : List BusinessVatSupply) : Option (Int × Int) :=
  let debit := isum (sales.map fun line =>
    if line.nonSubject || line.supply.exported then 0 else vat.rateOf line.supply.good * line.supply.net)
  let credit := isum (inputs.map fun line =>
    if line.nonSubject then 0 else vat.rateOf line.supply.good * line.supply.net)
  let prorationBase := isum ((sales.filter fun line => !line.excludeFromProration).map (·.supply.net))
  let taxable := isum ((sales.filter fun line => !line.nonSubject &&
    (line.supply.exported || vat.classOf line.supply.good != .exempt)).map (·.supply.net))
  if credit != 0 && ((decide (0 < taxable) && decide (prorationBase < taxable)) ||
      (decide (taxable < 0) && decide (0 < prorationBase))) then none
  else if prorationBase ≤ 0 then some (debit - credit, BP)
  else some (debit * prorationBase - credit * taxable, BP * prorationBase)

/-- The amount payable this period. Art. 67 carries excess credit forward, and arts. 76–77 give exporters
separate credit and refund procedures; neither balance transfers nor refund claims are modelled here. -/
def vatBusinessCharge (sales inputs : List BusinessVatSupply) : Option Charge := do
  let salesTotal := isum (sales.map (·.supply.net))
  let (balance, scale) ← vatPeriodBalance sales inputs
  let domesticAndInputs := (sales.filter fun line => !line.supply.exported) ++ inputs
  let applicableStatute := vatStatute
    (domesticAndInputs.any (·.supply.good == .recreation)) (domesticAndInputs.filterMap (·.serviceRef))
    ++ (if sales.any (·.nonSubject) || inputs.any (·.nonSubject) then
      "; art. 71: qualifying occasional fixed-asset transfer is non-subject" else "")
    ++ (if sales.any (·.excludeFromProration) then
      "; art. 66: qualifying non-habitual sales without attributable input credit omitted from proration" else "")
    ++ (if sales.any (·.supply.exported) then
      "; arts. 74–75: sales reported as qualifying exports are zero-rated" else "")
  let statute := if balance < 0 then
    applicableStatute ++ "; arts. 67, 76–77: excess credit is not deducted beyond current debit; carryforward and refund claims not modelled"
    else applicableStatute
  return charge .vat vat.name salesTotal id (fun _ => divR .down (pos balance) scale) (eventTag := some .supplies)
    (bearer := .consumer) (statute := statute)

def vatF : Family :=
  { name := vat.name, covers := [.vat], run := fun _ g _ =>
      let classified := vatSpend g
      let spend := classified.map Prod.fst
      (if spend.isEmpty then []
       else [vat.basketCharge spend (vatStatute (spend.any (·.good == .recreation)) (classified.filterMap Prod.snd))])
      ++ (if g.entity == .company && !g.company.sales.isEmpty && (businessVatInputIssue g).isNone then
        let (sales, inputs) := vatCompany g
        (vatBusinessCharge sales inputs).toList else []) }

def lines : List ExLine :=
  [{ good := .petrol, name := "Contribución de Conservación Vial (FOVIAL)", num := 20000, den := 378500, statute := "Ley del Fondo de Conservación Vial art. 26: US$ 0.20 per gallon" },
    { good := .diesel, name := "Contribución de Conservación Vial (FOVIAL)", num := 20000, den := 378500, statute := "Ley del Fondo de Conservación Vial art. 26: US$ 0.20 per gallon" },
    { good := .beer, name := "Impuestos sobre bebidas alcohólicas (cerveza)", num := 9, pure := true, advBp := 800, vatBp := 1300, statute := "D.L. 640/1996 art. 43: 8 % ad valorem + US$ 0.09 per 1 % vol per litre (22.03)" },
    { good := .wine, name := "Impuestos sobre bebidas alcohólicas (vino)", num := 9, pure := true, advBp := 800, vatBp := 1300, statute := "D.L. 640/1996 art. 43: 8 % ad valorem + US$ 0.09 per 1 % vol per litre (22.04)" },
    { good := .spirits, name := "Impuestos sobre bebidas alcohólicas (destiladas)", num := 9, pure := true, advBp := 800, vatBp := 1300, statute := "D.L. 640/1996 art. 43: 8 % ad valorem + US$ 0.09 per 1 % vol per litre (22.08.40.10 ron, 22.08.60 vodka > 37 %)" },
    { good := .nonAlcoholic, name := "Impuesto sobre bebidas gaseosas", advBp := 1000, vatBp := 1300, statute := "D.L. 237/2009 art. 4 B) 1 (10 %)" }]

def exciseF : Family :=
  { name := "5121 excises", id := some SvGlobal.FamilyIds.fam5121Excises, covers := [.excise],
    run := fun _ g _ => exciseCharges lines g.consumption }

/-- Ley de Impuestos sobre Productos del Tabaco art. 4 A): US$ 0.0225 per cigarette (`quantity` in thousandths of a stick). -/
def tobSpecific (s : Spend) : Int := divR .down (s.quantity * 225) (10000 * 1000)
/-- art. 4 B): 39 % of the suggested price net of IVA (13 %) and of the specific tax; the ad valorem stays in its base. -/
def tobDuty (s : Spend) : Int :=
  tobSpecific s + divR .down (3900 * pos (divR .down (pos s.amount * BP) 11300 - tobSpecific s)) BP
def tobaccoF : Family :=
  { name := "5121 tabaco", covers := [.excise], run := fun _ g _ => g.consumption.filterMap fun s =>
      if s.good == .cigarettes then
        some (charge .excise "Impuestos sobre productos del tabaco" s.amount id (fun _ => tobDuty s) (event := s.good.name)
          (bearer := .consumer) (statute := "Ley de Impuestos sobre Productos del Tabaco (D.L. 539/2004) art. 4 A), B)"))
      else none }

/-! 2025 fix (builder 5, research c2025/sv.json entry 14, B): impuesto especial a la primera matrícula de vehículos
automotores (Decreto Legislativo 234 de 2009; lexifina/el-salvador-law decreto/2009/0234, version from 2025-09-02, arts.
7-8 read 2026-11-22). New vehicles bought in the country, at first registration: art. 7 a) base 'el precio total fijado
en la operación, excluyendo el Impuesto a la Transferencia de Bienes Muebles' (the list price read as IVA-inclusive,
13 %); art. 8 cars (subcategorías 2.1, 2.2: 4x2) 4 %, motorcycles to 250 cm3 1 %, above 8 %. Cars read as 4x2 (4x4 pay
6 %: lower bound, B). Not modelled (C): imported or used vehicles (customs value plus duties, art. 7 b), c)), buses,
goods vehicles, special vehicles, trailers, vessels and aircraft. -/
def svMatName : String := "Impuesto especial a la primera matrícula de vehículos automotores"
def svMatRule (kind : String) (w : List (VehicleAttr × Int × Int)) (bp : Int) (what : String) : VehicleTax :=
  { name := svMatName, occasion := .registration, kinds := [kind], proRata := false, «when» := [(.age, -1, 0)] ++ w,
    parts := [(.listPrice, { steps := [(0, bp)], den := 11300 })],
    statute := s!"D.L. 234/2009 art. 7 a) (price excluding IVA 13 %), art. 8 {what}: {bp / 100} %" }
def svMat : List VehicleTax :=
  [svMatRule "car" [] 400 "categoría 2.1/2.2 (read as 4x2)", svMatRule "motorcycle" [(.engineCcm, -1, 250)] 100 "subcategoría 4.1 (hasta 250 cm3)",
   svMatRule "motorcycle" [(.engineCcm, 250, VehicleTax.noBound)] 800 "subcategoría 4.2 (más de 250 cm3)"]
private def svMatExceedsCarCapacity (vehicle : Vehicle) : Bool :=
  vehicle.kind == .car && decide (9 < vehicle.seats)
private def svMatFutureRegistration (year : Nat) (vehicle : Vehicle) : Bool :=
  vehicle.newReg && decide (year < vehicle.firstRegYear)
private def svMatRulesFor (year : Nat) (vehicle : Vehicle) : List VehicleTax :=
  if svMatExceedsCarCapacity vehicle || svMatFutureRegistration year vehicle then [] else svMat
private def svMatBadRegistrationFlag (raw : Lean.Json) : Bool :=
  match raw.getObjVal? TaxKernel.K.«registeredThisYear».name with
  | .error _ | .ok .null | .ok (.bool _) => false
  | _ => true
private def svMatValidVehicles (records : List (Vehicle × Lean.Json × String)) : List Vehicle :=
  records.filterMap fun (vehicle, raw, _) => if svMatBadRegistrationFlag raw then none else some vehicle
def svMatInputNotes (g : CanonGlobal) : List String :=
  let records := vehicleRecords g
  let valid := svMatValidVehicles records
  (if valid.any (fun vehicle => vehicle.newReg && svMatExceedsCarCapacity vehicle) then
    ["First-registration tax is not calculated for a vehicle reported as a car with more than nine seats. Its applicable vehicle class and tax are not established."]
  else []) ++ (if valid.any (svMatFutureRegistration g.year) then
    ["First-registration tax is not calculated for a vehicle reported as registered this year with a later first-registration year. Confirm the registration year and event."]
  else []) ++ records.filterMap (fun (_, raw, path) =>
    if svMatBadRegistrationFlag raw then
      some s!"First-registration tax is not calculated for {path}: registeredThisYear must be true or false when non-null."
    else none)
def svMatF : Family :=
  { name := "5200 Impuesto especial a la primera matrícula", covers := [.useOfGoods], run := fun _ g _ =>
      (vehicleRecords g).zipIdx.filterMap fun ((vehicle, raw, _), index) =>
        if svMatBadRegistrationFlag raw then none
        else ((svMatRulesFor g.year vehicle).find? (·.computesIn g vehicle)).map (·.toChargeIn g vehicle index) }
def svMatNotes (g : CanonGlobal) : List String :=
  let consistent := (svMatValidVehicles (vehicleRecords g)).filter fun vehicle => !svMatFutureRegistration g.year vehicle
  let inCapacity := consistent.filter fun vehicle => !svMatExceedsCarCapacity vehicle
  (if inCapacity.any (fun vehicle => svMat.any (·.selects g.year vehicle) &&
      !svMat.any (·.computesIn g vehicle)) then ["5200 primera matrícula: a new vehicle lacks its price, cm3 or first-registration year (grade C)"] else [])
  ++ (if consistent.any (fun v => v.newReg && (v.firstRegYear != g.year || (v.kind != .car && v.kind != .motorcycle))) then ["5200 primera matrícula: imported or used vehicles (customs value plus duties), buses, goods and special vehicles not modelled (grade C)"] else [])
  ++ (if inCapacity.any (fun v => v.newReg && v.kind == .car) then ["5200 primera matrícula: cars read as 4x2 (4 %; 4x4 pay 6 %): lower bound (B)"] else [])
  ++ svMatInputNotes g
def svMatAmt (v : Vehicle) : Int :=
  match (svMatRulesFor 2025 v).find? (·.computes 2025 v) with
  | some t => t.amount 2025 v
  | none => -1

def families : List Family := [vatF, exciseF, tobaccoF, svMatF]

def absent : List Absent :=
  [{ oecd := .salesTax, why := "Not levied (convention R5-3k-G, pass 12): Constitución art. 231: \"No pueden imponerse contribuciones sino en virtud de una ley y para el servicio público\" (`sv/law/const_art-231.md`). no law read in this build levies a general sales or turnover tax beside the VAT of the 5111 row (laws read include: D.L. 296/1992 arts. 46, 54; Ley del Fondo de Conservación Vial art. 26; D.L. 539/2004 art. 4 (reform D.L. 235/2009); D.L. 640/1996 art. 43 (reforms D.L. 239/2009, 462/2010); D.L. 237/2009 art. 4; Ley de Impuesto sobre la Renta (D.L. 134/1991) art. 41 (D.L. 957/2011): 30 %)." }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  svMatNotes g ++
  when (g.consumption.any fun s => s.good == .health) "health services: art. 46 a) exemption requires sub=svQualifiedHealthProvider (public or public-utility institution qualified by DGII); ordinary VAT otherwise"
  ++ when (g.consumption.any fun s => s.good == .petrol || s.good == .diesel) "fuel: FOVIAL only; COTRANS (US$ 0.10/gal, law not held) and the D.L. 225/2009 ad valorem (0-1 % by the barrel reference price) not charged (lower bound)"
  ++ when (g.consumption.any fun s => s.good == .tobaccoOther) "other tobacco (puros 100 %, picado per gram) not charged"
  ++ when (g.consumption.any fun s => s.good == .spirits) "spirits at US$ 0.09 per % vol per litre (rum, vodka > 37 %); whisky, gin, liqueurs US$ 0.16 (upper rate not applied)"
  ++ when (g.consumption.any fun s => s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes || s.good == .nonAlcoholic) "the suggested consumer price taken equal to the price paid; non-alcoholic drinks read as carbonated (10 %)"

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard vat.embedded { good := .clothing, amount := 1130 } == 130
#guard vat.embedded { good := .food, amount := 1130 } == 130
#guard vat.embedded { good := vatGood .rent Lean.Json.null, amount := 1130 } == 130
#guard vat.embedded { good := vatGood .transport (Lean.Json.mkObj [("sub", .str "svPublicLandPassengerTransport")]), amount := 1130 } == 0
-- 100 litres of petrol: FOVIAL 100 x 0.20 / 3.785 = 5.28
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard (lines.find? (·.good == .petrol)).get!.duty { good := .petrol, amount := 120, quantity := 100000 } == 5
-- 100 litres of beer at 5 % vol for US$ 300: 5 l pure x 9 = 45; 300 / 1.13 = 265, less 45 = 220, / 1.08 = 203, 8 % = 16
#guard (lines.find? (·.good == .beer)).get!.duty { good := .beer, amount := 300, quantity := 100000, abvBp := 500 } == 61
-- 1,000 cigarettes for US$ 226: specific 22.5 -> 22; 226 / 1.13 = 200, less 22 = 178, 39 % = 69.4
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard tobDuty { good := .cigarettes, amount := 226, quantity := 1000000 } == 91
-- soft drinks US$ 113: 100 net of IVA, / 1.10 = 90, 10 % = 9
#guard (lines.find? (·.good == .nonAlcoholic)).get!.duty { good := .nonAlcoholic, amount := 113 } == 9

-- 2025 fix guards (builder 5): prices including IVA 13 %; a car first registered before 2025 pays none
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard svMatAmt { kind := "car", fuel := .petrol, listPrice := 22600, firstRegYear := 2025, newReg := true } == 800
#guard svMatAmt { kind := "motorcycle", fuel := .petrol, engineCcm := 200, listPrice := 11300, firstRegYear := 2025, newReg := true } == 100
#guard svMatAmt { kind := "motorcycle", fuel := .petrol, engineCcm := 600, listPrice := 11300, firstRegYear := 2025, newReg := true } == 800
#guard svMatAmt { kind := "car", fuel := .petrol, listPrice := 22600, firstRegYear := 2020 } == -1

-- provenance: statute (Ley del Fondo de Conservación Vial art. 26, law/mh_dc5814_fovial.txt: "VEINTE CENTAVOS DE
-- DÓLAR" per gallon; 1 gallon = 3.785 litres). 378,500 litres = 100,000 gallons x 0.20 = 20,000
#guard (lines.find? (·.good == .petrol)).get!.duty { good := .petrol, amount := 100000, quantity := 378500000 } == 20000
#guard (lines.find? (·.good == .diesel)).get!.duty { good := .diesel, amount := 100000, quantity := 378500000 } == 20000
-- provenance: statute (D.L. 640/1996 art. 43, law/mh_dc5830_alcohol.txt: "ocho por ciento (8%)" ad valorem + 0.09 per
-- 1 % vol per litre; IVA "TRECE POR CIENTO", D.L. 296 art. 54). 1,000,000 l at 5 % vol for 11,300,000:
-- specific 50,000 l pure x 9 = 450,000; net of IVA 10,000,000 - 450,000 = 9,550,000; / 1.08 = 8,842,592 (down);
-- 8 % = 707,407 (down); duty 1,157,407
#guard (lines.find? (·.good == .beer)).get!.duty { good := .beer, amount := 11300000, quantity := 1000000000, abvBp := 500 } == 1157407
#guard (lines.find? (·.good == .wine)).get!.duty { good := .wine, amount := 11300000, quantity := 1000000000, abvBp := 500 } == 1157407
#guard (lines.find? (·.good == .spirits)).get!.duty { good := .spirits, amount := 11300000, quantity := 1000000000, abvBp := 500 } == 1157407
-- provenance: statute (D.L. 237/2009 art. 4 B) 1, law/mh_dc5818_gaseosas.txt: "diez por ciento (10%)"). 11,300,000:
-- net of IVA 10,000,000; / 1.10 = 9,090,909 (down); 10 % = 909,090 (down)
#guard (lines.find? (·.good == .nonAlcoholic)).get!.duty { good := .nonAlcoholic, amount := 11300000 } == 909090
-- provenance: statute (Ley de Impuestos sobre Productos del Tabaco art. 4, law/mh_dc5821_tabaco.txt: "$0.0225" per
-- cigarette; "treinta y nueve por ciento (39%)"). 1,000,000 cigarettes for 11,300,000: specific 22,500;
-- net of IVA 10,000,000 - 22,500 = 9,977,500; 39 % = 3,891,225; duty 3,913,725
#guard tobDuty { good := .cigarettes, amount := 11300000, quantity := 1000000000 } == 3913725
-- provenance: statute (D.L. 234/2009 art. 7 a) price without IVA 13 %, art. 8: cars 4 %, motorcycles "hasta 250 cm3" 1 %,
-- above 8 %). Price 1,130,000 incl. IVA = 1,000,000: car 40,000; 250 cm3 10,000; 251 cm3 80,000
#guard svMatAmt { kind := "car", fuel := .petrol, listPrice := 1130000, firstRegYear := 2025, newReg := true } == 40000
#guard svMatAmt { kind := "motorcycle", fuel := .petrol, engineCcm := 250, listPrice := 1130000, firstRegYear := 2025, newReg := true } == 10000
#guard svMatAmt { kind := "motorcycle", fuel := .petrol, engineCcm := 251, listPrice := 1130000, firstRegYear := 2025, newReg := true } == 80000

end SvGlobal.Consumption
