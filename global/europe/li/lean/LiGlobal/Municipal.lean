import LiTax.Basic
import TaxKernel.Global
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace LiGlobal.Municipal
open TaxKernel TaxKernel.Global Lean

inductive Decision where
  | legacy
  | assessed (percent : Int) (source : String)
  | sourceOnly
  | unsupported (reason : String)

private def place (name : String) : String :=
  match name.trimAscii.toString.toLower with
  | "nendeln" | "eschen-nendeln" => "eschen"
  | normalized => normalized

private def fieldPlace (household : HouseholdLine) (key : String) : String :=
  place ((household.str? key).getD "")

private def present (raw : Json) (key : String) : Bool :=
  match raw.getObjValD key with
  | .null | .str "" | .arr #[] => false
  | _ => true

private def location (household : HouseholdLine) : String :=
  let named := fieldPlace household "municipality"
  if named.isEmpty then fieldPlace household "region" else named

private def outsideOrdinaryResidence (raw : Json) : Bool :=
  raw.getObjValD TaxKernel.K.«nonResident».name == .bool true ||
    ["resident", "taxResident"].any (fun key => raw.getObjValD key == .bool false) ||
    ["residence", "residenceCountry"].any (fun key =>
      let country := (strField raw key).trimAscii.toString.toUpper
      !country.isEmpty && country != "LI")

def limitedResidence (entity : CanonGlobal) (household : HouseholdLine) : Bool :=
  entity.entity == .household &&
    (entity.raw :: household.raw :: (TaxKernel.K.«adults».arr household.raw).toList).any outsideOrdinaryResidence

private def route (model : GlobalModel) (entity : CanonGlobal) : HouseholdLine :=
  let household := model.route entity
  let limited := limitedResidence entity household
  let household := if limited || present household.raw "_liMunicipalLimited" then
    { household with raw := household.raw.setObjVal! TaxKernel.K.«_liMunicipalLimited».name (.bool limited) } else household
  let town := location household
  if !town.isEmpty && entity.assets.any (fun asset => asset.kind.isRealEstate && place asset.region != town) then
    { household with raw := household.raw.setObjVal! TaxKernel.K.«municipalAllocation».name (.str "property situs") }
  else household

def decideFor (year : String) (household : HouseholdLine) : Decision :=
  let raw := household.raw
  let town := location household
  let region := fieldPlace household "region"
  let business := fieldPlace household "businessMunicipality"
  let mode := (household.str? "municipalAssessment").getD ""
  if mode == "sourceOnly" then .sourceOnly
  -- 2026-11-30: SteG Art. 6 Abs. 2, 5 Bst. c; Art. 23 Abs. 2 Bst. abis (ordinary assessment of a non-resident's domestic
  -- employment income "sofern der Bruttoerwerb 211 400 Franken oder mehr beträgt"), Abs. 5 Bst. b ("in den übrigen Fällen ein
  -- jährlich im Finanzgesetz festzulegender" Zuschlag); Finanzgesetz für das Jahr 2026 (LGBl. 2025 Nr. 556) Art. 2: "wird für
  -- das Steuerjahr 2026 mit 150 % festgelegt". One non-resident adult with wages only (no business, property or rent, not an
  -- Austrian Grenzgänger: Art. 3 4 % Quellensteuer); below 211 400 the Steuerabzug of Art. 25 Abs. 2 stays unpriced.
  else if year == "2026" && (TaxKernel.K.«nonResident».bool raw || TaxKernel.K.«_liMunicipalLimited».bool raw) && mode != "limited" &&
      household.adults.length == 1 && household.adults.all (fun a => a.selfEmployment == 0 && a.pension == 0) &&
      household.rentalIncome == 0 && 211400 ≤ household.adults.foldl (fun s a => s + a.wages) 0 &&
      !((TaxKernel.K.«adults».arr raw).toList.any (fun a => (TaxKernel.K.«residenceCountry».str a).trimAscii.toString.toUpper == "AT" ||
        (TaxKernel.K.«residence».str a).trimAscii.toString.toUpper == "AT")) &&
      (TaxKernel.K.«residenceCountry».str raw).trimAscii.toString.toUpper != "AT" then
    .assessed 150 "SteG Art. 23 Abs. 2 Bst. abis, Abs. 5 Bst. b; Finanzgesetz 2026 Art. 2 (LGBl. 2025 Nr. 556): Zuschlag 150 % for a non-resident's ordinary assessment"
  else if mode == "limited" || TaxKernel.K.«nonResident».bool raw || TaxKernel.K.«_liMunicipalLimited».bool raw then
    .unsupported "limited assessment: qualifying domestic income and competent municipality not determined (SteG Art. 75, 76, 101)"
  else if mode != "" && mode != "ordinary" then .unsupported "municipal assessment class not priced (SteG Art. 75-77)"
  else if present raw "municipalAllocation" || (!business.isEmpty && business != town) || (!region.isEmpty && region != town) then
    .unsupported "allocation or conflicting places: municipal shares not determined (SteG Art. 76-77)"
  else if (["municipality", "region", "businessMunicipality", "municipalAssessment"].any fun key =>
      present raw key && (household.str? key).isNone) then .unsupported "invalid municipal assessment or place (SteG Art. 75-77)"
  else match year, town with
    | "2026", "" => .assessed 150 "SteG Art. 75 Abs. 3 minimum 150 %, the rate every municipality verified for Steuerjahr 2026 set (ten of eleven; Triesenberg not read): municipality not given"
    | _, "" => .legacy
    | "2025", "schaan" => .assessed 150 "Schaan GR 281, 26.11.2025: 150% auf die Landessteuer für das Steuerjahr 2025"
    | "2025", "ruggell" => .assessed 160 "Ruggell GR 15/25, Gemeindefinanzen, 25.11.2025, Steuerjahr 2025"
    | "2025", "balzers" => .assessed 150 "Balzers GR 45/25 Traktandum 4, 26.11.2025, Steuerjahr 2025"
    | "2025", "eschen" => .assessed 160 "Eschen GR 16/25, 12.11.2025, Veranlagungsjahr 2025"
    | "2025", "vaduz" => .assessed 150 "Vaduz Voranschlag 2025, 06.11.2024"
    | "2026", "vaduz" => .assessed 150 "Vaduz Voranschlag 2026, 26.11.2025"
    | "2025", "planken" => .assessed 150 "Planken GRB 2025/238, 25.11.2025"
    | "2026", "eschen" => .assessed 150 "Eschen GR 15/26, 11.11.2026: 150 % for Veranlagungsjahr 2026"
    | "2026", "planken" => .assessed 150 "Planken GR 39, Beschluss 2026/339, 24.11.2026: 150 % for Steuerjahr 2026"
    | "2026", "balzers" => .assessed 150 "Balzers GR 61/26, 25.11.2026: 150 % for Steuerjahr 2026"
    | "2026", "gamprin" => .assessed 150 "Gamprin GR 15/26, 11.11.2026: 150 % for Steuerjahr 2026"
    | "2026", "mauren" => .assessed 150 "Mauren GR 64/26, 25.11.2026: 150 % for Steuerjahr 2026"
    | "2026", "ruggell" => .assessed 150 "Ruggell GR 15/26, 25.11.2026: 150 % for Steuerjahr 2026"
    | "2026", "schaan" => .assessed 150 "Schaan municipal tax page (read 3.12.2026): 150 %"
    | "2026", "schellenberg" => .assessed 150 "Schellenberg GR 11/26, 18.11.2026: Voranschlag 2027, 150 %"
    | "2026", "triesen" => .assessed 150 "Triesen GR 16/26, 17.11.2026: 150 % for Steuerjahr 2026"
    | _, _ => .unsupported "annual rate not established for this municipality (SteG Art. 75 Abs. 3)"

private def stateRappen (household : HouseholdLine) (result : Json) : Int :=
  let adults := household.adults
  let combined := household.married && adults.length == 2
  if combined || adults.length == 1 then
    let tariff := if combined then LiTax.tariffC else if household.childrenUnder 18 > 0 then LiTax.tariffB else LiTax.tariffA
    LiTax.tariffRp tariff (TaxKernel.K.«taxableIncome».int (result.getObjValD TaxKernel.K.«detail».name))
  else sumInts (adults.zipIdx.map fun (adult, index) =>
    let unit := { household with adults := [adult], children := if index == 0 then household.children else [] }
    let detail := Json.mkObj (LiTax.out unit).detail
    LiTax.tariffRp LiTax.tariffA (TaxKernel.K.«taxableIncome».int detail))

private def updatePit (result : Json) (amount : Int) (source : String) (unpriced : Bool) : Json :=
  let detail := result.getObjValD TaxKernel.K.«detail».name
  let note := ((TaxKernel.K.«note».str detail).splitOn "; Gemeindezuschlag").headD ""
  let reasons := (TaxKernel.K.«unsupported».arr result).filter fun value =>
    !(value.getStr?.toOption.getD "").startsWith "Gemeindezuschlag:"
  let reasons := if unpriced then reasons.push (.str ("Gemeindezuschlag: " ++ source)) else reasons
  let detail := ((detail.setObjVal! TaxKernel.K.«note».name (.str (note ++ "; Gemeindezuschlag: " ++ source))).setObjVal!
    TaxKernel.K.«municipalSource».name (.str source)).setObjVal! TaxKernel.K.«municipalUnpriced».name (toJson unpriced)
  ((result.setObjVal! TaxKernel.K.«localIncomeTax».name (toJson amount)).setObjVal! TaxKernel.K.«detail».name detail).setObjVal! TaxKernel.K.«unsupported».name (.arr reasons)

def wrap (model : GlobalModel) : GlobalModel :=
  { model with
    route := route model
    pit := fun args household =>
      let result := model.pit args household
      if TaxKernel.K.«payrollUnpriced».bool (result.getObjValD TaxKernel.K.«detail».name) || TaxKernel.K.«pensionUnpriced».bool (result.getObjValD TaxKernel.K.«detail».name) then result else
      match decideFor (toString model.year) household with
      | .legacy => result
      | .sourceOnly => updatePit result 0 "SteG Art. 75 Abs. 2: Steuerabzug nach Art. 25" false
      | .unsupported reason => updatePit result 0 reason true
      | .assessed percent source =>
        let detail := result.getObjValD TaxKernel.K.«detail».name
        let national := TaxKernel.K.«pensionStateRappen».int detail (TaxKernel.K.«payrollStateRappen».int detail (stateRappen household result))
        let amount := divR .halfUp (divR .halfUp (national * percent) 100) 100
        updatePit result amount ("SteG Art. 75 Abs. 3; " ++ source) false
    pitCharges := fun result =>
      let detail := result.getObjValD TaxKernel.K.«detail».name
      (model.pitCharges result).filterMap fun item =>
        if !item.isId legacyLocalIncomeTaxId || !present detail "municipalSource" then some item
        else if TaxKernel.K.«municipalUnpriced».bool detail then none
        else some { item with statute := TaxKernel.K.«municipalSource».str detail }
    unsupported := fun args entity => model.unsupported args entity ++
      (if entity.companyOnly then [] else match decideFor (toString model.year) (route model entity) with
        | .unsupported reason => ["Gemeindezuschlag: " ++ reason]
        | _ => []) }

end LiGlobal.Municipal
