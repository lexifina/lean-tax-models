import TdGlobal.Corporate
import TdGlobal.OutboundDividend
import TdGlobal.Social
import TdGlobal.Other
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TdGlobal.ChargeIds

namespace TdGlobal.NewEnterprise
open Lean TaxKernel TaxKernel.Global

private inductive Treatment where
  | ordinary | qualifying | unresolved (reason : String)

private def formedYear (text : String) : Option Nat := do
  let [ys, ms, ds] := text.splitOn "-" | none
  if ys.length != 4 || ms.length != 2 || ds.length != 2 then none else
    let year ← ys.toNat?
    let month ← ms.toNat?
    let day ← ds.toNat?
    let lengths := [31, if isLeapYear year then 29 else 28, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31]
    if year > 0 && month > 0 && month ≤ 12 && day > 0 && day ≤ lengths.getD (month - 1) 0 then some year else none

private def listed (year : Nat) (activity : String) :=
  ["agriculture", "agroIndustry", "marketGardening", "livestock", "renewableEnergy", "informationAndCommunicationTechnology"].contains activity ||
    (year == 2026 && ["audiovisual", "cinema", "publishing", "music", "visualArts", "design", "architecture", "videoGames"].contains activity)

private def treatment (year : Nat) (g : CanonGlobal) : Treatment := Id.run do
  if g.entity != .company then return .ordinary
  let co := R4.companyJson g
  let registered := (TaxKernel.K.«incorporatedIn».str co).toUpper
  let sectors := (companySectors g).getD []
  let relevant := sectors.any (listed year)
  if OutboundDividend.foreignState registered then return .ordinary
  if (co.getObjVal? TaxKernel.K.«priorNewEnterpriseRelief».name).isOk && TaxKernel.K.«priorNewEnterpriseRelief».optBool co != some false then
    return .unresolved "earlier beneficiary: remaining period and DGI decision not determined"
  if !relevant && !(co.getObjVal? TaxKernel.K.«incorporated».name).isOk then return .ordinary
  let formed := formedYear (TaxKernel.K.«incorporated».str co)
  if formed.any (· < 2024) then return .ordinary
  let sectorField := (co.getObjVal? TaxKernel.K.«sector».name).toOption.getD .null
  if let .arr entries := sectorField then
    if entries.any (fun value => !value.getStr?.isOk) then return .unresolved "malformed activity list"
  let outside := fun (sector : String) => ["commercialTrading", "bank", "insurer", "petroleum", "mining", "shipping"].contains sector || (year == 2025 && listed 2026 sector && !listed 2025 sector)
  if !sectors.isEmpty && sectors.all outside then return .ordinary
  if registered != "TD" then return .unresolved "formation under Chadian law not established"
  let some first := formed | return .unresolved "creation date not established"
  if first > year then return .unresolved "formation date after assessment year"
  if first + 10 ≤ year then return .ordinary
  if (co.getObjVal? TaxKernel.K.«continuedTo».name).isOk || ((co.getObjVal? TaxKernel.K.«formationKind».name).isOk && TaxKernel.K.«formationKind».str co != "newEntity") then
    return .unresolved "continuation or reorganisation is not evidence of a newly created entity"
  if !relevant || !sectors.all (listed year) then return .unresolved "mixed or insufficiently specified activities; allocation not verified"
  return .qualifying

def ordinaryCompany (year : Nat) (g : CanonGlobal) : Bool :=
  match treatment year g with
  | .ordinary => true
  | _ => false

private def cite := "LF 2026 art. 6 (LF 2020 art. 14 modifié par LF 2024 art. 6; ancien/nouveau); circulaire DGI 001/2024 §§12–18, entreprise nouvelle de droit tchadien."

private def payrollFamily (name : String) := name == TdGlobal.taxeForfaitaire.name || name == TdGlobal.taxeApprentissage.name

private def eligiblePart (name : String) (entry : Charge) :=
  -- L057 (reviewer D13): the corporate family's annual CIT charge by its typed id (citR's chargeId; the family's other charges
  -- are withheld), not by oecd / bearer / event "year"
  payrollFamily name || (name == TdGlobal.corporate.name && entry.isId TdGlobal.ChargeIds.ImpotSurLesSocietes) ||
    (name == TdGlobal.patente.name && (entry.isId R4.Licence.fixedId || entry.isId R4.Licence.centimesId))

private def industryOrEnergy (sector : String) := ["localProductProcessing", "energy", "renewableEnergy", "greenHydrogen", "thermalPower"].contains sector

def profitRegime (g : CanonGlobal) : CorpRegime :=
  if ((companySectors g).getD []).any industryOrEnergy then { TdGlobal.citR with sched := Schedule.flat 2500 } else TdGlobal.citR

def outsideOrdinary (g : CanonGlobal) : Bool := Id.run do
  if g.entity != .company then return false
  let co := R4.companyJson g
  let has := fun key => (co.getObjVal? key).isOk
  let sectors := (companySectors g).getD []
  if has "sector" then
    let field := (co.getObjVal? TaxKernel.K.«sector».name).toOption.getD .null
    if sectors.isEmpty || sectors.any String.isEmpty || (field.getArr?.toOption.any (·.any (fun item => !item.getStr?.isOk))) then return true
  if sectors.any industryOrEnergy && !sectors.all industryOrEnergy then return true
  let ordinary := ["general", "commercialTrading", "bank", "telecom", "tourism", "shipping", "agriculture", "marketGardening", "livestock", "informationAndCommunicationTechnology", "audiovisual", "cinema", "publishing", "music", "visualArts", "design", "architecture", "videoGames"]
  if !sectors.all (fun tag => industryOrEnergy tag || ordinary.contains tag) then return true
  if has "profitRegime" && !["real", "simplified", "RRN", "RSI"].contains (TaxKernel.K.«profitRegime».str co) then return true
  if has "legalForm" && !["SA", "SARL", "SCA", "société anonyme", "société à responsabilité limitée"].contains (TaxKernel.K.«legalForm».str co) then return true
  if ["specialTaxConvention", "tdZesDeveloper", "minimumTaxExempt", "corporateTaxExempt"].any (fun key => has key && optBoolField co key != some false) then return true
  return (has "taxResidenceCountry" && (TaxKernel.K.«taxResidenceCountry».str co).toUpper != "TD") || g.company.turnover < 0

private def profitTax (co : Company) : Option Int := do
  let regime := TdGlobal.citR
  let taxable := regime.taxableProfit co
  if taxable % 20000 != 0 then none else
    let schedule := if regime.isSmall co then regime.smallSched else regime.sched
    let reduced := taxable / 2
    let floor := taxable * 15 / 100
    let regular := fun value => max floor (schedule.tax regime.round value)
    let due := regular reduced
    if regular (reduced / 20000 * 20000) == due then some due else none

private def wrap (year : Nat) (original : Family) : Family :=
  if !payrollFamily original.name && !original.isFamily TdGlobal.corporate && !original.isFamily TdGlobal.patente then original else
    { original with
      run := fun args g previous =>
        let prior := original.run args g previous
        match treatment year g with
        | .ordinary =>
          if !original.isFamily TdGlobal.corporate then prior else if outsideOrdinary g then prior.filter (fun entry => !eligiblePart original.name entry)
          else prior.map fun entry =>
            if !eligiblePart original.name entry then entry else if ((companySectors g).getD []).any industryOrEnergy then
              R4.citCharge (profitRegime g) TdGlobal.minT g.company "CGI art. 144 : IS ramené à 25 % ; circulaire 001/2024 §§6–7 : transformation industrielle de produits locaux ou énergie ; CGI arts. 143 et 149–152." (step := 20000)
            else if year == 2026 then { entry with statute := (entry.statute.splitOn "; 2026:").head! ++ "; LF 2026 arts. 1er et 85 : maintien de l’IS ordinaire et du minimum fiscal." } else entry
        | .unresolved _ => prior.filter fun entry => !eligiblePart original.name entry
        | .qualifying => prior.filterMap fun entry =>
          if !eligiblePart original.name entry then some entry else
            if original.isFamily TdGlobal.corporate then
              let taxable := TdGlobal.citR.taxableProfit g.company
              (profitTax g.company).map fun due => charge .cit entry.tax (chargeId := entry.chargeId) entry.base (fun _ => taxable / 2) (fun _ => due) (statute := cite)
            else some { entry with base := if entry.isId R4.Licence.centimesId then 0 else entry.base, relieved := 0, gross := 0, credit := 0, due := 0, statute := cite } }

private inductive PayerRule where
  | ordinary | embassy | domesticService | unresolved
  deriving BEq

private def payerRule (year : Nat) (row : Json) (aggregate : Bool) : PayerRule := Id.run do
  let val := fun key => (row.getObjVal? key).toOption
  let same := fun key expected => (val key).all (· == expected)
  let kind := TaxKernel.K.«employerKind».str row
  let form := if aggregate then TaxKernel.K.«legalForm».str row else TaxKernel.K.«employerLegalForm».str row
  let embassy := kind == "foreignEmbassy" || form == "foreignEmbassy"
  let servant := TaxKernel.K.«workerKind».str row == "domesticServant"
  if !embassy && !servant then return .ordinary
  if !(same "payrollYear" (toJson year)) || !(same "currency" (.str "XAF")) ||
      !(same "multipleEmployers" (.bool false)) || (val "employers").isSome ||
      !["workCountry", "payrollCountry"].all (fun key => (val key).isNone || (strField row key).toUpper == "TD") ||
      !["financiallyAutonomousStateBody", "stateParticipation", "regie"].all (fun key => same key (.bool false)) then return .unresolved
  if embassy then
    if !(same "employerKind" (.str "foreignEmbassy")) || !(same (if aggregate then "legalForm" else "employerLegalForm") (.str "foreignEmbassy")) ||
        !(same "directPayrollPayer" (.bool true)) || !(same "employmentAgency" (.bool false)) ||
        ((val "sendingState").isSome && !OutboundDividend.foreignState (TaxKernel.K.«sendingState».str row).toUpper) ||
        ((val "missionHostCountry").isSome && (TaxKernel.K.«missionHostCountry».str row).toUpper != "TD") then return .unresolved
    return .embassy
  if aggregate || !(same "directPayrollPayer" (.bool true)) || !(same "employmentAgency" (.bool false)) then return .unresolved
  match (val "wagesInBusinessOverheads") with
  | some (.bool true) => return .ordinary
  | some (.bool false) => return .domesticService
  | _ => return .unresolved

private def payerEvents (year : Nat) (g : CanonGlobal) : List (String × PayerRule) := Id.run do
  let checked := fun row aggregate =>
    let rule := payerRule year row aggregate
    if rule != .ordinary && ((g.raw.getObjVal? TaxKernel.K.«currency».name).toOption.any (· != .str "XAF") ||
        (g.entity == .household && (g.household.raw.getObjVal? TaxKernel.K.«currency».name).toOption.any (· != .str "XAF"))) then PayerRule.unresolved else rule
  if g.entity == .company then
    if g.company.payroll ≤ 0 then return []
    return [("payroll", checked (R4.companyJson g) true)]
  if g.entity != .household then return []
  let adults := TaxKernel.K.«adults».arr g.household.raw
  return g.household.adults.zipIdx.filterMap fun (adult, index) =>
    if adult.wages ≤ 0 then none else some (s!"adult {index+1}", checked (adults[index]?.getD .null) false)

private def retirementPayerCharge (year : Nat) (entity : CanonGlobal) : List Charge := Id.run do
  if entity.entity != .household then return []
  let [beneficiary] := entity.household.adults | return []
  let [person] := (TaxKernel.K.«adults».arr entity.household.raw).toList | return []
  if beneficiary.pension ≤ 0 || TaxKernel.K.«pensionKind».str person != "retirement" then return []
  let facts := [person, entity.household.raw, entity.raw]
  let values := fun key => facts.filterMap fun row => (row.getObjVal? key).toOption
  let agrees := fun key value => (values key).all (· == value)
  let confirms := fun key value => (values key).contains value && agrees key value
  if !(confirms "payerType" (.str "private")) || !(confirms "payerExempt" (.bool false)) ||
      !(agrees "payerCountry" (.str "TD")) || !(agrees "payrollCountry" (.str "TD")) ||
      !(agrees "currency" (.str "XAF")) || !(agrees "pensionYear" (toJson year)) ||
      !(agrees "pensionPaid" (.bool true)) || !(agrees "pensionGross" (.bool true)) ||
      !(agrees "payerWhollySubsidised" (.bool false)) || !(agrees "multiplePayers" (.bool false)) then return []
  -- CGI arts. 187–190 : pensions de retraite versées ; « 7,5 % du montant brut des sommes imposables ».
  return [charge .payroll "Taxe forfaitaire due par les employeurs (7,5 %)" beneficiary.pension id
    (fun amount => divR .down (750 * pos amount) BP) (event := "pension de retraite") (bearer := .employer)
    (level := .central) (statute := "CGI arts. 187, 188, 189 1° et 190 : taxe à la charge du payeur sur la pension brute de retraite versée.")]

private def payerFamily (year : Nat) (family : Family) : Family :=
  if !family.isFamily TdGlobal.taxeForfaitaire then family else
    { family with run := fun args g previous =>
      let events := payerEvents year g
      let wages := (family.run args g previous).filterMap fun entry =>
        match events.lookup entry.event with
        | some .unresolved => none
        | some .embassy | some .domesticService =>
          some { entry with relieved := 0, gross := 0, credit := 0, due := 0, statute := "CGI arts. 187–190, art. 188 I, 5° et 9° : ambassades étrangères ; gens de maison hors frais généraux des entreprises. Taxe forfaitaire de l’employeur uniquement." }
        | _ => some entry
      wages ++ retirementPayerCharge year g }

def attach (year : Nat) (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families.map (fun family => payerFamily year (wrap year family))
    unsupported := fun args g => model.unsupported args g ++ ((payerEvents year g).filterMap fun (event, rule) =>
      if rule == .unresolved then some s!"CGI art. 188: {event}: flat employer tax not assessed; payer, domestic employment, business-expense allocation or payroll scope unresolved." else none) ++ (match treatment year g with
      | .ordinary => if outsideOrdinary g then ["CGI arts. 130, 132, 143–144 et 149–152 : ordinary annual IS/IMF not determined for the stated company, activity, regime or receipts. No exemption or special tariff inferred."] else []
      | .unresolved reason => [s!"LF art. 6: {reason}; affected CIT, fiscal payroll and fixed licence components not priced (grade C)."]
      | .qualifying => (if (profitTax g.company).isNone then ["LF art. 6: pre-abatement 20,000 base or interaction of rounding with the statutory 15% minimum unresolved; CIT not priced (grade C)."] else []) ++
          ["LF art. 6: relief limited to identified components. CNPS employer contributions, separate ONASA/TVLP and withholding not exempted here; registration duties and specific VAT acquisitions not assessed by this rule."]) }

end TdGlobal.NewEnterprise
