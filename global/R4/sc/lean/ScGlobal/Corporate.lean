import R4Common
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Seychelles 2025: corporate income tax (1200) and withholding (generated from `R4/specs/sc.json`)

Pass 10: official instruments from the Seychelles Revenue Commission legislation page (src.gov.sc / staging.src.gov.sc `wp-content/uploads/...`, links listed in `world/B09-southern-africa/sc/law/leg.html`), saved in `R4/fetch/sc10/` (SHA256SUMS; Business Tax schedule amendments in `R4/fetch/sc10/bt/`). Scanned gazettes were OCRed (tesseract eng; the VAT Act 2010 scan is landscape with one page per half: `tools/ocr10_halves.sh`) or read on the page image (S.I. 27 of 2010).

S.I. 108 of 2021 reg. 2 (in operation 1 January 2022) substitutes Item 1 (a) and (b) of the First Schedule to the Business Tax Act (rates on taxable income under section 6): an entity, government body or trustee under section 40 (5) pays "15% on the first SCR 1,000,000 of taxable income" and 25 % on the remainder; any other person 0 % up to SCR 102,666, 15 % from SCR 102,666 to SCR 1,000,000 and 25 % above; Items 1 (d) and 4 are repealed. Later First Schedule amendments: S.I. 107 of 2024 (interest withholding tables, items 3 (e) and 5 (2)).

S.I. 27 of 2010 (First Schedule substituted), item 3 (read on the page image): "The rate of business tax payable by a non-resident person under section 8 (a) in the case of a dividend, royalty, natural resource amount or technical service fee is 15%; (b) in the case of an insurance premium is 5%; or (c) in the case of interest, the rates shall be as follows— ..." S.I. 66 of 2012 reg. 2 (e): "by repealing in item 3(a) the figure '15%;' and inserting between item (a) and (b) the following— (i) 15%; or (ii) The rate applicable under a taxation agreement ...". S.I. 107 of 2024 (from 1 January 2025) substitutes the table under item 3 (e): "Interest payment by a person being a non-financial institution to a person not being a financial institution 15%" (current account 5 %, fixed deposit 0 % individuals / 5 % otherwise, savings 0 %, government securities 0 %).
-/

namespace ScGlobal
open TaxKernel TaxKernel.Global

def citR : CorpRegime :=
  { name := "Business tax (entities)", sched := (Schedule.ofUpper [(1000000, 1500)] 2500), lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citR_valid : TaxKernel.Global.CorpRegime.wf citR = true := by decide

def minT : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citR minT { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 2400249
#guard R4.corpTax citR minT { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citR minT { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 0
#guard R4.corpTax citR minT { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 150000
#guard R4.corpTax citR minT { profit := 999999, turnover := 10000000, lossesForward := 0 } 1 == 149999
#guard R4.corpTax citR minT { profit := 1000777, turnover := 10000000, lossesForward := 0 } 1 == 150194
def citS0 : CorpRegime :=
  { name := "Business tax (entities)", sched := (Schedule.ofUpper [(1000000, 2500)] 3300), lossFull := -1, lossExcessBp := 10000 }

-- provenance: property (well-formedness of the parameter record)
theorem citS0_valid : TaxKernel.Global.CorpRegime.wf citS0 = true := by decide

def minS0 : R4.MinTax := { bp := 0, fixed := 0, floor := 0, cap := -1, onAssets := false }
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard R4.corpTax citS0 minS0 { profit := 10000999, turnover := 100000000, lossesForward := 0 } 1 == 3220329
#guard R4.corpTax citS0 minS0 { profit := 0, turnover := 1000000000, lossesForward := 0 } 1 == 0
#guard R4.corpTax citS0 minS0 { profit := 5000000, turnover := 20000000, lossesForward := 30000000 } 1 == 0
#guard R4.corpTax citS0 minS0 { profit := 1000000, turnover := 400000000, lossesForward := 0 } 1 == 250000
#guard R4.corpTax citS0 minS0 { profit := 999999, turnover := 10000000, lossesForward := 0 } 1 == 249999
#guard R4.corpTax citS0 minS0 { profit := 1000777, turnover := 10000000, lossesForward := 0 } 1 == 250256
/-- CIT by `company.sector` (kernel 2.5.0 `SectorCorp`): a company whose sector is given and in none of the rules is under the
general rule; an absent sector: `general` (declared here). -/
def citSec : SectorCorp :=
  { general := { regime := citR }, statute := "Business Tax Act 2009 (Cap 20) s. 6 and First Schedule item 1 (a) as substituted by the Business Tax (Amendment of Schedules) Regulations 2021 (S.I. 108 of 2021, from 1 Jan 2022): entities 15 % on the first SCR 1,000,000 of taxable income and 25 % on the remainder [text version: the Act and regulations as published, with the S.I. listed (to S.I. 107 of 2024, in force 1 January 2025)]", ifAbsent := .general,
    bySector := [{ sectors := ["telecom", "bank", "insurer", "alcoholManufacturing", "tobaccoManufacturing"], rule := { regime := citS0 }, statute := "Business Tax Act First Schedule item 1 (c) as added by S.I. 66 of 2012 (telecommunications service providers, banks, insurance companies, alcohol and tobacco manufacturers: 25 % on the first SCR 1,000,000, 33 % on the remainder); not repealed by S.I. 108 of 2021" }] }

/-- The minimum tax that goes with the rule `citSec.pick` chose (the rules are told apart by their provision). -/
def citMinFor (st : String) : R4.MinTax :=
  if st == "Business Tax Act First Schedule item 1 (c) as added by S.I. 66 of 2012 (telecommunications service providers, banks, insurance companies, alcohol and tobacco manufacturers: 25 % on the first SCR 1,000,000, 33 % on the remainder); not repealed by S.I. 108 of 2021" then minS0 else minT

def citSecCharges (g : CanonGlobal) : List Charge :=
  match citSec.pick g with
  | some (r, st) => [R4.citCharge r.regime (citMinFor st) g.company st (step := 1)]
  | none => []
def citSecT0 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"s18-sc-bank\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"turnover\": 30000000, \"profit\": 3000000, \"lossesForward\": 0, \"sector\": \"bank\"}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges citSecT0).map (·.due)) == [910000]
def citSecT1 : CanonGlobal :=
  match Lean.Json.parse "{\"id\": \"s18-sc-none\", \"schema\": \"global/2.0\", \"entity\": \"company\", \"company\": {\"turnover\": 30000000, \"profit\": 3000000, \"lossesForward\": 0}}" with
  | .ok j => (match parseGlobal j with | .ok g => g | .error _ => default)
  | .error _ => default
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard ((citSecCharges citSecT1).map (·.due)) == [650000]
def whtR : Wht :=
  { name := "Business tax on payments to non-residents (s. 8)",
    rules := [{ kind := .dividend, rateBp := 1500, statute := "First Schedule item 3 (a) (i): 15 %" },
              { kind := .royalty, rateBp := 1500, statute := "First Schedule item 3 (a) (i): 15 %" },
              { kind := .services, rateBp := 1500, statute := "First Schedule item 3 (a) (i): technical service fee 15 %" },
              { kind := .interest, rateBp := 1500, statute := "First Schedule item 3 (e) table (S.I. 107 of 2024): interest paid by a non-financial institution to a person not being a financial institution 15 %" }] }

-- provenance: property (well-formedness of the parameter record)
theorem whtR_valid : TaxKernel.Global.Wht.wf whtR = true := by decide
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard whtR.amount { kind := .dividend, amount := 1000000 } == 150000
#guard whtR.amount { kind := .royalty, amount := 1000000 } == 150000
#guard whtR.amount { kind := .services, amount := 1000000 } == 150000
#guard whtR.amount { kind := .interest, amount := 1000000 } == 150000
inductive ServiceTreatment where
  | ordinary
  | interestRate (rate : Int) (citation : String)
  | managerial
  | excluded (citation : String)
  | unresolved (reason : String)

def serviceTreatment (payment : Payment) (row : Lean.Json) : ServiceTreatment := Id.run do
  if payment.kind != .services then return .ordinary
  let facts := (row.getObjVal? TaxKernel.K.«scServiceFacts».name).toOption.getD .null
  let keys := ["payerFinancialInstitutionOperatingInSC", "recipientSCPEIncome", "exemptIncome",
    "residentPayerForeignPEExpense"]
  if facts != .null && (!facts.getObj?.isOk || keys.any (fun key =>
      match facts.getObjVal? key with
      | .ok value => !value.getBool?.isOk
      | .error _ => false)) then
    return .unresolved "SC service payment facts require boolean values in an object"
  if TaxKernel.K.«exemptIncome@flag».bool facts then
    return .excluded "Business Tax Act 2009 s. 8(2)(a): exempt income is outside gross nonresident tax; s. 66(1)."
  if TaxKernel.K.«recipientSCPEIncome».bool facts then
    return .excluded "Business Tax Act 2009 s. 8(2)(b), as corrected by Act 14/2012 s. 2(b): income attributable to the nonresident's Seychelles PE is taxable under s. 6, not s. 8; s. 66(1)."
  let category := TaxKernel.K.«serviceCategory».str row
  if TaxKernel.K.«residentPayerForeignPEExpense».bool facts then
    if !["management", "technical", "consulting"].contains category then
      return .unresolved "foreign PE expense: nature and source of the consideration not established"
    match TaxKernel.K.«workLocation».str facts with
    | "outsideSC" => return .excluded "Business Tax Act 2009 ss. 5(3)(a), (d)(i), 8 and 66: service performed wholly outside Seychelles, expense of the resident payer's foreign permanent establishment."
    | "SC" => pure ()
    | _ => return .unresolved "foreign PE expense: source not established; state where the service was performed or separate mixed payments"
  let payerStatus := (facts.getObjVal? TaxKernel.K.«payerFinancialInstitutionOperatingInSC».name).toOption.bind
    (fun value => value.getBool?.toOption)
  if category == "management" then
    return match payerStatus with
      | some true => .managerial
      | some false => .ordinary
      | none => .unresolved "management fee: whether the payer is a financial institution operating in Seychelles is not stated (First Schedule item 3; S.I. 92/2010 reg. 2(b))"
  if payerStatus == some true && !["technical", "consulting"].contains category then
    return .unresolved "service paid by a financial institution operating in Seychelles: managerial or other technical consideration not identified (S.I. 92/2010 reg. 2(b))"
  return .ordinary

/-- S.I. 107/2024 reg. 2 table (First Schedule item 3(e)): "Current account 5%", "Call deposit 5%". -/
def depositCurrentBp : Int := 500
/-- S.I. 107/2024 reg. 2 table: "Fixed deposit ... 0% on individuals; 5% otherwise" (the 5 % branch). -/
def depositFixedOtherBp : Int := 500

def depositTreatment (g : CanonGlobal) (payment : Payment) (row : Lean.Json) : ServiceTreatment := Id.run do
  if payment.kind != .interest then return serviceTreatment payment row
  let company := (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null
  let bank := TaxKernel.K.«sector».str company == "bank"
  let facts := (row.getObjVal? TaxKernel.K.«scInterestFacts».name).toOption.getD .null
  let flags := ["recipientBank", "recipientSCPEIncome", "exemptIncome", "residentPayerForeignPEExpense"]
  if facts != .null && (!facts.getObj?.isOk || flags.any (fun key =>
      match facts.getObjVal? key with
      | .ok value => !value.getBool?.isOk
      | .error _ => false)) then
    return .unresolved "interest facts must be an object with boolean status fields"
  if TaxKernel.K.«exemptIncome@flag».bool facts || TaxKernel.K.«recipientSCPEIncome».bool facts then
    return .interestRate 0 "Business Tax Act 2009 s. 8(2)(a),(b) and s. 66: exempt income or income attributable to the recipient's Seychelles permanent establishment is outside final gross withholding."
  if TaxKernel.K.«residentPayerForeignPEExpense».bool facts then
    return .unresolved "expense of a foreign permanent establishment: source must be determined separately under s. 5"
  let product := (facts.getObjVal? TaxKernel.K.«instrument».name).toOption
  let holder := (facts.getObjVal? TaxKernel.K.«recipientBank».name).toOption.bind (fun value => value.getBool?.toOption)
  if !bank && product.isNone && holder != some true then
    return .ordinary
  if let .ok source := row.getObjVal? TaxKernel.K.«sourceCountry».name then
    if source.getStr?.toOption != some "SC" then
      return .unresolved "interest source outside the established Seychelles-source deposit model"
  if !bank then return .unresolved "bank instrument or bank recipient outside the identified bank-payer scope"
  if let .ok value := row.getObjVal? TaxKernel.K.«toCompany».name then
    if !value.getBool?.isOk then return .unresolved "recipient type is not boolean"
  let name := TaxKernel.K.«instrument».str facts
  if product.isSome && !["currentAccount", "fixedDeposit", "savingsAccount", "callDeposit", "interbankLoan"].contains name then
    return .unresolved "interest instrument not identified in the nonresident deposit table"
  if holder == some true then
    if !payment.toCompany then return .unresolved "individual payee conflicts with bank status"
    if product.isNone || name == "interbankLoan" then
      return .interestRate 0 "First Schedule item 3(e), S.I. 107/2024 reg. 2: Bank to Bank, 0%."
    return .unresolved "bank customer's deposit: overlapping bank and deposit classifications not determined"
  if name == "savingsAccount" then
    return .interestRate 0 "First Schedule item 3(e), S.I. 107/2024 reg. 2: Savings account, 0%."
  if payment.toCompany && holder.isNone then
    return .unresolved "nonresident company: bank status and nature of interest not fully established"
  if name == "fixedDeposit" then
    if !(row.getObjVal? TaxKernel.K.«toCompany».name).isOk then return .unresolved "fixed deposit: individual or corporate recipient not stated"
    return .interestRate (if payment.toCompany then depositFixedOtherBp else 0) "First Schedule item 3(e), S.I. 107/2024 reg. 2: Fixed deposit (in Seychelles Rupees or any other foreign currency), 0% on individuals; 5% otherwise."
  if name == "currentAccount" || name == "callDeposit" then
    return .interestRate depositCurrentBp "First Schedule item 3(e), S.I. 107/2024 reg. 2: Current account 5%; Call deposit 5%."
  return .unresolved "bank payer: the nonresident interest instrument and corresponding table row are not established"


def scServiceRows (g : CanonGlobal) : Array Lean.Json :=
  arrField ((g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD .null) "paymentsAbroad"

def scWithholding (g : CanonGlobal) : List Charge :=
  let rows := scServiceRows g
  g.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
    match depositTreatment g payment (rows[index]?.getD .null) with
    | .interestRate rate citation => some (({ whtR with rules := [{ kind := .interest, rateBp := rate, statute := citation }] } : Wht).chargeOf payment index)
    | .ordinary => some (whtR.chargeOf payment index)
    | .unresolved _ => none
    | .excluded citation => some (({ whtR with rules := [WhtRule.zero .services citation] } : Wht).chargeOf payment index)
    | .managerial => some (({ whtR with rules := [{ kind := .services, rateBp := 3300, statute := "Business Tax Act 2009 ss. 8 and 66, First Schedule item 3, S.I. 92/2010 reg. 2(b)(ii), effective 1 January 2011: managerial fees payable to a non-resident by a financial institution operating in Seychelles, 33% of gross. Both 2025 and 2026." }] } : Wht).chargeOf payment index)

-- O8b pins
-- provenance: statute (Business Tax Act 2009 First Schedule item 3, S.I. 92/2010 reg. 2(b)(ii): managerial fees paid to a non-resident by a financial institution operating in Seychelles, 33 %: 1,234,567 x 33 % = 407,407.11 -> 407,407)
#guard (match Lean.Json.parse "{\"id\":\"t\",\"schema\":\"global/2.0\",\"year\":2026,\"entity\":\"company\",\"company\":{\"profit\":0,\"turnover\":0,\"paymentsAbroad\":[{\"kind\":\"services\",\"amount\":1234567,\"serviceCategory\":\"management\",\"scServiceFacts\":{\"payerFinancialInstitutionOperatingInSC\":true}}]}}" with
  | .ok j => (match TaxKernel.Global.parseGlobal j with
    | .ok g => (scWithholding g).map (·.due) == [407407]
    | .error _ => false)
  | .error _ => false)

def scServiceNotes (g : CanonGlobal) : List String :=
  let rows := scServiceRows g
  g.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
    match depositTreatment g payment (rows[index]?.getD .null) with
    | .unresolved reason => some s!"payment {index + 1}: {reason}; gross {if payment.kind == .interest then "interest" else "service"} withholding not computed"
    | _ => none


def corporate : Family :=
  { name := "1200 Business tax (entities)", covers := [.cit],
    run := fun _ g _ => if g.entity != .company then [] else citSecCharges g ++ scWithholding g }

def corporateNotes (g : CanonGlobal) : List String :=
  if g.entity != .company then [] else
  ["item 1 (c) by company.sector (S.I. 66 of 2012; S.I. 108 of 2021 replaced items 1 (a)-(b) and repealed 1 (d), not 1 (c)): 'telecom', 'bank', 'insurer', 'alcoholManufacturing', 'tobaccoManufacturing' 25 % on the first SCR 1,000,000 and 33 % on the remainder; another sector or none given: item 1 (a) (declared)", "corporate social responsibility tax and tourism marketing tax (0.5 % of turnover, Seventh Schedule) are separate levies, not modelled here", "only technical service fees as defined in s. 2 (including management) are within s. 8 among service payments; for management the ordinary or financial-institution rate depends on the payer's operating status (First Schedule item 3; S.I. 92/2010)", "treaty rates (item 3 (a) (ii)) not applied (statutory rates)", "S.I. 16 of 2013 and S.I. 63 of 2010 could not be read (rotated scans); S.I. 38 of 2013, which amends S.I. 16 of 2013, concerns the corporate social responsibility tax"] ++ scServiceNotes g ++ citSec.notes "Business tax (entities)" g ++ citSec.unknown "Business tax (entities)" g

end ScGlobal
