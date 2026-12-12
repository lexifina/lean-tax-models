import MhGlobal.Y2026.RegisteredBusiness
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace MhGlobal.ServiceFees
open Lean TaxKernel TaxKernel.Global

inductive Treatment where
  | keep
  | rate (bp : Int) (statute : String) (other : String := "")
  | missing (reason : String)

def treatment (company record : Json) (later : Bool) : Treatment := Id.run do
  let state := (TaxKernel.K.«recipientState».str record).toUpper
  if state == "MH" then return .missing "MH recipient state conflicts with a payment to a nonresident"
  let facts := (record.getObjVal? TaxKernel.K.«mhServiceFacts».name).toOption.getD (Json.mkObj [])
  let treaty := TaxKernel.K.«treaty».bool record
  if !later then
    if treaty then return .missing "applicable agreement terms not supplied for the former services tax"
    if (company.getObjVal? TaxKernel.K.«resident».name).toOption.bind (fun value => value.getBool?.toOption) == some false &&
        TaxKernel.K.«payerPE».str facts != "MH" then return .missing "the nonresident payer is not identified as an MH client for these services under §117"
    return .keep
  if !facts.getObj?.isOk || ["recipientMHPE", "chapter7Exempt", "priorTaxYear"].any (fun key =>
      (facts.getObjVal? key).toOption.any fun value => !value.getBool?.isOk) then
    return .missing "invalid payment-specific statutory facts"
  if TaxKernel.K.«priorTaxYear».bool facts then return .missing "the relevant tax year began before commencement; assess under the former client and exemption provisions"
  if TaxKernel.K.«chapter7Exempt».bool facts then
    return .rate 0 "48 MIRC ch. 7 §§708(4)(a), 711, 748(2)–(3): this amount is legally exempt; no nonresident withholding"
  if TaxKernel.K.«recipientMHPE».bool facts then
    return .rate 0 "48 MIRC ch. 7 §708(4)(b): income attributable to the recipient's business through an MH permanent establishment is outside §708" "recipient's separate business assessment under §705 or §706 is not determined by this gross fee"
  let branch := TaxKernel.K.«payerPE».str facts
  if (facts.getObjVal? TaxKernel.K.«payerPE».name).isOk && !["MH", "foreign"].contains branch then
    return .missing "payer permanent-establishment attribution is not identified"
  if branch == "foreign" then return .missing "expense of the payer's foreign permanent establishment; no domestic fee withholding computed under §704(3)(h); other source connections not established"
  if treaty then return .missing "applicable agreement terms not supplied; no domestic rate substituted"
  if branch != "MH" && !TaxKernel.K.«resident».bool company then
    return .missing "resident payer or expense of a business through its MH permanent establishment not established"
  match TaxKernel.K.«serviceCategory».str record with
  | "management" => return .rate 1600 "48 MIRC ch. 7 §§702(nn), 704(3)(h), 708(1)–(3),(5), 743–744: managerial service, not wages; 16% of the gross fee withheld"
  | "professional" => return .rate 1000 "48 MIRC ch. 7 §§702(x), 704(3)(h), 708(1)–(3),(5), 743–744: professional or independent services other than management; 10% of the gross fee withheld"
  | _ => return .missing "fee not classified as managerial or non-managerial professional or independent services; no rate assumed"

def capitalKind (kind : IncomeKind) : Bool := kind == .interest || kind == .royalty

def capitalTreatment (company record : Json) (kind : IncomeKind) (later : Bool) : Treatment := Id.run do
  if !later || TaxKernel.K.«amount».int record <= 0 then return .keep
  if (TaxKernel.K.«recipientState».str record).toUpper == "MH" then
    return .missing "recipient state conflicts with a payment to a nonresident; no §708 amount determined"
  let facts := ((record.getObjVal? TaxKernel.K.«mhCapitalPaymentFacts».name).toOption.filter (· != Json.null)).getD (Json.mkObj [])
  if !facts.getObj?.isOk || ["recipientMHPE", "chapter7Exempt", "priorTaxYear"].any (fun key =>
      (facts.getObjVal? key).toOption.any fun value => !value.getBool?.isOk) then
    return .missing "invalid payment-specific statutory facts"
  if TaxKernel.K.«priorTaxYear».bool facts then
    return .missing "the relevant tax year began before §749(2) commencement; no chapter 7 withholding determined"
  let branch := TaxKernel.K.«payerPE».str facts
  if (facts.getObjVal? TaxKernel.K.«payerPE».name).isOk && !["MH", "foreign"].contains branch then
    return .missing "payer establishment attribution is not identified for this expense"
  let decision := TaxKernel.K.«interestDecision».str facts
  if (facts.getObjVal? TaxKernel.K.«interestDecision».name).isOk &&
      (kind != .interest || !["granted", "denied", "pending"].contains decision) then
    return .missing "the §711(1)(d) determination must concern interest on this borrowing, not a royalty"
  if decision == "granted" && jsonBool? company "resident" == some false then
    return .missing "claimed domestic-borrower determination conflicts with payer residence"
  if TaxKernel.K.«chapter7Exempt».bool facts || decision == "granted" then
    return .rate 0 "48 MIRC ch. 7 §§708(4)(a), 711, 748(2)–(3): established exemption of this payment; no nonresident withholding"
  if TaxKernel.K.«recipientMHPE».bool facts then
    return .rate 0 "48 MIRC ch. 7 §708(4)(b): this receipt is attributable to the nonresident's business through its MH permanent establishment; no §708 withholding" "separate business assessment under §705 or §706 is not determined by this receipt"
  if branch == "foreign" then return .missing "payer's foreign establishment expense does not establish MH source under §704(3)(h); other source connections not determined"
  if branch != "MH" && jsonBool? company "resident" != some true then
    return .missing "resident payer or attribution of this expense to its MH permanent establishment not established under §704(3)(h)"
  if (record.getObjVal? TaxKernel.K.«treaty».name).toOption.any (fun value => !value.getBool?.isOk) || TaxKernel.K.«treaty».bool record then
    return .missing "applicable agreement and rate not established; no treaty or domestic rate substituted"
  if decision == "pending" then
    return .rate 1000 "48 MIRC ch. 7 §§704(3)(h), 708(2)(b), 711(1)(d), 743: 10% of domestic-source gross interest; the exemption determination has not been granted" "pending application alone does not displace ordinary gross withholding"
  return .keep

def paymentTreatment (company record : Json) (kind : IncomeKind) (later : Bool) : Treatment :=
  if capitalKind kind then capitalTreatment company record kind later else treatment company record later

def replaceCharges (family : Family) (laterKey : Bool) : Family :=
  { family with run := fun args g prior => Id.run do
      let original := family.run args g prior
      if g.entity != .company || g.company.paymentsAbroad.isEmpty then return original
      let company := Y2026.RegisteredBusiness.detail g
      let records := TaxKernel.K.«paymentsAbroad».arr company
      let payments := g.company.paymentsAbroad.toArray
      let later := laterKey && eventDate g ≥ "2026-10-01"
      return original.zipIdx.filterMap fun (entry, index) => Id.run do
        let some payment := payments[index]? | return some entry
        if (payment.kind != .services && !capitalKind payment.kind) || entry.bearer != .withheld || entry.event != WhtRead.event index payment then return some entry
        match paymentTreatment company (records[index]?.getD Json.null) payment.kind later with
        | .keep => return some entry
        | .missing _ => return none
        | .rate rateBp statute _ =>
          let schedule : Wht := { name := entry.tax, rules := [{ kind := payment.kind, rateBp, statute }] }
          return some (schedule.chargeOf payment index) }

def notes (laterKey : Bool) (g : CanonGlobal) : List String := Id.run do
  if g.entity != .company then return []
  let company := Y2026.RegisteredBusiness.detail g
  let later := laterKey && eventDate g ≥ "2026-10-01"
  return (TaxKernel.K.«paymentsAbroad».arr company).toList.zipIdx.filterMap fun (record, index) => Id.run do
    let kind := (parsePayment record).kind
    if kind != .services && !capitalKind kind then return none
    let detail := match paymentTreatment company record kind later with
      | .keep => ""
      | .rate _ _ other => other
      | .missing reason => reason
    return if detail.isEmpty then none else some s!"{if kind == .services then "Service" else "Capital"} payment {index + 1}: {detail}."

def families25 := Corporate.families.map (replaceCharges · false)
def families26 := Y2026.RegisteredBusiness.grossFamilies.map (replaceCharges · true)

end MhGlobal.ServiceFees
