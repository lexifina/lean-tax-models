import R4Common.Dated
import TaxKernel.Global2.Records
import TaxKernel.Global2.MultiYear
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace SsGlobal.GovernmentContract
open Lean TaxKernel TaxKernel.Global

private def assessment (record : Json) (payment : Payment) (index : Nat) : Except String Charge := do
  match TaxKernel.K.«governmentInstitution».propVal record with
  | some (.bool true) => pure ()
  | some (.bool false) => throw "payer is outside the national government institution scope"
  | _ => throw "national government institution status required"
  let day := TaxKernel.K.«date».str record
  if (dateKey? day).isNone || (isoYmd? day).isNone then throw "valid payment date required"
  if day ≥ "2025-07-01" then throw "no enacted successor read from 1 July 2025"
  if day < "2025-01-01" then throw "payment before the verified model window"
  let resident ← match TaxKernel.K.«recipientResident».propVal record with
    | some (.bool value) => pure value
    | _ => throw "recipient tax residence required"
  let amount ← match TaxKernel.K.«amount».readNum record with
    | .num value => pure value
    | _ => throw "nonnegative payment amount required"
  let rate : Int := if resident then 15 else 20
  return charge (if payment.toCompany then .cit else .pit) "Withholding on national government contract payments"
    amount id (fun base => base * rate / 100) (event := WhtRead.event index payment) (bearer := .withheld)
    (statute := s!"Taxation Act 2009 ss. 92(f), 94(5), as inserted in 2016; Financial Act 2024/25 Schedule 1 replacement item 6: {rate}% of the contract payment (January–June 2025)")

private def assessments (global : CanonGlobal) : List (Nat × Except String Charge) :=
  if global.entity != .company then [] else
    let records := (R4.paymentRecords global).toArray
    global.company.paymentsAbroad.zipIdx.filterMap fun (payment, index) =>
      let record := records.getD index Json.null
      if TaxKernel.K.«kind».str record != "governmentContract" then none
      else some (index + 1, assessment record payment index)

private def family : Family :=
  { name := "Withholding on national government contract payments", covers := [],
    run := fun _ global _ => (assessments global).filterMap fun (_, result) => result.toOption }

private def withContract (model : GlobalModel) : GlobalModel :=
  { model with
    families := model.families ++ [family],
    unsupported := fun args global => model.unsupported args global ++ (assessments global).filterMap fun (index, result) =>
      match result with
      | .ok _ => none
      | .error reason => some s!"Government contract withholding: payment {index}: {reason} (grade C)" }

def dated (model : DatedModel) : DatedModel :=
  { model with base := withContract model.base, years := model.years.map withContract }


/- Financial Act 2024/25 Sch. 1 replacement item 6 (law/fa2425_sched1_ocr300_20261213.txt): "Government contract payment to a resident | 5% | 15%"
   (FY2024/25 column 15 %); non-resident 20 %. Payment 1,234,567: 15 % = 185,185.05 -> 185,185; 20 % = 246,913.4 -> 246,913. -/
-- provenance: statute (Financial Act 2024/25 Schedule 1 item 6, government contract payments)
#guard (match Lean.Json.parse "{\"governmentInstitution\":true,\"date\":\"2025-03-15\",\"recipientResident\":true,\"amount\":1234567}" with | .ok r => (assessment r default 1).toOption.map (·.due) | .error _ => none) == some 185185
#guard (match Lean.Json.parse "{\"governmentInstitution\":true,\"date\":\"2025-03-15\",\"recipientResident\":false,\"amount\":1234567}" with | .ok r => (assessment r default 1).toOption.map (·.due) | .error _ => none) == some 246913

end SsGlobal.GovernmentContract
