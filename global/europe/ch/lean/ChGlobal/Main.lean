import ChGlobal.Model
import ChGlobal.Y2026.Model
import ChGlobal.CxeConcepts
import ChGlobal.HouseholdConcepts
import ChGlobal.Social
import ChGlobal.Wealth
import ChGlobal.MF
import TaxKernel.Keys
import TaxKernel.KeyRead
-- statutory corrections (cover/MF): ChGlobal.MF.dated wraps ChGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (ChGlobal.HouseholdConcepts.dated (ChGlobal.CxeConcepts.wrapD ChGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

/- `chglobal`: without `--global` exactly the 1.x exe; with `--global` kernel 2.0. -/
-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain ChGlobal.model args
namespace ChGlobal
open Lean TaxKernel TaxKernel.Global

/-- DBG17(1), official 2025/2026: "Steuerbar sind alle Einkünfte ...
Arbeitsverhältnis". BVG1(2): "darf das AHV-beitragspflichtige Einkommen
nicht übersteigen". A missing funding/receipt fact gives a computed subtotal,
not a complete assessment. Confirmed actual remuneration is unchanged.
Held official DBG2026 PDF, version2026-01-01, SHA256
36fd1db1b4176230e19ea1ebe4241704155caa8fbcb93d2ff553e13613c90279:
https://www.fedlex.admin.ch/filestore/fedlex.data.admin.ch/eli/cc/1991/1184_1184_1184/20260101/de/pdf-a/fedlex-data-admin-ch-eli-cc-1991-1184_1184_1184-20260101-de-pdf-a.pdf
Separate2025 DBG/BVG versions, original quotes, URLs and hashes:
ownch/X5817f1aa_LAW.md. No annual amount is changed. -/
def pensionAssessmentLine (dm : DatedModel) (args : List String)
    (lawDate : Option String) (line : String) : String :=
  let answer := yearsLine dm.base dm.forYear args lawDate line
  match Json.parse line, Json.parse answer with
  | .ok input, .ok output =>
    match parseGlobal input with
    | .ok g =>
      let notes := HouseholdConcepts.employerPensionFundingNotes g
      let pensionIssues := notes.map fun note => Json.mkObj [
        ("code", Json.str "employer_pension_funding_unresolved"),
        ("inputField", Json.str "employerPensionContribution"),
        ("reason", Json.str note),
        ("taxHeads", toJson (["1100", "2100", "2200", "2300"] : List String))]
      let ahvIssues := Social.employerAhvAllowanceIssues g
      let carIssues := HouseholdConcepts.companyCarValuationIssues g
      let estateIssues := Wealth.zhGiftAggregationIssues g
      let referenceIssues := Social.nonEmployedReferenceIssues g
      let issues := pensionIssues ++ referenceIssues ++ ahvIssues ++ carIssues ++ estateIssues
      if issues.isEmpty || (output.getObjVal? TaxKernel.K.«total».name).toOption.isNone ||
          (dm.forYear (lineWhen lawDate g).year).isNone then answer else
        -- AHVV6quater(1)-(3), bothyears: "je Arbeitgeber", partial-year
        -- reduction and continuing elections. Keep conditional values separate
        -- from the subtotal of established components; no rate is changed.
        let taxes := (output.getObjValD TaxKernel.K.«taxes».name).getArr?.toOption.getD #[]
        let sameAhvEvent := fun (issue tax : Json) =>
          (tax.getObjValAs? String "tax").toOption == some "AHV/IV/EO-Beitrag Arbeitgeber" &&
          tax.getObjValD TaxKernel.K.«event».name == issue.getObjValD TaxKernel.K.«event».name
        let ahvConditional := fun tax => ahvIssues.any (fun issue => sameAhvEvent issue tax)
        let carConditional := fun (tax : Json) => !carIssues.isEmpty &&
          (["1100", "2100", "2200", "2300"] : List String).contains
            ((tax.getObjValAs? String "oecd").toOption.getD "")
        let estateConditional := fun (tax : Json) => !estateIssues.isEmpty &&
          (tax.getObjValAs? String "oecd").toOption == some "4300"
        let estimates := ahvIssues.map fun issue =>
          let amount := taxes.foldl (fun acc tax =>
            if sameAhvEvent issue tax then acc + TaxKernel.K.«due».int tax else acc) (0 : Int)
          Json.mkObj [("event", issue.getObjValD TaxKernel.K.«event».name),
            ("taxHeads", issue.getObjValD TaxKernel.K.«taxHeads».name), ("amount", toJson amount)]
        -- Rz21-23: car-dependent income/payroll heads remain conditional.
        -- Count each tax record once when an AHV issue overlaps the same head.
        let carEstimates := (taxes.toList.filter fun tax =>
          (carConditional tax || estateConditional tax) && !ahvConditional tax).map fun tax =>
          Json.mkObj [("event", tax.getObjValD TaxKernel.K.«event».name),
            ("taxHeads", toJson [tax.getObjValD TaxKernel.K.«oecd».name]),
            ("amount", tax.getObjValD TaxKernel.K.«due».name)]
        let estimates := estimates ++ carEstimates
        let conditional := estimates.foldl (fun acc e => acc + TaxKernel.K.«amount».int e) (0 : Int)
        let assessment := Json.mkObj [
          ("status", Json.str "incomplete"),
          ("totalIsSubtotal", Json.bool (ahvIssues.isEmpty && carIssues.isEmpty && estateIssues.isEmpty)),
          ("computedSubtotal", toJson (TaxKernel.K.«total».int output - conditional)),
          ("uncomputed", Json.arr issues.toArray)]
        let assessment := if ahvIssues.isEmpty && carIssues.isEmpty && estateIssues.isEmpty then assessment else
          (assessment.setObjVal! TaxKernel.K.«totalIsConditionalEstimate».name (Json.bool true)).setObjVal!
            TaxKernel.K.«conditionalEstimates».name (Json.arr estimates.toArray)
        let taxes := taxes.map fun tax =>
          if ahvConditional tax || carConditional tax || estateConditional tax then
            (tax.setObjVal! TaxKernel.K.«assessmentStatus».name (Json.str "uncomputed")).setObjVal!
              TaxKernel.K.«dueIsConditionalEstimate».name (Json.bool true)
          else tax
        let output := output.setObjVal! TaxKernel.K.«taxes».name (Json.arr taxes)
        Json.compress (output.setObjVal! TaxKernel.K.«assessment».name assessment)
    | .error _ => answer
  | _, _ => answer

partial def pensionAssessmentLoop (dm : DatedModel) (args : List String)
    (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (guardLine lawDate (pensionAssessmentLine dm args lawDate) (← inputUseLine (TaxKernel.Global.aliasLine t))))
  pensionAssessmentLoop dm args lawDate h o

end ChGlobal

def main (args : List String) : IO UInt32 := do
  let dm := ChGlobal.HouseholdConcepts.dated (ChGlobal.CxeConcepts.wrapD ChGlobal.MF.dated)
  let (lawDate, rest) := TaxKernel.Global.dateArg (args.filter (· != "--global"))
  if !args.contains "--global" || rest.contains "--version" || rest.contains "--years" then
    return ← TaxKernel.Global.datedMain legacyMain dm args
  let o ← IO.getStdout
  ChGlobal.pensionAssessmentLoop dm rest lawDate (← IO.getStdin) o
  o.flush
  return 0
