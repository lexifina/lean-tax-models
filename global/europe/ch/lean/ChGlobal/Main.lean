import ChGlobal.Model
import ChGlobal.Y2026.Model
import ChGlobal.CxeConcepts
import ChGlobal.HouseholdConcepts
import ChGlobal.MF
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
      if notes.isEmpty || (output.getObjVal? "total").toOption.isNone ||
          (dm.forYear (lineWhen lawDate g).year).isNone then answer else
        let issues := notes.map fun note => Json.mkObj [
          ("code", Json.str "employer_pension_funding_unresolved"),
          ("inputField", Json.str "employerPensionContribution"),
          ("reason", Json.str note),
          ("taxHeads", toJson (["1100", "2100", "2200", "2300"] : List String))]
        let assessment := Json.mkObj [
          ("status", Json.str "incomplete"),
          ("totalIsSubtotal", Json.bool true),
          ("computedSubtotal", output.getObjValD "total"),
          ("uncomputed", Json.arr issues.toArray)]
        Json.compress (output.setObjVal! "assessment" assessment)
    | .error _ => answer
  | _, _ => answer

partial def pensionAssessmentLoop (dm : DatedModel) (args : List String)
    (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let t := line.trimAscii.toString
  if !t.isEmpty then
    o.putStrLn (guardLine lawDate (pensionAssessmentLine dm args lawDate) t)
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
