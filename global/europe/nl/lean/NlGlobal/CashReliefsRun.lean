import NlGlobal.CashReliefs
import NlGlobal.DividendAccounting
import NlGlobal.RecognizedPay
import NLTax.DirectorProfile
import TaxKernel.Keys
import TaxKernel.KeyRead

namespace NlGlobal.CashReliefsRun
open Lean TaxKernel TaxKernel.Global
/-- WetLB11(1)(c),18(3),2025/2026; national Netherlands:
"volgens de in of krachtens hoofdstuk IIB gestelde normeringen en beperkingen".
Forward an existing incomplete PIT assessment status to the global result next
 to its numerical tax totals. The displayed amounts remain partial; this does
not classify funding, determine exemption or change any tax amount. Dated
 official XML URLs/hashes/originals: ownnl/Xe438b859_law.json. -/
def assessmentStatusLine (line : String) : String :=
  match Json.parse line with
  | .error _ => line
  | .ok j =>
    let pit := j.getObjValD TaxKernel.K.«pit».name
    if (pit.getObjValAs? String "assessmentStatus").toOption != some "incomplete" then line else
    let out := j.setObjVal! TaxKernel.K.«assessmentStatus».name (Json.str "incomplete")
    (out.setObjVal! TaxKernel.K.«uncomputedInputs».name (pit.getObjValD TaxKernel.K.«uncomputedInputs».name)).compress

/-- Wet IB3.112(1)-(3),3.120(1)(a), national Netherlands,2025/2026:
"De eigenwoningwaarde is de volgens hoofdstuk IV van de Wet waardering
onroerende zaken ... vastgestelde waarde ... voor het kalenderjaar".
A positive eligible mortgage-interest input needs the household home's annual
valuation before the assessment is complete. Explicit ineligible debt stays
outside that deduction. Preserve supplied zero and the existing value fallback;
this reports missing facts without changing the computed partial tax amounts.
Official dated articles, URLs and hashes: ownnlb/X4851787e_law.json. -/
def homeValuationCoverage (input output : String) : String :=
  match Json.parse input, Json.parse output with
  | .ok j, .ok out => match parseGlobal j with
    | .error _ => output
    | .ok g =>
      if g.entity != .household || (g.year != 2025 && g.year != 2026) then output else
      let h := j.getObjValD TaxKernel.K.«household».name
      let interest := if (h.getObjVal? TaxKernel.K.«ownHomeMortgageInterest».name).isOk then
          TaxKernel.K.«ownHomeMortgageInterest».int h else TaxKernel.K.«homeLoanInterest».int h
      let qualifies := !(h.getObjVal? TaxKernel.K.«ownHomeDebtQualifies».name).isOk ||
        TaxKernel.K.«ownHomeDebtQualifies».bool h
      if interest <= 0 || !qualifies then output else
      let home := (g.assets.zip (TaxKernel.K.«assets».arr j).toList).find?
        (fun a => a.1.kind == .home)
      let valued := home.any fun (a, raw) =>
        a.person < g.household.adults.length &&
        (NLTax.DirectorProfile.number raw "assessed" || NLTax.DirectorProfile.number raw "value")
      if valued then output else
      let missing := (TaxKernel.K.«uncomputedInputs».arr out).toList ++ [Json.str "assets.home.assessed"]
      let pit := ((out.getObjValD TaxKernel.K.«pit».name).setObjVal! TaxKernel.K.«assessmentStatus».name (Json.str "incomplete")).setObjVal!
        TaxKernel.K.«uncomputedInputs».name (toJson missing)
      ((((out.setObjVal! TaxKernel.K.«pit».name pit).setObjVal! TaxKernel.K.«assessmentStatus».name (Json.str "incomplete")).setObjVal!
        TaxKernel.K.«uncomputedInputs».name (toJson missing)).setObjVal! TaxKernel.K.«unsupported».name
        (toJson ((TaxKernel.K.«unsupported».arr out).toList ++ [Json.str "WetIB3.112/3.120: eligible home mortgage interest needs the household home's assessed annual value or supported value input; the displayed tax is partial until that valuation is supplied."]))).compress
  | _, _ => output

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (h o : IO.FS.Stream) : IO Unit := do
  let line <- h.getLine
  if line.isEmpty then return
  -- Wet Vpb arts.7/13: accounting receipts also enter ledger gross and net.
  let t := NLTax.DirectorProfile.normalizeLine
    (RecognizedPay.normalizeLine (DividendAccounting.normalizeLine (line.trimAscii.toString)))
  if !t.isEmpty then
    let selected := CashReliefs.select dm lawDate t
    o.putStrLn (TaxKernel.Global.withUnknownInputs t (homeValuationCoverage t (NLTax.DirectorProfile.coverage t
      (assessmentStatusLine (guardLine lawDate (yearsLine selected.base selected.forYear args lawDate) (← inputUseLine (TaxKernel.Global.aliasLine t)))))))
  loop dm args lawDate h o
def main (legacy : List String -> IO UInt32) (dm : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" then return <- datedMain legacy dm args
  -- The kernel owns help, version and supported-year responses.
  if args.contains "--version" || args.contains "--years" || args.contains "--help" then
    return <- datedMain legacy dm args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  let o <- IO.getStdout
  loop dm rest lawDate (<- IO.getStdin) o
  o.flush
  return 0
end NlGlobal.CashReliefsRun
