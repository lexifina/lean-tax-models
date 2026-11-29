import DeGlobal.AssessedEstate
import DeGlobal.HouseholdConcepts
import DeGlobal.CorporateLossBalance
import DeGlobal.RentalInterest
import DeGlobal.Social

/-!
# Separately stated inheritance and gift tariff inputs

ErbStG §1(1): "Der Erbschaftsteuer (Schenkungsteuer) unterliegen" the listed
acquisitions. §10(1): "Als steuerpflichtiger Erwerb gilt die Bereicherung des
Erwerbers, soweit sie nicht steuerfrei ist". §19(1): "Die Erbschaftsteuer wird
nach folgenden Prozentsätzen erhoben" on the separately stated taxable acquisition
and class. The tariff function and its figures are unchanged for both 2025 and
2026; this endpoint reads the same explicit tariff19 stage without a PIT household.

Official §1 fetched 2026-11-26, SHA256 df43473e9b0a4edc8f6c5c923341372b7cac94cc4c3af13b41dbb77fef9b50ee:
https://www.gesetze-im-internet.de/erbstg_1974/__1.html
Official §10 SHA256 6f6228db704b399eab834fa5b444aaddc6a1c4e016c0ccd6bc6df2ed3f05bdf2;
§19 SHA256 f73e7581b82713e61281caad3ee5674b588a309880992546175a71cc24a2c3a6:
https://www.gesetze-im-internet.de/erbstg_1974/__10.html
https://www.gesetze-im-internet.de/erbstg_1974/__19.html
Current version header: amended 22 June 2026. No tariff figure is changed here.

Only a complete, explicit assessed tariff request with no adults, children,
income or other tax events is accepted by this endpoint. Its value is already
the taxable acquisition after valuation/allowances; the tax is before credits
and elections. PIT is not computed or represented as a zero liability. No adult
is inserted. All ordinary lines use the unchanged kernel parser and dispatcher.
-/
namespace DeGlobal.StandaloneEstate
open TaxKernel TaxKernel.Global Lean

def onlyKeys (j : Json) (keys : List String) : Bool :=
  match j with
  | .obj fields => fields.toList.all (fun p => keys.contains p.1)
  | _ => false

def emptyArrayOrAbsent (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok (.arr a) => a.isEmpty
  | _ => false

def zeroOrAbsent (j : Json) (key : String) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok (.num n) => n.mantissa == 0
  | _ => false

def noHouseholdFacts (j : Json) : Bool :=
  match j.getObjVal? "household" with
  | .error _ => true
  | .ok h =>
    onlyKeys h ["id", "year", "adults", "children", "married", "interest", "dividends",
      "capitalGains", "rentalIncome", "charitable", "pensionContributions"] &&
    emptyArrayOrAbsent h "adults" && emptyArrayOrAbsent h "children" &&
    (match h.getObjVal? "married" with
      | .error _ => true | .ok (.bool b) => !b | _ => false) &&
    ["interest", "dividends", "capitalGains", "rentalIncome", "charitable", "pensionContributions"].all
      (zeroOrAbsent h)

def completeTransfer (j : Json) : Bool :=
  onlyKeys j ["kind", "value", "deAssessedTaxableAcquisition", "deTariffClass", "date"] &&
  ["inheritance", "gift"].contains (strField j "kind" "") &&
  (match j.getObjVal? "value", j.getObjVal? "deAssessedTaxableAcquisition", j.getObjVal? "deTariffClass" with
    | .ok (.num v), .ok (.num b), .ok (.num c) =>
      v.mantissa >= 0 && b.mantissa >= 0 &&
      v.mantissa * ((10 : Int) ^ b.exponent) == b.mantissa * ((10 : Int) ^ v.exponent) &&
      [1, 2, 3].contains (numToInt c) &&
      c.mantissa == numToInt c * ((10 : Int) ^ c.exponent)
    | _, _, _ => false)

def readStage? (j : Json) : Option CanonGlobal :=
  if !(onlyKeys j ["id", "country", "schema", "year", "entity", "household", "transfers",
      "deAssessmentStage", "refereeRequest", "deSourceEndpointOrdinal", "deNeutralPITHost", "date"]) then none else
  if strField j "deAssessmentStage" "" != "tariff19" ||
      strField j "country" "DE" != "DE" || strField j "entity" "household" != "household" ||
      strField j "schema" "global/2.0" != "global/2.0" || !noHouseholdFacts j then none else
  let year := natField j "year" 0
  if year != 2025 && year != 2026 then none else
  let id := match j.getObjVal? "id" with
    | .ok (.str s) => s | .ok (.num n) => toString (numToInt n) | _ => ""
  let ts := arrField j "transfers"
  if id.isEmpty || ts.isEmpty || !ts.toList.all completeTransfer then none else
    let hh : Canon := { id := id, year := year, adults := [], raw := Json.mkObj [] }
    some { id := id, year := year, household := hh, transfers := ts.toList.map parseTransfer, raw := j }

def output (g : CanonGlobal) : OutGlobal :=
  { id := g.id, country := "DE", currency := "EUR", pit := Json.null,
    charges := AssessedEstate.charges g, benefits := 0, covered := [.estate], absent := [],
    gross := g.grossResources,
    notes := ["Separately stated ErbStG section 19 tariff stage before credits and elections; no PIT household supplied."],
    unsupported := ["1100 PIT not computed (incomplete): this standalone assessed inheritance/gift tariff request supplies no PIT household."] }

private def ordinaryRentalInput? (args : List String) (j : Json) : Option Json := do
  guard (strField j "entity" "household" == "household")
  let .obj fields := j | none
  guard (fields.toList.all fun (key, value) => ["id", "schema", "year", "entity", "household", "incomes"].contains key ||
    value == .null || value == .arr #[])
  let home ← (j.getObjVal? "household").toOption
  let incomeField := j.getObjValD "incomes"
  guard (incomeField == .null || incomeField.getArr?.isOk)
  let records := (arrField j "incomes").toList
  guard (records.all fun record => onlyKeys record ["kind", "amount"] && strField record "kind" == "rent" &&
    (record.getObjValD "amount").getInt?.isOk && intField record "amount" ≥ 0)
  let rent := intField home "rentalIncome"
  let total := rent + (records.map (fun record => intField record "amount")).sum
  guard (rent ≥ 0 && total > 0)
  let year := natField j "year" (natField home "year" 2025)
  guard (year == natField home "year" year)
  let (assessed, _) ← HouseholdConcepts.ordinarySeparateAssessment year args (home.setObjVal! "rentalIncome" (toJson total))
  -- EStG §§19,21,24 Nr.1(a),25(1): book the payment once as its recipient's income, never as contributory pay.
  let persons := (arrField assessed "adults").map (fun person => person.setObjVal! "terminationPayment" (toJson (0 : Int)))
  return j.setObjVal! "household" (home.setObjVal! "adults" (.arr persons))

def assessedLine (dm : DatedModel) (args : List String) (lawDate : Option String) (text : String) : String :=
  match Json.parse text with
  | .error _ => yearsLine dm.base dm.forYear args lawDate text
  | .ok j =>
    match readStage? j with
    | none =>
      let text := if lawDate.isSome then text else ((ordinaryRentalInput? args j).map Json.compress).getD text
      let answer := yearsLine dm.base dm.forYear args lawDate text
      if lawDate.isNone then Social.withEmployerComparison j answer else answer
    | some g =>
      let w := lineWhen lawDate g
      if !([2025, 2026].contains w.year && [2025, 2026].contains w.eventYear) then
        yearsLine dm.base dm.forYear args lawDate text
      else
        let o := output (w.applyEvent g)
        (if w.is2025 then o.toJson else datedJson o w dm.forYear).compress

/-- EStG §32d(6) sentence 1: "wenn dies zu einer niedrigeren Einkommensteuer
 einschließlich Zuschlagsteuern führt". Compare complete assessments, including
 §34 household charges, before accepting the application (2025 and 2026).
 Official 2026 §32d: https://www.gesetze-im-internet.de/estg/__32d.html,
 consolidation 15 October 2026, SHA256
 2e31697f9d0ec13e81ddac8ebe78237a46bef83054e577e8b57c8a45f30a06a7.
 Annual ELSTER 2025 Anlage KAP application instructions: SHA256
 406b107183d290fae710093eddca4999a2088edf38c292a1ca6a665a60681349.
 Head 1100 contains income tax and its surcharges. Return the whole selected
 assessment so its ledger, PIT detail, totals and net resources agree. -/
def line (dm : DatedModel) (args : List String) (lawDate : Option String) (text : String) : String :=
  let elected := assessedLine dm args lawDate text
  if !args.contains "--32d6" || args.contains "--no-32d6" ||
      args.contains "--gettsim-compat" then elected else
  match Json.parse text with
  | .error _ => elected
  | .ok j =>
    let year := natField j "year" (natField (j.getObjValD "household") "year" 2025)
    if !(year == 2025 || year == 2026) || strField j "entity" "household" != "household" then elected else
    let ordinaryArgs := (args.filter (· != "--32d6")) ++ ["--no-32d6"]
    let ordinary := assessedLine dm ordinaryArgs lawDate text
    match Json.parse elected, Json.parse ordinary with
    | .ok e, .ok o =>
      match e.getObjVal? "byOecd", o.getObjVal? "byOecd" with
      | .ok (.obj _), .ok (.obj _) =>
        if intField (e.getObjValD "byOecd") "1100" < intField (o.getObjValD "byOecd") "1100"
        then elected else ordinary
      | _, _ => elected
    | _, _ => elected

partial def loop (dm : DatedModel) (args : List String) (lawDate : Option String)
    (input out : IO.FS.Stream) : IO Unit := do
  let text ← input.getLine
  if text.isEmpty then return
  let text := text.trimAscii.toString
  if !text.isEmpty then out.putStrLn (guardLine lawDate (RentalInterest.line (CorporateLossBalance.line (line dm args lawDate))) (← inputUseLine text))
  loop dm args lawDate input out

def main (legacy : List String → IO UInt32) (dm : DatedModel) (args : List String) : IO UInt32 := do
  if !args.contains "--global" || args.contains "--version" || args.contains "--years" then
    return ← datedMain legacy dm args
  let (lawDate, rest) := dateArg (args.filter (· != "--global"))
  let out ← IO.getStdout
  loop dm rest lawDate (← IO.getStdin) out
  out.flush
  return 0

end DeGlobal.StandaloneEstate
