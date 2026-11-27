import PkGlobal.Model
import PkGlobal.Y2026.Model
import PkGlobal.Periods
import PkGlobal.HouseholdConcepts
import PkGlobal.CxeConcepts
import PkGlobal.MF
import PkGlobal.SourceOfFundsConcepts
-- statutory corrections (cover/MF): PkGlobal.MF.dated wraps PkGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (PkGlobal.HouseholdConcepts.dated (PkGlobal.CxeConcepts.wrapD PkGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PkGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 incomplete: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

/- Missing asset-transfer facts require a stated attribution assumption. -/
def parentAttributionCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if (TaxKernel.arrField g.household.raw "children").toList.any (fun k =>
         TaxKernel.intField k "age" < 18 && TaxKernel.intField k "childInvestmentIncome" > 0 &&
         (TaxKernel.intField k "transferorAdultIndex" (-1) < 0 ||
          TaxKernel.intField k "transferorAdultIndex" >= Int.ofNat g.household.adults.length)) then
        ["1100 incomplete: minor-child asset income needs a valid transferorAdultIndex; absent input uses the parent with highest earned income"] else []) }
def datedParentAttributionCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := parentAttributionCoverage d.base, years := d.years.map parentAttributionCoverage }

/-- ITO39/85: flat global household receipts need the same typed transfer and resource contract
as a household object. Normalization changes transport shape, not statutory receipt eligibility.
The shared parser is unchanged; company, already wrapped and transfer-free inputs are unchanged. -/
def normalizeFlatTransfers (line : String) : String :=
  match Lean.Json.parse line with
  | .error _ => line
  | .ok input =>
    if ((input.getObjValAs? String "entity").toOption.getD "") != "company" &&
       (input.getObjVal? "household").toOption.isNone &&
       !(TaxKernel.arrField input "transfers").isEmpty then
      (input.setObjVal! "household" input).compress
    else line

/-- ITO ss.9-11,39,56: income heads, receipt attribution and eligible losses are needed
for the stated household calculations. Aggregate people/total/years records alone do not supply them. -/
def incompleteAggregateHousehold (input : Lean.Json) : Bool :=
  let facts : List String := ["household", "adults", "wages", "salary", "selfEmployment", "pension",
    "rentalIncome", "interest", "dividends", "capitalGains", "farmIncome", "incomes", "assets",
    "disposals", "transfers", "purchases", "consumption", "company"]
  ((input.getObjValAs? String "entity").toOption.getD "") != "company" &&
    (input.getObjVal? "people").toOption.isSome &&
    (input.getObjVal? "years").toOption.isSome && TaxKernel.intField input "total" != 0 &&
    !(facts.any fun key => (input.getObjVal? key).toOption.isSome)

def pkPeriodsLine (dm : TaxKernel.Global.DatedModel) (args : List String)
    (lawDate : Option String) (line : String) : String :=
  match Lean.Json.parse line with
  | .ok input =>
    if incompleteAggregateHousehold input then
      (Lean.Json.mkObj [("id", (input.getObjVal? "id").toOption.getD Lean.Json.null),
        ("error", Lean.Json.str "Aggregate people, total and years do not provide household income heads or recipient facts. Supply actual adult income and transfer records and a single fiscal year key. Nothing computed.")]).compress
    else TaxKernel.Global.periodsLine dm.base dm.forYear PkGlobal.periods args lawDate
      (normalizeFlatTransfers line)
  | .error _ => TaxKernel.Global.periodsLine dm.base dm.forYear PkGlobal.periods args lawDate line

partial def pkPeriodsLoop (dm : TaxKernel.Global.DatedModel) (args : List String)
    (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let text := line.trimAscii.toString
  if !text.isEmpty then
    -- Keep the shared year/date guard before the country input normalization.
    o.putStrLn (TaxKernel.Global.guardLine lawDate (pkPeriodsLine dm args lawDate) text)
  pkPeriodsLoop dm args lawDate h o

def main (args : List String) : IO UInt32 := do
  let dm := datedParentAttributionCoverage (datedBusinessDisposalCoverage (PkGlobal.SourceOfFundsConcepts.dated (PkGlobal.HouseholdConcepts.dated (PkGlobal.CxeConcepts.wrapD PkGlobal.MF.dated))))
  if !(args.contains "--global") then
    return ← TaxKernel.Global.periodMain legacyMain dm PkGlobal.periods args
  let (lawDate, rest) := TaxKernel.Global.dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return ← TaxKernel.Global.periodsRun dm.base dm.forYear PkGlobal.periods args
  let output ← IO.getStdout
  pkPeriodsLoop dm rest lawDate (← IO.getStdin) output
  output.flush
  return 0
