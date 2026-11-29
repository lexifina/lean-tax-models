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
    o.putStrLn (TaxKernel.Global.guardLine lawDate (pkPeriodsLine dm args lawDate) (← TaxKernel.Global.inputUseLine text))
  pkPeriodsLoop dm args lawDate h o

/- Pakistan federal income tax, nationwide, normal TY2026 and TY2027:
ITO39(1), "if it is not included in any other head" and "other than income exempt from tax";
ITO39(1)(la) (rendered (Ia) in these PDFs), "subject to sub-section (3), any amount or fair
market value of any property received without consideration or received as gift, other than
gift received from ... relative as defined in sub-section (5) of section 85".
FBR amended31July2025:
https://download1.fbr.gov.pk/Docs/2025881983148210Income-Tax-Ordinance,-2001-Amended-upto-31.07.2025.pdf
SHA256 3eb83defefad0930b5d35dbbf6f3961f967a9330114f70058dac2f096a0b6812.
FBR amended30June2026, same operative gift rule for normalTY2027:
https://download1.fbr.gov.pk/Docs/2026724177725705IncomeTaxOrdinanace2001.pdf
SHA256 1b611d31c667107a65d3d47a97e163df2ee8ba403952930f527db11d40b32c8b.
Raw gift records use the completed-receipt semantics of Global.Transfer in the selected annual
period. Kind, positive FMV, explicit unrelated relation, recipient, exemption and other-head
duplication are declarations; the existing GiftReceipts helper models their bounded allocation.
Independent beneficial receipt, valuation, relationship and receipt-year verification are not
computed. Related/unknown/ambiguous records require adjudication. Nonnegative per-adult complete
totals retain their existing precedence. Explicit flat adult records are required for inference.
The legacy period and command-line evaluation remain the existing country contract. -/
def legacyReceiptCompute (args : List String) (c : TaxKernel.Canon) : TaxKernel.Out :=
  let g := TaxKernel.Global.CanonGlobal.ofCanon c
  let transfers := TaxKernel.arrField c.raw "transfers"
  let household := ((c.raw.getObjValAs? String "entity").toOption.getD "") != "company"
  let adults := TaxKernel.arrField c.raw "adults"
  let aligned := adults.size == c.adults.length &&
    adults.toList.all (fun a => match a with | .obj _ => true | _ => false)
  -- ITO39(1)(la)/85(5): apply the existing bounded completed-receipt allocation to legacy PIT.
  let routed := if household && aligned then PkGlobal.GiftReceipts.route g else c
  let out := PkTax.country.computeWith args routed
  let notes := if !household || transfers.isEmpty then [] else
    if !aligned then
      ["1100 incomplete: legacy received-gift inference requires explicit flat adult records and a valid recipient. Supply the flat adult records or use --global with a household object and top-level transfers; an adjudicated adult.pkTaxableGiftReceipts total may declare the ordinary receipt. No gift amount is inferred from an incomplete adult structure."]
    else
      (PkGlobal.GiftReceipts.notes g).filter
        (fun s => !(s.startsWith "PK global compatibility:"))
  { out with unsupported := out.unsupported ++ notes }

def legacyReceiptMain (args : List String) : IO UInt32 :=
  let receiptCountry := { PkTax.country with compute := legacyReceiptCompute [] }
  TaxKernel.worldMain { receiptCountry with computeWith := legacyReceiptCompute } args

def main (args : List String) : IO UInt32 := do
  let dm := datedParentAttributionCoverage (datedBusinessDisposalCoverage (PkGlobal.SourceOfFundsConcepts.dated (PkGlobal.HouseholdConcepts.dated (PkGlobal.CxeConcepts.wrapD PkGlobal.MF.dated))))
  if !(args.contains "--global") then
    return ← TaxKernel.Global.periodMain legacyReceiptMain dm PkGlobal.periods args -- ITO39(1)(la)
  let (lawDate, rest) := TaxKernel.Global.dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return ← TaxKernel.Global.periodsRun dm.base dm.forYear PkGlobal.periods args
  let output ← IO.getStdout
  pkPeriodsLoop dm rest lawDate (← IO.getStdin) output
  output.flush
  return 0
