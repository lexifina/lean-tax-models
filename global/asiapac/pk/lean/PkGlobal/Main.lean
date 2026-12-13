import PkGlobal.Model
import PkGlobal.Y2026.Model
import PkGlobal.Periods
import PkGlobal.HouseholdConcepts
import PkGlobal.CxeConcepts
import PkGlobal.MF
import PkGlobal.SourceOfFundsConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
-- statutory corrections (cover/MF): PkGlobal.MF.dated wraps PkGlobal.dated; concept layers go above it
-- concept layers (MF3, 2026-11-25): each applied once, above the MF layer: (PkGlobal.HouseholdConcepts.dated (PkGlobal.CxeConcepts.wrapD PkGlobal.MF.dated)); the company concepts rebuild the company record before MF's corrections apply to it, and the household concept rules re-run the model with MF's corrections; build further layers on this expression

-- 2025 model (compat probes): TaxKernel.Global.globalMain legacyMain PkGlobal.model args
/- Business disposals require the statutory asset classification and business-sale relief rules. -/
def businessDisposalCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && g.disposals.any (fun d => d.kind == .business) then
        ["1100 grade C: household business disposals require business-sale income, asset classification and relief rules not computed by this model"]
       else []) }

def datedBusinessDisposalCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := businessDisposalCoverage d.base, years := d.years.map businessDisposalCoverage }

/- Missing asset-transfer facts require a stated attribution assumption. -/
def parentAttributionCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with unsupported := fun args g => m.unsupported args g ++
      (if (TaxKernel.K.«children».arr g.household.raw).toList.any (fun k =>
         TaxKernel.K.«age».int k < 18 && TaxKernel.K.«childInvestmentIncome».int k > 0 &&
         (TaxKernel.K.«transferorAdultIndex».int k (-1) < 0 ||
          TaxKernel.K.«transferorAdultIndex».int k >= Int.ofNat g.household.adults.length)) then
        ["1100 grade C: minor-child asset income needs a valid transferorAdultIndex; absent input uses the parent with highest earned income"] else []) }
def datedParentAttributionCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := parentAttributionCoverage d.base, years := d.years.map parentAttributionCoverage }

/-- ITO s.39(1)(la): only property "received without consideration or received as gift" enters
Income from Other Sources (and Global.Transfer represents transfers received by the entity).
Absent direction/role uses the received-transfer contract; explicit donor/outgoing markers exclude the record. -/
def receivedTransfer (t : Lean.Json) : Bool :=
  let dirOk := match (t.getObjVal? TaxKernel.K.«direction».name).toOption with
    | none | some .null => true
    | some (.str s) =>
      let d := s.trimAscii.toString.toLower
      d == "received" || d == "incoming" || d == "in" || d == "donee" ||
        d == "recipient" || d == "receipt"
    | some _ => false
  let roleOk := match (t.getObjVal? TaxKernel.K.«role».name).toOption with
    | none | some .null => true
    | some (.str s) =>
      let r := s.trimAscii.toString.toLower
      r == "donee" || r == "recipient" || r == "beneficiary" ||
        r == "receiver" || r == "transferee"
    | some _ => false
  let donorFlag := TaxKernel.K.«isDonor».bool t || TaxKernel.K.«outgoing».bool t ||
    (match (t.getObjVal? TaxKernel.K.«donor».name).toOption with | some (.bool true) => true | _ => false) ||
    (match (t.getObjVal? TaxKernel.K.«isDonee».name).toOption with | some (.bool false) => true | _ => false) ||
    (match (t.getObjVal? TaxKernel.K.«isRecipient».name).toOption with | some (.bool false) => true | _ => false)
  dirOk && roleOk && !donorFlag

def donorTransferNote : String :=
  "ITO s.39(1)(la): non-received or donor-side transfer records are excluded from received-gift income under Income from Other Sources; capital-asset disposals by gift under s.79 require disposal records."

def filterJsonTransfers (input : Lean.Json) : Lean.Json × Bool :=
  let (j1, d1) := match (input.getObjVal? TaxKernel.K.«transfers».name).toOption with
    | some (.arr ts) =>
      let kept := ts.toList.filter receivedTransfer
      if kept.length != ts.size then (input.setObjVal! TaxKernel.K.«transfers».name (Lean.Json.arr kept.toArray), true)
      else (input, false)
    | _ => (input, false)
  match (j1.getObjVal? TaxKernel.K.«household».name).toOption with
  | some (hh@(.obj _)) =>
    match (hh.getObjVal? TaxKernel.K.«transfers».name).toOption with
    | some (.arr hts) =>
      let hkept := hts.toList.filter receivedTransfer
      if hkept.length != hts.size then
        (j1.setObjVal! TaxKernel.K.«household».name (hh.setObjVal! TaxKernel.K.«transfers».name (Lean.Json.arr hkept.toArray)), true)
      else (j1, d1)
    | _ => (j1, d1)
  | _ => (j1, d1)

def appendUnsupportedJson (outLine : String) (note : String) : String :=
  match Lean.Json.parse outLine with
  | .ok outJson =>
    if (outJson.getObjVal? TaxKernel.K.«error».name).toOption.isSome then outLine else
      let cur := (TaxKernel.K.«unsupported».arr outJson).toList
      if cur.any (fun x => x == Lean.Json.str note) then outLine else
        (outJson.setObjVal! TaxKernel.K.«unsupported».name (Lean.Json.arr (cur ++ [Lean.Json.str note]).toArray)).compress
  | .error _ => outLine

def donorTransferCoverage (m : TaxKernel.Global.GlobalModel) : TaxKernel.Global.GlobalModel :=
  { m with
    route := fun g =>
      if g.entity == .company then m.route g else
        let (raw1, dropped) := filterJsonTransfers g.raw
        m.route (if dropped then { g with raw := raw1 } else g),
    unsupported := fun args g => m.unsupported args g ++
      (if g.entity != .company && (filterJsonTransfers g.raw).2 then [donorTransferNote] else []) }

def datedDonorTransferCoverage (d : TaxKernel.Global.DatedModel) : TaxKernel.Global.DatedModel :=
  { d with base := donorTransferCoverage d.base, years := d.years.map donorTransferCoverage }

/-- ITO39/85: flat global household receipts and nested household.transfers records need the same
typed transfer and resource contract as a household object with top-level transfers. Normalization
changes transport shape, not statutory receipt eligibility. The shared parser is unchanged;
company, already top-level wrapped and transfer-free inputs are unchanged. -/
def normalizeFlatTransfers (line : String) : String :=
  match Lean.Json.parse line with
  | .error _ => line
  | .ok input =>
    if ((input.getObjValAs? String "entity").toOption.getD "") == "company" then line
    else
      match (input.getObjVal? TaxKernel.K.«household».name).toOption with
      | none =>
        if !(TaxKernel.K.«transfers».arr input).isEmpty then
          (input.setObjVal! TaxKernel.K.«household».name input).compress
        else line
      | some (hh@(.obj _)) =>
        if (TaxKernel.K.«transfers».arr input).isEmpty &&
           !(TaxKernel.K.«transfers».arr hh).isEmpty then
          (input.setObjVal! TaxKernel.K.«transfers».name (Lean.Json.arr (TaxKernel.K.«transfers».arr hh))).compress
        else line
      | some _ => line

/-- ITO ss.9-11,39,56: income heads, receipt attribution and eligible losses are needed
for the stated household calculations. Aggregate people/total/years records alone do not supply them. -/
def incompleteAggregateHousehold (input : Lean.Json) : Bool :=
  let facts : List String := ["household", "adults", "wages", "salary", "selfEmployment", "pension",
    "rentalIncome", "interest", "dividends", "capitalGains", "farmIncome", "incomes", "assets",
    "disposals", "transfers", "purchases", "consumption", "company"]
  ((input.getObjValAs? String "entity").toOption.getD "") != "company" &&
    (input.getObjVal? TaxKernel.K.«people».name).toOption.isSome &&
    (input.getObjVal? TaxKernel.K.«years».name).toOption.isSome && TaxKernel.K.«total».int input != 0 &&
    !(facts.any fun key => (input.getObjVal? key).toOption.isSome)

def pkPeriodsLine (dm : TaxKernel.Global.DatedModel) (args : List String)
    (lawDate : Option String) (line : String) : String :=
  match Lean.Json.parse line with
  | .ok input =>
    if incompleteAggregateHousehold input then
      (Lean.Json.mkObj [("id", (input.getObjVal? TaxKernel.K.«id».name).toOption.getD Lean.Json.null),
        ("error", Lean.Json.str "Aggregate people, total and years do not provide household income heads or recipient facts. Supply actual adult income and transfer records and a single fiscal year key. Nothing computed.")]).compress
    else
      let isCompany := ((input.getObjValAs? String "entity").toOption.getD "") == "company"
      let (cleanInput, droppedDonor) := if isCompany then (input, false) else filterJsonTransfers input
      let cleanLine := if droppedDonor then cleanInput.compress else line
      let outLine := TaxKernel.Global.periodsLine dm.base dm.forYear PkGlobal.periods args lawDate
        (normalizeFlatTransfers cleanLine)
      if droppedDonor then appendUnsupportedJson outLine donorTransferNote else outLine
  | .error _ => TaxKernel.Global.periodsLine dm.base dm.forYear PkGlobal.periods args lawDate line

partial def pkPeriodsLoop (dm : TaxKernel.Global.DatedModel) (args : List String)
    (lawDate : Option String) (h o : IO.FS.Stream) : IO Unit := do
  let line ← h.getLine
  if line.isEmpty then return
  let text := line.trimAscii.toString
  if !text.isEmpty then
    -- Keep the shared year/date guard before the country input normalization.
    o.putStrLn (TaxKernel.Global.withUnknownInputs text (TaxKernel.Global.guardLine lawDate (pkPeriodsLine dm args lawDate) (← TaxKernel.Global.inputUseLine (TaxKernel.Global.aliasLine text))))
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
def legacyReceiptCompute (args : List String) (c : TaxKernel.HouseholdLine) : TaxKernel.Out :=
  let household := ((c.raw.getObjValAs? String "entity").toOption.getD "") != "company"
  let (cleanRaw, droppedDonor) := if household then filterJsonTransfers c.raw else (c.raw, false)
  let cClean := if droppedDonor then { c with raw := cleanRaw } else c
  let g := TaxKernel.Global.CanonGlobal.ofCanon cClean
  let transfers := TaxKernel.K.«transfers».arr cClean.raw
  let adults := TaxKernel.K.«adults».arr cClean.raw
  let aligned := adults.size == cClean.adults.length &&
    adults.toList.all (fun a => match a with | .obj _ => true | _ => false)
  -- ITO39(1)(la)/85(5): apply the existing bounded completed-receipt allocation to legacy PIT.
  let routed := if household && aligned then PkGlobal.GiftReceipts.route g else cClean
  let out := PkTax.country.computeWith args routed
  let notes := (if !household || transfers.isEmpty then [] else
    if !aligned then
      ["1100 grade C: legacy received-gift inference requires explicit flat adult records and a valid recipient. Supply the flat adult records or use --global with a household object and top-level transfers; an adjudicated adult.pkTaxableGiftReceipts total may declare the ordinary receipt. No gift amount is inferred from an incomplete adult structure."]
    else
      (PkGlobal.GiftReceipts.notes g).filter
        (fun s => !(s.startsWith "PK global compatibility:"))) ++
    (if household && droppedDonor then [donorTransferNote] else [])
  { out with unsupported := out.unsupported ++ notes }

def legacyReceiptMain (args : List String) : IO UInt32 :=
  let receiptCountry := { PkTax.country with compute := legacyReceiptCompute [] }
  TaxKernel.worldMain { receiptCountry with computeWith := legacyReceiptCompute } args

def main (args : List String) : IO UInt32 := do
  let dm := datedDonorTransferCoverage (datedParentAttributionCoverage (datedBusinessDisposalCoverage (PkGlobal.SourceOfFundsConcepts.dated (PkGlobal.HouseholdConcepts.dated (PkGlobal.CxeConcepts.wrapD PkGlobal.MF.dated)))))
  if !(args.contains "--global") then
    return ← TaxKernel.Global.periodMain legacyReceiptMain dm PkGlobal.periods args -- ITO39(1)(la)
  let (lawDate, rest) := TaxKernel.Global.dateArg (args.filter (· != "--global"))
  if rest.contains "--version" || rest.contains "--years" then
    return ← TaxKernel.Global.periodsRun dm.base dm.forYear PkGlobal.periods args
  let output ← IO.getStdout
  pkPeriodsLoop dm rest lawDate (← IO.getStdin) output
  output.flush
  return 0

section L057D16
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D16 2026-12-12): company lines of 2025 and 2026 (small, ordinary and banking-sized turnover, with
payments abroad) for the typed CIT id `CxeConcepts.extraCharges` reads. -/
private def d16Probe : List CanonGlobal :=
  ([2025, 2026].flatMap fun y => [(30000000, 3000000), (500000000, 60000000), (41000000, 1000000)].map fun (t, p) =>
    s!"\{\"schema\":\"global/2.0\",\"entity\":\"company\",\"year\":{y},\"id\":\"p\",\"household\":\{\"id\":\"h\",\"adults\":[\{\"age\":40}],\"children\":[]},\"company\":\{\"turnover\":{t},\"profit\":{p},\"payroll\":2000000,\"employees\":5,\"paymentsAbroad\":[\{\"kind\":\"royalty\",\"amount\":100000},\{\"kind\":\"dividend\",\"amount\":100000}]}}")
  |>.filterMap fun l =>
    match (Lean.Json.parse l).bind parseGlobal with
    | .ok g => some g
    | .error _ => none

private def d16Models : List GlobalModel :=
  let inner := PkGlobal.MF.dated
  let full := datedDonorTransferCoverage (datedParentAttributionCoverage (datedBusinessDisposalCoverage (PkGlobal.SourceOfFundsConcepts.dated (PkGlobal.HouseholdConcepts.dated (PkGlobal.CxeConcepts.wrapD PkGlobal.MF.dated)))))
  [PkGlobal.model, PkGlobal.Y2026.model, inner.base] ++ inner.years ++ [full.base] ++ full.years

-- provenance: property (L057 reviewer D16: on d16Probe the typed CIT id selects the same charges as the former text test on every charge of every family of the base, 2026, MF (the families CxeConcepts reads) and full models, and occurs)
#guard d16Probe.length == 6 && d16Models.all fun m => d16Probe.all fun g =>
  (m.families.flatMap fun f => f.run [] g []).all fun ch =>
    ch.isId PkGlobal.ChargeIds.IncomeTaxOnCompanies == (ch.tax == "Income tax on companies")
#guard [PkGlobal.model, PkGlobal.Y2026.model].all fun m => (d16Probe.flatMap fun g => m.families.flatMap fun f => f.run [] g []).any
  (·.isId PkGlobal.ChargeIds.IncomeTaxOnCompanies)

end L057D16
