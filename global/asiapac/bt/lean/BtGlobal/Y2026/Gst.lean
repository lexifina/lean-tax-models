import BtGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Bhutan 2026: goods and services tax (5111, new from 1 January 2026; builder B15)

Research `y2026/research/bt.json` entry 1 (reviewer R18, grade A): the GST Act of Bhutan 2020 as amended by the GST
(Amendment) Act 2025 (DRC consolidation, `research/src/bt/r18/Consolidated-GST-Act-of-Bhutan-2020-and-amendment-thereof.pdf`)
applies from 1 January 2026 and the sales tax under the STCE Act ceases (Schedule X para 2 (2); DRC National Revenue
Report FY2025-26: GST implemented on 1 January 2026).
* Schedule I para 1 (amended by s. 67 of the 2025 Act): "the applicable GST rate on taxable supplies and taxable imports
  of goods and services shall be 5%".
* Schedule IV A exempt supplies: para 2 residential rent, para 5 financial services (except a specific fee), para 10
  education services, para 11 health services. Schedule IV C (BTC lines): rice, sunflower/rape/mustard oil, salt,
  wheelchairs and sanitary towels. Exact commodity codes are used on consumer and business lines; additions apply
  from 18.5.2026 (DRC Addendum 26.6.2026 para.3). Unclassified mixed food is unpriced. Business input credit uses
  GST Rules 2026 rr.55-60: direct attribution, exact common fraction, and period-specific de minimis.
* Schedule II: registration threshold Nu 5,000,000 a year.
-/

namespace BtGlobal.Y2026.Gst
open TaxKernel TaxKernel.Global

def gst : Vat :=
  { name := "Goods and services tax", standard := 500, threshold := 5000000,
    classOf := fun gd => match gd with
      | .rent | .financial | .education | .health => .exempt
      | _ => .standard }

-- provenance: property (well-formedness of the parameter record)
theorem gst_valid : TaxKernel.Global.Vat.wf gst = true := by decide

def gstStatute : String :=
  "GST Act of Bhutan 2020 as amended by the GST (Amendment) Act 2025, from 1.1.2026: Schedule I para 1 (5 %), Schedule II (threshold Nu 5,000,000), s57 equality; annualturnover registration proxy, Schedule IV A paras 2, 5, 10, 11 (residential rent, financial services, education, health exempt)"

def btGst : DatedVat := { periods := [{ start := some (TaxKernel.Global.CalDay.ymd 2026 1 1), vat := gst, statute := gstStatute }] }

/-- Read GST Act s57(1),(3): registration at turnover equalto5000000.
The annualturnover proxy does not represent sixmonth/futureturnover registration or registration dates. -/
def registeredInput (g : CanonGlobal) : CanonGlobal :=
  if g.entity == .company && g.company.turnover == 5000000 then
    { g with company := { g.company with turnover := 5000001 } } else g

/-! Schedule IV(C), 2025 consolidation and DRC 25 June 2026 attachment.
26 June Addendum para.3: legal commencement of additional items 18 May 2026.
Sources, original quotations and hashes: owners/BT/GST_2026.md. These are exact
leaf codes; a tariff heading does not exempt every item under that heading. -/
def exemptAll26 : List String :=
  ["10063000", "15121900", "15141900", "25010010", "25010020", "25010030",
   "25010090", "87131000", "96190000"]

def exemptAdded26 : List String :=
  ["04051010", "10062010", "10062020", "15079000", "15089000", "15092000",
   "15093000", "15094000", "15099000", "15109000", "15119010", "15119020",
   "15119090", "15122900", "15131900", "15132900", "15149900", "15151900",
   "15152900", "15155000", "15159000", "15162000", "87139000"]

/-- Undated baskets use the annual-basket convention. Given dates must be real 2026 dates. -/
def validDate26 (date : String) : Bool :=
  if date == "" then true else
  match date.splitOn "-" with
  | ["2026", month, day] =>
    match month.toNat?, day.toNat? with
    | some m, some d =>
      month.length == 2 && day.length == 2 && decide (1 ≤ m ∧ m ≤ 12) &&
        decide (1 ≤ d ∧ d ≤ ([31,28,31,30,31,30,31,31,30,31,30,31] : List Nat).getD (m - 1) 0)
    | _, _ => false
  | _ => false

def classifiedBasket (s : Spend) (c : CustomsX) : Bool :=
  s.good == .food || exemptAll26.contains (c.hsRaw.digits) || exemptAdded26.contains (c.hsRaw.digits)

def commodityOutcome (s : Spend) (x : SpendX) (c : CustomsX) : CustomsOutcome :=
  if !classifiedBasket s c then .none else
  if !validDate26 x.date.text then .unknown "commodity purchase date is invalid or outside 2026" else
  let hs := c.hsRaw.digits
  let law := "GST Act 2020 as amended in 2025, Schedule I para.1 and Schedule IV(C); BTC " ++ hs
  if exemptAll26.contains hs then .due s.amount 0 (law ++ "; exempt throughout 2026") else
  if exemptAdded26.contains hs then
    if x.date == TaxKernel.Global.DateIn.absent then
      let before := divR .down (pos s.amount * 137) 365
      .due s.amount (divR .down (before * 500) 10500)
        (law ++ "; 26 June 2026 Addendum para.3: exempt from 18 May; undated annual basket convention allocates 137/365 before commencement")
    else if (dayOfYear? 2026 x.date.text).getD 0 ≥ 137 then
      .due s.amount 0 (law ++ "; 26 June 2026 Addendum para.3: exempt from 18 May")
    else .due s.amount (divR .down (pos s.amount * 500) 10500)
      (law ++ "; ordinary 5% before 18 May 2026")
  else if hs.length == 8 && hs.toNat?.isSome then
    .due s.amount (divR .down (pos s.amount * 500) 10500)
      (law ++ "; ordinary food outside the read exempt commodity rows: 5%")
  else .unknown "mixed food needs a full eight-digit BTC commodity code; absent, malformed or heading-only class is unpriced"

def basketCharges26 (g : CanonGlobal) : List Charge :=
  let xs := consumptionC g
  let ordinary := xs.filterMap fun (s, x, c) =>
    if classifiedBasket s c then none else some (s, x)
  btGst.basketChargesOf g.year ordinary ++
    (xs.zipIdx.filterMap fun ((s, x, c), i) =>
      match commodityOutcome s x c with
      | .due value tax statute => some (flatCharge .vat "Goods and services tax (classified commodity)" tax
          (event := s!"basket line {i + 1}") (base := value) (bearer := .consumer) (statute := statute))
      | _ => none)

def commodityNotes26 (g : CanonGlobal) : List String :=
  (consumptionC g).zipIdx.filterMap fun ((s, x, c), i) =>
    match commodityOutcome s x c with
    | .unknown why => some s!"5111 GST basket line {i + 1}: {why}; not computed"
    | _ => none


/-! Business net amounts. GST Act ss.17,32-37 and Rules 2026 rr.55-60:
direct input attribution precedes common-input I*T/A. R59 applies to one monthly
or quarterly period; annual totals alone do not establish it. Full quotations,
conditions and official source hashes are in owners/BT/GST_BUSINESS.md. -/
def businessJson (g : CanonGlobal) : Lean.Json :=
  (g.raw.getObjVal? TaxKernel.K.«company».name).toOption.getD Lean.Json.null

def dateField (j : Lean.Json) (fallback : Except String String) : Except String String :=
  match j.getObjVal? TaxKernel.K.«date».name with
  | .error _ | .ok .null => fallback
  | .ok (.str s) => if validDate26 s then .ok s else .error "supply date is invalid or outside 2026"
  | _ => .error "supply date has an unreadable type"

def supplyDate (g : CanonGlobal) (j : Lean.Json) : Except String String :=
  dateField j (dateField (businessJson g) (dateField g.raw (.ok "")))

def supplyClass (g : CanonGlobal) (s : Supply) (j : Lean.Json) (isSale : Bool) : Except String RateClass := do
  let date ← supplyDate g j
  if isSale && s.exported then return .zero
  let hs := (CustomsX.ofJson j).hsRaw.digits
  if exemptAll26.contains hs then return .exempt
  if exemptAdded26.contains hs then
    if date == "" then throw "dated business amount required for a commodity whose exemption starts 18 May 2026"
    return if (dayOfYear? 2026 date).getD 0 ≥ 137 then .exempt else .standard
  if s.good == .food && !(hs.length == 8 && hs.toNat?.isSome) then
    throw "mixed food supply needs a full eight-digit BTC code"
  return gst.classOf s.good

def periodMonths (j : Lean.Json) : Except String Int :=
  match j.getObjVal? TaxKernel.K.«btGstPeriodMonths».name with
  | .error _ | .ok .null => .ok 0
  | .ok v =>
    if v == Lean.toJson (0 : Int) then .ok 0
    else if v == Lean.toJson (1 : Int) then .ok 1
    else if v == Lean.toJson (3 : Int) then .ok 3
    else .error "btGstPeriodMonths must be 1 (monthly), 3 (quarterly), or absent/0 for unspecified annual totals"

def delinquent (j : Lean.Json) : Except String Bool :=
  match j.getObjVal? TaxKernel.K.«btGstDelinquent».name with
  | .error _ | .ok .null => .ok false
  | .ok (.bool b) => .ok b
  | _ => .error "btGstDelinquent must be a boolean"

def inputUse (j : Lean.Json) : Except String String :=
  match j.getObjVal? TaxKernel.K.«btGstInputUse».name with
  | .error _ | .ok .null => .ok ""
  | .ok (.str s) =>
    if ["taxable", "exempt", "mixed", "nonBusiness", "restricted"].contains s then .ok s
    else .error "input use is not represented"
  | _ => .error "input use has an unreadable type"

/-- Explicit monthly/quarterly facts cannot contain known dates from different periods. -/
def periodOfDate (date : String) (months : Int) : Option Int :=
  if date == "" || months == 0 then none else
    ((date.splitOn "-").getD 1 "").toNat?.map fun m => ((m : Int) - 1) / months

def businessAmount (g : CanonGlobal) : Except String Int := do
  let co := g.company
  if co.turnover < 5000000 then return 0
  let cj := businessJson g
  let months ← periodMonths cj
  let excluded ← delinquent cj
  let saleJson := TaxKernel.K.«sales».arr cj
  let inputJson := TaxKernel.K.«inputs».arr cj
  let mut total : Int := 0
  let mut taxable : Int := 0
  let mut output : Int := 0
  let mut periods : List Int := []
  for (s, i) in co.sales.zipIdx do
    if s.net < 0 then throw "negative sales need post-supply adjustment treatment"
    if s.net > 0 then
      let j := saleJson[i]?.getD Lean.Json.null
      let cls ← supplyClass g s j true
      let date ← supplyDate g j
      if let some p := periodOfDate date months then periods := p :: periods
      total := total + s.net
      if cls != .exempt then taxable := taxable + s.net
      output := output + divR .down (gst.rate cls * s.net) BP
  let exempt := total - taxable
  let deMinimis : Option Bool :=
    if excluded then some false
    else if exempt == 0 then some true
    else if months > 0 then some (exempt ≤ 30000 * months && exempt * 100 ≤ total * 5)
    else none
  let mut direct : Int := 0
  let mut common : Int := 0
  for (s, i) in co.inputs.zipIdx do
    if s.net < 0 then throw "negative inputs need post-supply adjustment treatment"
    if s.net > 0 then
      let j := inputJson[i]?.getD Lean.Json.null
      let cls ← supplyClass g s j false
      let date ← supplyDate g j
      if let some p := periodOfDate date months then periods := p :: periods
      let tax := divR .down (gst.rate cls * s.net) BP
      if tax > 0 then
        let use ← inputUse j
        if use == "nonBusiness" || use == "restricted" then pure ()
        else if use == "taxable" then direct := direct + tax
        else if deMinimis == some true then direct := direct + tax
        else if use == "" then throw "mixed activity requires input attribution (btGstInputUse)"
        else
          if deMinimis.isNone then throw "annual mixed totals cannot establish rule 59; supply filing-period facts or the stated delinquent exception"
          if use == "mixed" then common := common + tax
          -- Exclusively exempt inputs have no credit when rule 59 does not apply.
  if (periods.eraseDups).length > 1 then throw "supply dates span more than the declared GST period"
  if common > 0 && total ≤ 0 then throw "common-input fraction has no positive supply denominator"
  let credit := direct + (if common == 0 then 0 else divR .down (common * taxable) total)
  return output - credit

def businessCharges26 (g : CanonGlobal) : List Charge :=
  if g.entity != .company || (g.company.sales.isEmpty && g.company.inputs.isEmpty) then [] else
  match businessAmount g with
  | .error _ => []
  | .ok tax => [flatCharge .vat "Goods and services tax" tax
      (base := isum (g.company.sales.map (·.net))) (eventTag := some .supplies) (bearer := .consumer)
      (statute := "GST Act 2020 as amended in 2025 ss.17,32-37,57, Schedule I/IV/V; GST Rules 2026 rr.55-60: direct attribution, exact common-input fraction and period de minimis; net balance before refund/carry-forward timing")]

def businessNotes26 (g : CanonGlobal) : List String :=
  if g.entity != .company || (g.company.sales.isEmpty && g.company.inputs.isEmpty) then [] else
  match businessAmount g with
  | .error why => ["5111 business GST: " ++ why ++ "; net amount not computed"]
  | .ok _ => []


def families : List Family :=
  [{ btGst.family "Goods and services tax (from 1.1.2026)" with
      run := fun _ g _ => basketCharges26 g ++ businessCharges26 g }]


def notes26 (g : CanonGlobal) : List String :=
  commodityNotes26 g ++ businessNotes26 g
  ++ (if g.consumption.any (fun s => s.good == .insurance) then
    ["5111 GST: insurance taxed at 5 %; life insurance premiums are financial services (Schedule IV A para 5, exempt): not separated"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard gst.embedded { good := .clothing, amount := 10500 } == 500
#guard gst.embedded { good := .food, amount := 10500 } == 500
#guard gst.embedded { good := .education, amount := 10500 } == 0
#guard gst.embedded { good := .rent, amount := 10500 } == 0

end BtGlobal.Y2026.Gst
