import BdGlobal.Sub
import BdGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Bangladesh 2025: VAT and turnover tax

VAT and Supplementary Duty Act2012, authentic English text gazetted13November2025,
SRO440-Law/2025/326-Mushak: ss2(48)/(57),4,10,15,46-47,63; First/ThirdSchedules.
http://bdlaws.minlaw.gov.bd/act-print-1106.html
http://bdlaws.minlaw.gov.bd/upload/act/2026-01-18-15-14-21-72.-Value-Added-Tax-and-Supplementary-Duty-Act,-2012.pdf
The PDF upload date is2026; its gazette and law are2025. LaterJuly2026 amendments are excluded.
Headline domestic supplies only. Reduced/exempt basket categories below are scoped to
July-December2025. The caller supplies the legal product/provider qualifications as `sub`.
Company `vatRegime` declares established valid status throughout the represented supplies;
lower regimes exclude mandatory-registration exceptions under s4(2). Turnover measures
already exclude amounts excluded by the statutory definitions. No transition calculation.
Input amounts for registered ordinary supplies represent s46-eligible invoices; refunds,
special adjustments, imported supplies and supplementary duty remain unpriced.
-/
namespace BdGlobal.Consumption
open TaxKernel TaxKernel.Global

def source : String := "VAT and Supplementary Duty Act2012 (authentic English gazette13Nov2025), ss15/46/47/63 and First/ThirdSchedules; http://bdlaws.minlaw.gov.bd/act-print-1106.html"

/-- Validate complete2025 calendar dates at the country input boundary. -/
def calendar2025 (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    let month := ms.toNat?.getD 0
    let day := ds.toNat?.getD 0
    let days : List Nat := [31,28,31,30,31,30,31,31,30,31,30,31]
    ys == "2025" && ms.length == 2 && ds.length == 2 && month >= 1 && month <= 12
    && day >= 1 && day <= (days[month-1]?).getD 0
  | _ => false

def in2025 (date : String) : Bool := calendar2025 date

/-- VAT and SD Act 2012 s15(3): "মূসক হার হইবে ১৫ শতাংশ" (standard rate, basis points). -/
def standardRateBp : Int := 1500
/-- VAT and SD Act 2012 s2(48) as amended by Act 77 of 2026 s2(ক), in force 09-01-2025: "৩০ (ত্রিশ) লক্ষ" taka. -/
def enlistmentLimit : Int := 3000000
/-- Pre-09-01-2025 enlistment limit: s2(48) before Act 77 of 2026, "৫০ (পঞ্চাশ) লক্ষ" taka. -/
def enlistmentLimitBefore : Int := 5000000
/-- VAT and SD Act 2012 s2(57) as amended by Act 77 of 2026 s2(খ), in force 09-01-2025: "৫০ (পঞ্চাশ) লক্ষ" taka. -/
def registrationLimit : Int := 5000000
/-- Pre-09-01-2025 registration limit: s2(57) before Act 77 of 2026, "৩ (তিন) কোটি" taka. -/
def registrationLimitBefore : Int := 30000000

def headlineBp (s : Spend) (x : SpendX) : Option Int :=
  if x.imported || s.amount < 0 then none else
  -- VAT and SD Act 2012 s15(3): "মূসক হার হইবে ১৫ শতাংশ"; standard-rated domestic basket scope.
  -- Third Schedule para3: local-trader supplies have a distinct rate; explicit clothing subtypes remain unpriced.
  if s.good == .other || (s.good == .clothing && BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.unstated) then some standardRateBp else
  if !in2025 x.date.text || dateKey x.date.text < 20250701 then none else
  match s.good with
  | .electricity => some 500
  | .gas => if BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«lpg» then some 750 else none
  | .health | .books | .newspapers => some 0
  | .education => if BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«government» then some 0 else if BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«englishMedium» then some 500 else none
  | .food => if BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«freshUnpackedVegetables» then some 0 else if BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«powderMilkFromLiquid» then some 500 else none
  | .financial => if BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«deposit» then some 0 else none
  | .insurance => if BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«life» then some 0 else none
  | _ => none

def basketReady (g : CanonGlobal) : Bool :=
  g.year == 2025 && (consumptionC g).all (fun (s,x,c) =>
    (x.date == TaxKernel.Global.DateIn.absent || in2025 x.date.text) && !x.imported && c.origin == TaxKernel.Global.OriginIn.absent && (headlineBp s x).isSome)

def basketCharges (g : CanonGlobal) : List Charge :=
  if g.consumption.isEmpty || !basketReady g then [] else
  let due := isum ((consumptionX g).map fun (s,x) =>
    let rate := (headlineBp s x).getD 0
    divR .down (s.amount * rate) (BP + rate))
  [charge .vat "Value added tax" (isum (g.consumption.map (·.amount))) id (fun _ => due)
    (eventTag := some .basket) (bearer := .consumer) (statute := source)]

def regime (g : CanonGlobal) : String := TaxKernel.K.«vatRegime».str (g.raw.getObjValD TaxKernel.K.«company».name)
def fact (g : CanonGlobal) (key : String) : Int := intField (g.raw.getObjValD TaxKernel.K.«company».name) key (-1)
def businessDate (g : CanonGlobal) : String := (g.str? "date").getD ""
def enlistment (g : CanonGlobal) : Int := if dateKey (businessDate g) < 20250109 then enlistmentLimitBefore else enlistmentLimit
def registration (g : CanonGlobal) : Int := if dateKey (businessDate g) < 20250109 then registrationLimitBefore else registrationLimit
def outputVat (g : CanonGlobal) : Int := isum (g.company.sales.map fun s => divR .down (s.net * standardRateBp) BP)
def inputVat (g : CanonGlobal) : Int := isum (g.company.inputs.map fun s => divR .down (s.net * standardRateBp) BP)

def businessReadyWithLimits (g : CanonGlobal) (lower upper : Int) : Bool :=
  g.year == 2025 && in2025 (businessDate g)
  && g.company.sales.all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
  && g.company.inputs.all (fun s => s.good == .other && !s.exported && decide (s.net >= 0))
  && (if regime g == "registered" then decide (inputVat g <= outputVat g) else
      let prior := fact g "vatPrevious12MonthsTurnover"
      let projected := fact g "vatNext12MonthsTurnover"
      prior >= 0 && projected >= 0 &&
      (if regime g == "belowThreshold" then prior <= lower && projected <= lower else
       regime g == "turnover" && prior > lower && prior <= upper
       && projected <= upper && fact g "vatTurnoverTaxBase" >= 0))

def businessReady (g : CanonGlobal) : Bool :=
  businessReadyWithLimits g (enlistment g) (registration g)

def businessChargesWithLimits (g : CanonGlobal) (lower upper : Int) : List Charge :=
  if g.entity != .company || g.company.sales.isEmpty || !businessReadyWithLimits g lower upper then [] else
  let due := if regime g == "registered" then outputVat g - inputVat g else 0
  [charge .vat "Value added tax" (isum (g.company.sales.map (·.net))) id (fun _ => due)
    (eventTag := some .supplies) (bearer := .consumer) (statute := source)] ++
  (if regime g == "turnover" then
    [charge .salesTax "Turnover tax" (fact g "vatTurnoverTaxBase") id (fun b => divR .down (b * 400) BP)
      (eventTag := some .supplies) (bearer := .consumer)
      (statute := "VATAct2012 s63(1),(4), authenticNov2025text:4%of statutory turnover, no input credit; kernel5112 groups general sales/turnover5113; http://bdlaws.minlaw.gov.bd/act-print-1106.html")]
   else [])

def businessCharges (g : CanonGlobal) : List Charge :=
  businessChargesWithLimits g (enlistment g) (registration g)

/-- VAT and Supplementary Duty Act2012 ss55-58 and SecondScheduleTable1,
authentic English gazette13November2025 (SRO440-Law/2025/326-Mushak).
http://bdlaws.minlaw.gov.bd/act-print-1106.html
Only the reviewed November-December2025 import snapshot is priced here.
The explicit subtype declares that amount is the legally established section57 SD value,
including applicable customs/regulatory duties or section58 designated MRP.
The country does not derive that value or a product's MRP from its purchase price.
HS2208 spirits require an alcoholic strength below80percent; otherethanol classifications are unpriced. -/
def supplementaryReady (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  g.year == 2025 && calendar2025 x.date.text && dateKey x.date.text >= 20251113
  && x.imported && s.amount >= 0
  && (BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«sdImportHomeValue» || BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«sdImportForExportValue»)
  && (s.good == .beer || s.good == .wine || s.good == .spirits || s.good == .cigarettes)
  && (s.good != .spirits || (s.abvBp > 0 && s.abvBp < 8000))

def supplementaryCharges (g : CanonGlobal) : List Charge :=
  ((consumptionX g).filter fun (s,x) => supplementaryReady g s x).map fun (s,x) =>
    let rate : Int := if BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«sdImportForExportValue» then 0 else if s.good == .beer then 25000 else 35000
    charge .excise "Supplementary duty on imports" s.amount id
      (fun b => divR .down (b * rate) BP) (event := "import") (bearer := .consumer)
      (statute := "VATandSDAct2012 ss55(1),(2),(4),56(a),57/58 andSecondScheduleTable1; authenticEnglishgazette13Nov2025:beer250%,wine/spirits/tobaccocigarettes350%; importsforexport exempt; http://bdlaws.minlaw.gov.bd/act-print-1106.html")

/-- The 2026 wrapper retains a 2025-shaped calendar input for its unverified rates.
Thresholds nevertheless remain those effective since 9 January 2025: VATandSDAct2012
s2(48) "৩০ (ত্রিশ) লক্ষ" and s2(57) "৫০ (পঞ্চাশ) লক্ষ". Current official Bengali
footnotes27/28 confirm the retrospective effective date; the authentic13Nov2025
text independently gives the same limits. This prevents the old first-eight-day
threshold interval from restarting in 2026. Other carried rules remain unverified.
http://bdlaws.minlaw.gov.bd/act-print-1106.html, held26Nov2026, SHA256
6710a61bc6f2bdd0f72cd9e809fa7be0a3d35c258233be75230a1e805f257993.
Full sources, years and conditions: owners/BD/VAT_2026_THRESHOLDS.md. -/
def carriedCharges2026 (g : CanonGlobal) : List Charge :=
  basketCharges g ++ businessChargesWithLimits g enlistmentLimit registrationLimit ++ supplementaryCharges g

def families : List Family :=
  [{ name := "5111 VAT and 5112 turnover tax", covers := [.vat,.salesTax,.excise],
     run := fun _ g _ => basketCharges g ++ businessCharges g ++ supplementaryCharges g }]
def absent : List Absent := []
def notes : List String := ["BD2025: headline VAT and turnover tax under VATAct2012; qualified domestic supplies and valid company status; import supplementary duty priced only for explicitly declared section57 values and November-December2025; domestic SD remains unpriced"]
def unsupportedWithBusinessReady (g : CanonGlobal) (businessIsReady : Bool) : List String :=
  (if (consumptionX g).any (fun (s,x) =>
    (BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«sdImportHomeValue» || BdGlobal.BdSub.ofText x.sub == BdGlobal.BdSub.«sdImportForExportValue») && !supplementaryReady g s x) then
      ["5121 grade C: declared statutory SDvalue needs importedgoods inNovember-December2025; spirits must have knownstrength below80percent (SecondScheduleTable1HS2208); otherethanol categories unpriced"] else []) ++
  (if !g.consumption.isEmpty && !basketReady g then
    ["5111 grade C: domestic registered-supplier ordinary goods or explicitly qualified July-December2025 headline category needed; imports and unresolved basket categories unpriced"] else []) ++
  (if g.entity == .company && !g.company.sales.isEmpty && !businessIsReady then
    ["5111 grade C: dated2025 ordinary domestic supplies, valid vatRegime and eligible inputs required; lower regimes need prior/projected12month turnover; input-credit refund balances unpriced",
     "5112 grade C: valid turnover enlistment, statutory vatTurnoverTaxBase and threshold facts required; registration exceptions and transitions unpriced"] else [])

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  unsupportedWithBusinessReady g (businessReady g)

/-- The carried year must disclose the same unsupported supply/input classes.
Use its already established s2(48)/(57) thresholds in the readiness check;
do not restart the earlier January2025 interval in the notice path.
No charge, rate or eligibility is added. Held official sources and conditions:
owners/BD/VAT_2026_THRESHOLDS.md and VAT_NOTICE_SCOPE.md. -/
def carriedUnsupported2026 (g : CanonGlobal) : List String :=
  (unsupportedWithBusinessReady g (businessReadyWithLimits g enlistmentLimit registrationLimit)).map
    (fun s => s.replace "2025" "2026" ++ "; 2026 carried category rules remain unverified")

end BdGlobal.Consumption
