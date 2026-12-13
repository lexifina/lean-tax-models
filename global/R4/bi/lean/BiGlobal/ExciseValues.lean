import BiGlobal.Sub
import BiGlobal.Y2026.Model
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
Burundi national excise, existing statutory-value input contract.
Handwritten extension; source/version/hash/conditions: owners/BI/EXCISE_LAW.md.
LF2025/2026 arts84/101/114; modified LF arts91/108/123/252;
LF2026/2027 arts90/113/130/277. The amendment starts 1 January2026,
not its signature date31December2025. Both halves of2026 are read.
-/
namespace BiGlobal.ExciseValues
open TaxKernel TaxKernel.Global

def valueDateValid (year : Nat) (date : String) : Bool :=
  match date.splitOn "-" with
  | [ys, ms, ds] =>
    match ys.toNat?, ms.toNat?, ds.toNat? with
    | some y, some m, some d =>
      let feb := if isLeapYear y then 29 else 28
      let last := ([31, feb, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31] : List Nat).getD (m - 1) 0
      ys.length == 4 && ms.length == 2 && ds.length == 2 && y == year &&
        decide (1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ last)
    | _, _, _ => false
  | _ => false

/-- An explicit statutory-value date must be a real date of the calculation year. -/
def invalidValueDate (g : CanonGlobal) (x : SpendX) : Bool :=
  (BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«statutoryExciseValue» || BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«kingSizeStatutoryValue») &&
    x.date != TaxKernel.Global.DateIn.absent && !valueDateValid g.year x.date.text

def extensionLine (g : CanonGlobal) (x : SpendX) : Bool :=
  ((g.year == 2025 && x.date == (TaxKernel.Global.DateIn.day (TaxKernel.Global.CalDay.ymd 2025 12 31))) || g.year == 2026) &&
    (BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«statutoryExciseValue» || BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«kingSizeStatutoryValue»)

def valueDuty (g : CanonGlobal) (s : Spend) (x : SpendX) : Option Int :=
  if s.amount < 0 || s.quantity < 0 || x.imported then none else
  if g.year == 2026 && x.date != TaxKernel.Global.DateIn.absent && !valueDateValid g.year x.date.text then none else
  if s.good == .wine && BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«statutoryExciseValue» then
    -- « les autres vins : 80% »; « autres vins : 130 BIF/litre ».
    some (divR .down (s.amount * 800 + s.quantity * 130) 1000)
  else if s.good == .cigarettes && BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«kingSizeStatutoryValue» then
    -- « quarante francs ... (40 BIF) par tige de cigarette ».
    some (divR .down (s.quantity * 40) 1000)
  else if (s.good == .petrol || s.good == .diesel) && BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«statutoryExciseValue» then
    -- « le carburant : 210 BIF/litre »; « (75 BIF) par litre de carburant consommé ».
    some (divR .down (s.quantity * (210 + 75)) 1000)
  else none

/-- Rejected explicit-value facts do not select an ordinary retail-basket rule. -/
def invalidValueFacts (g : CanonGlobal) (s : Spend) (x : SpendX) : Bool :=
  (BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«statutoryExciseValue» || BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.«kingSizeStatutoryValue») &&
    (valueDuty g s x).isNone

def citation (g : CanonGlobal) (x : SpendX) : String :=
  if g.year == 2025 then
    "Loi n°1/12 du 24 juin 2025, arts84/101/114; amended law art252 starts 1 January2026: ordinary domestic statutory values remain applicable on31December2025; owners/BI/EXCISE_LAW.md"
  else if x.date != TaxKernel.Global.DateIn.absent && x.date.text < "2026-07-01" then
    "Loi n°1/09 du 31 décembre 2025, arts91/108/123/252: effective1January2026; ordinary domestic statutory values; owners/BI/EXCISE_LAW.md"
  else if x.date != TaxKernel.Global.DateIn.absent then
    "Loi n°1/10 du 30 juin 2026, arts90/113/130/277: effective1July2026; ordinary domestic statutory values; owners/BI/EXCISE_LAW.md"
  else
    "Calendar2026: Loi n°1/09 du 31 décembre 2025 arts91/108/123 and Loi n°1/10 du 30 juin 2026 arts90/113/130 retain the same ordinary domestic statutory values; owners/BI/EXCISE_LAW.md"

def explicitCharge (s : Spend) (due : Int) (st : String) : Charge :=
  charge .excise "Excise: declared statutory facts" s.amount id (fun _ => due)
    (event := "taxable release") (bearer := .consumer) (statute := st)

/-- Ordinary consumed fuel needs only the existing quantity and date, not a value selector.
LF2025/2026 art101 and the two 2026 laws arts108/113: « (75 BIF) par litre de
carburant consommé », in addition to « le carburant : 210 BIF/litre ».
The existing date-window and undated-basket allocation are retained. -/
def fuelRule (g : CanonGlobal) (e : ExciseRule) : ExciseRule :=
  if (g.year == 2025 || g.year == 2026) && (e.good == .petrol || e.good == .diesel) then
    { e with
      perUnitNum := (210 + 75) * 1000,
      statute := if g.year == 2025 then
        e.statute ++ "; LF2025/2026 art101: redevance routière et environnementale75BIF/litre, same period as the consumption-tax rule"
      else
        "Calendar2026: LF2025/2026 modifiée arts91(b)(6)/108; LF2026/2027 arts90(b)(6)/113: consumption tax210BIF/litre plus road levy75BIF/litre; owners/BI/EXCISE_LAW.md" }
  else e

/-- A stated sub-category needs its own supported classification, not another class's tariff.
LF2025/2026 art84, modified LF art91 and LF2026/2027 art90 distinguish
sparkling wine, champagne, liqueurs, mineral water and beer composition.
The two established value selectors are checked separately. -/
def unsupportedSubcategory (s : Spend) (x : SpendX) : Bool :=
  BiGlobal.BiSub.ofText x.sub != BiGlobal.BiSub.unstated && BiGlobal.BiSub.ofText x.sub != BiGlobal.BiSub.«statutoryExciseValue» &&
    BiGlobal.BiSub.ofText x.sub != BiGlobal.BiSub.«kingSizeStatutoryValue» &&
    BiGlobal.accisesD.any (fun e => e.good == s.good)

def subcategoryNotes (g : CanonGlobal) : List String :=
  if (consumptionX g).any (fun (s,x) => unsupportedSubcategory s x) then
    ["Excise product sub-category is not modelled; no duty computed for that line"]
  else []

/-- Explicit JSON classification and origin facts must keep their declared types. -/
def optionalFactType (j : Lean.Json) (key : String) (accept : Lean.Json → Bool) : Bool :=
  match j.getObjVal? key with
  | .error _ => true
  | .ok value => accept value

def rawFactsSupported (g : CanonGlobal) (i : Nat) : Bool :=
  let row := (TaxKernel.K.«consumption».arr g.raw).getD i Lean.Json.null
  optionalFactType row "date" (fun v => match v with | .str _ => true | _ => false) &&
    optionalFactType row "sub" (fun v => match v with | .str _ => true | _ => false) &&
    optionalFactType row "imported" (fun v => match v with | .bool _ => true | _ => false) &&
    (match row.getObjVal? TaxKernel.K.«imported».name with
     | .ok _ => true
     | .error _ => optionalFactType g.raw "importedGoods" (fun v => match v with
         | .arr xs => xs.all (fun x => match x with | .str _ => true | _ => false)
         | _ => false))

/-- A malformed explicit numeric fact must not become a zero component of the duty.
Only quantity is used for unit duties; wine also uses the monetary amount. -/
def numericFactsSupported (g : CanonGlobal) (s : Spend) (i : Nat) : Bool :=
  if !BiGlobal.accisesD.any (fun e => e.good == s.good) then true else
  let row := (TaxKernel.K.«consumption».arr g.raw).getD i Lean.Json.null
  let number := fun v => match v with | Lean.Json.num _ => true | _ => false
  optionalFactType row "quantity" number &&
    (s.good != .wine || optionalFactType row "amount" number)

def numericNotes (g : CanonGlobal) : List String :=
  if (consumptionX g).zipIdx.any (fun ((s, _), i) => !numericFactsSupported g s i) then
    ["Excise consumption amount or quantity is not a JSON number; not computed"]
  else []

/-- Check the calendar without changing the ordinary basket's existing cross-year windows. -/
def basketDateValid (date : String) : Bool :=
  match (date.splitOn "-").head? with
  | some ys => match ys.toNat? with
    | some year => valueDateValid year date
    | none => false
  | none => false

def unsupportedBasketFacts (g : CanonGlobal) (s : Spend) (x : SpendX) (i : Nat) : Bool :=
  BiGlobal.accisesD.any (fun e => e.good == s.good) &&
    (!rawFactsSupported g i || (BiGlobal.BiSub.ofText x.sub == BiGlobal.BiSub.unstated && x.date != TaxKernel.Global.DateIn.absent && !basketDateValid x.date.text))

def basketNotes (g : CanonGlobal) : List String :=
  if (consumptionX g).zipIdx.any (fun ((s, x), i) => unsupportedBasketFacts g s x i) then
    ["Excise consumption facts: date, sub-category or origin outside the supported input contract; not computed"]
  else []

def charges (g : CanonGlobal) : List Charge :=
  (consumptionX g).zipIdx.flatMap fun ((s,x), i) =>
    if !numericFactsSupported g s i || unsupportedBasketFacts g s x i || unsupportedSubcategory s x ||
      invalidValueDate g x || invalidValueFacts g s x then [] else
    if extensionLine g x then
      match valueDuty g s x with
      | some due => [explicitCharge s due (citation g x)]
      | none => []
    else
      match BiGlobal.declaredDuty2025 g s x with
      | some due => [explicitCharge s due "OBR Law1/12of24June2025 FY2025/26 arts84/101/114: declaredordinarynon-sparklingwine80percentstatutorydomesticsaleprice+130BIF/L; cigarettes40BIF/stick; fuel210BIF/Lconsumptiontax+75BIF/Lroad/environmentlevy. Qualifiedroute1Julythrough30December2025 only;31Decemberamendmentandotherperiodsnotextended. Wineclassificationandlegallyestablishedbasecertifiedbycaller. https://www.obr.bi/"]
      | none => (BiGlobal.accisesD.filter (fun e => e.appliesTo g.year s x)).map (fun e => (fuelRule g e).toCharge g.year s x)

def valueNotes (g : CanonGlobal) : List String :=
  if (consumptionX g).any (fun (s,x) => invalidValueDate g x || invalidValueFacts g s x) then
    ["Excise statutory-value input: product, origin, date or amount is outside the supported ordinary domestic contract; not computed"]
  else []

def model2025 : GlobalModel :=
  { BiGlobal.model with
    families := BiGlobal.model.families.map fun f =>
      if f.isFamily BiGlobal.excise then { f with run := fun _ g _ => charges g } else f
    unsupported := fun a g => BiGlobal.model.unsupported a g ++ valueNotes g ++ subcategoryNotes g ++ basketNotes g ++ numericNotes g }

def plan2026 : YearPlan :=
  { BiGlobal.Y2026.plan with
    unsupported := fun a g => BiGlobal.Y2026.plan.unsupported a g ++ valueNotes g ++ subcategoryNotes g ++ basketNotes g ++ numericNotes g }

def dated : DatedModel :=
  { base := model2025, years := [model2025.forYear plan2026] }

/- hand arithmetic (LF 2026/2027 art. 90 a) 3 80 %, b) 4 130 BIF/l, b) 6 210 BIF/l, art. 113 75 BIF/l, art. 130 40 BIF/tige):
wine value 12 345 678, 987.654 l: (12345678 x 800 + 987654 x 130) / 1000 = 10 004 937; petrol 12 345.678 l x 285 = 3 518 518. -/
-- provenance: statute (law/lf2026_27_ocr.txt arts. 90, 113, 130)
#guard valueDuty { (default : CanonGlobal) with year := 2026 } { good := .wine, amount := 12345678, quantity := 987654 } { (default : SpendX) with sub := "statutoryExciseValue" } == some 10004937
#guard valueDuty { (default : CanonGlobal) with year := 2026 } { good := .petrol, amount := 0, quantity := 12345678 } { (default : SpendX) with sub := "statutoryExciseValue" } == some 3518518

end BiGlobal.ExciseValues
