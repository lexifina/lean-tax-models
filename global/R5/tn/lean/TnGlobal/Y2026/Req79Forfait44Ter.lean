import TnGlobal.Y2026.Forfait
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Tunisia 2026: optional flat-tax regime for small turnover (Code IRPP/IS art. 44 ter; LF 2026 art. 91)

Primary statutory sources (held official copies):
1. Loi n° 2025-17 du 12 décembre 2025 portant loi de finances pour l'année 2026 (JORT n° 148, 12 déc. 2025,
   pp. 4254-4255), art. 91, adding paragraph 1 to Code IRPP/IS art. 44 ter (in force for tax year 2026).
   Official URL: https://www.finances.gov.tn/sites/default/files/2026-01/115725.pdf
   Held copy: exchange/law/TN/tn_lf2026_115725_adj31.pdf
   sha256: 84f96735cc24a3fd90920e83c7fe4de2d0b22c128ada5b48df8a16135f053fc4
   Verbatim Arabic operative text:
   - "1 ـ غير أنه بالنسبة للمعنيين بالأمر ممن لم يتجاوز رقم معاملاتهم سنويا 100.000 دينار ولم يقوموا بعمليات
      توريد ولا يتعاطون تجارة الجملة أو نشاطا من صنف أرباح المهن غير التجارية أو الوساطة ولم يقع إخضاعهم
      للنظام الحقيقي تبعا لعملية مراجعة جبائية يمكنهم دفع ضريبة تقديرية اختيارية سنويا حسب التصنيف الذي
      يعتمد على رقم المعاملات المصرح به تلقائيا أو المعدل كالتالي:"
   - "ـ 4000 دينار للصنف الأول الذي أنجز رقم معاملات في حدود 50000 دينار"
   - "ـ 5000 دينار للصنف الثاني الذي أنجز رقم معاملات بين 50001 إلى 100000 دينار"
   - "ويدفع متعاطي النشاط المنتصب في الأرياف والقرى نصف المبلغ المستوجب."
   - "وتعتبر الضريبة تحررية في حدود أرقام المعاملات المصرح بها تلقائيا مع اعتماد نسبة أرباح صافية تقديرية
      لا تتجاوز %25 من رقم المعاملات المصرح به تلقائيا."
2. Code de l'IRPP et de l'IS (DGI consolidated edition 2025, 16 July 2025), arts. 44 bis, 44 ter, 44 quater.
   Official URL: https://jibaya.tn/docs/code-de-lirpp-et-is-2025/
   Held copy: exchange/law/TN/code2025fr.pdf
   sha256: 0006d25e15d7a9ed1fd844e69c4abbaa012d779c06004369acb225e881fbd885
   Ordinary art. 44 ter tariff (3% for turnover 10,000-100,000 TND) and late-filing surcharge (+50% when annual
   return is filed >30 days after the statutory deadline).

Statutory drafting boundary:
Class 1 covers annual turnover up to 50,000 TND (`0 < t ≤ 50,000.000` TND -> 4,000 TND; 2,000 TND rural).
Class 2 covers annual turnover from 50,001 to 100,000 TND (`50,001.000 ≤ t ≤ 100,000.000` TND -> 5,000 TND;
2,500 TND rural). Turnover strictly between 50,000 and 50,001 TND (`50,000.000 < t < 50,001.000` TND) falls
in neither statutory class as drafted.

Input keys read (2026 household lines only; yields to `TnGlobal.Y2026.Forfait` if `tnForfaitOptionnel: true`
is set on the household, leaving existing `Forfait.lean` and camelCase `selfEmployment` lines untouched):
- Per adult (`household.adults[i]`):
  - `self_employment` (number, TND, millime precision): declared annual turnover under art. 44 ter optional flat tax
  - `tnForfait44Ter` (bool, optional): explicit opt-in (`true`) or opt-out (`false`)
  - `tnForfait44TerTurnover` (number, TND, millime precision): turnover when `tnForfait44Ter: true`
  - `rural` / `tnRural` (bool): established in rural areas or villages (50% reduction)
  - Exclusions (bool, adult or household): `imports` / `tnImports`, `wholesale` / `tnWholesale`,
    `bnc` / `tnBnc`, `intermediation` / `tnIntermediation`, `realRegimeAfterAudit` / `tnRealRegimeAfterAudit`
  - `tnForfaitGapReading` (string, adult or household, default `"literal"`):
    - `"literal"`: 0 TND in `(50,000, 50,001)` TND with statutory boundary note
    - `"ordinary"`: ordinary art. 44 ter 3% tariff on turnover in `(50,000, 50,001)` TND
    - `"class1"`: 4,000 TND (2,000 rural)
    - `"class2"`: 5,000 TND (2,500 rural)
  - `tnForfaitLateFiling30d` (bool, adult or household, default `false`): +50% late-filing surcharge (art. 44 ter)
- Household-level fallback: `tnForfait44Ter: true` with `tnForfait44TerTurnover` when no adult entry is active.
-/

namespace TnGlobal.Y2026.Req79Forfait44Ter
open TaxKernel TaxKernel.Global

/-- Exact turnover in millimes (thousandths of a TND); non-positive or missing returns 0. -/
def millimes (j : Lean.Json) (k : String) : Int :=
  match j.getObjVal? k with
  | .ok (.num n) =>
    if n.mantissa ≤ 0 then 0
    else
      let d : Int := (10 : Int) ^ n.exponent
      (2 * n.mantissa * 1000 + d) / (2 * d)
  | _ => 0

def flagOn (a hh : Lean.Json) (k1 k2 : String) : Bool :=
  boolField a k1 || boolField a k2 || boolField hh k1 || boolField hh k2

/-- How turnover strictly between 50,000 and 50,001 TND (in neither art. 44 ter category) is read: `literal` (no
forfait), the `ordinary` 3 % tariff, or `class1` / `class2`. L057 (reviewer D4 2026-12-12): was a String matched on
literals; a value outside the list is `other`, which computes nothing (as before) and is named in the statute line. -/
inductive GapReading where
  | literal | ordinary | class1 | class2 | other (text : String)
  deriving Repr, BEq, Inhabited

def GapReading.ofString : String → GapReading
  | "literal" => .literal | "ordinary" => .ordinary | "class1" => .class1 | "class2" => .class2 | s => .other s

def GapReading.name : GapReading → String
  | .literal => "literal" | .ordinary => "ordinary" | .class1 => "class1" | .class2 => "class2" | .other s => s

instance : ToString GapReading := ⟨GapReading.name⟩

def gapReadingOf (a hh : Lean.Json) : GapReading :=
  let s := TaxKernel.K.«tnForfaitGapReading».str a ""
  GapReading.ofString (if s != "" then s else TaxKernel.K.«tnForfaitGapReading».str hh "literal")

def isExcluded (a hh : Lean.Json) : Bool :=
  flagOn a hh "tnImports" "imports" ||
  flagOn a hh "tnWholesale" "wholesale" ||
  flagOn a hh "tnBnc" "bnc" ||
  flagOn a hh "tnIntermediation" "intermediation" ||
  flagOn a hh "tnRealRegimeAfterAudit" "realRegimeAfterAudit"

def isRural (a hh : Lean.Json) : Bool :=
  flagOn a hh "tnRural" "rural"

def isLateFiling30d (a hh : Lean.Json) : Bool :=
  TaxKernel.K.«tnForfaitLateFiling30d».bool a || TaxKernel.K.«tnForfaitLateFiling30d».bool hh

/-- Classification of declared annual turnover (in millimes) under LF 2026 art. 91. -/
inductive Band
  | nonPositive
  | class1
  | gap50000To50001
  | class2
  | overCap
  deriving BEq, Repr

def classify (tMillimes : Int) : Band :=
  if tMillimes ≤ 0 then .nonPositive
  else if tMillimes ≤ 50000000 then .class1
  else if tMillimes < 50001000 then .gap50000To50001
  else if tMillimes ≤ 100000000 then .class2
  else .overCap

/-- Compute annual flat tax in whole dinars before late-filing surcharge. -/
def baseTax (tMillimes : Int) (rural : Bool) (gapReading : GapReading) : Int :=
  match classify tMillimes with
  | .nonPositive => 0
  | .class1 => if rural then 2000 else 4000
  | .class2 => if rural then 2500 else 5000
  | .overCap => 0
  | .gap50000To50001 =>
    match gapReading with
    | .ordinary => divR .down (tMillimes * 3) 100000
    | .class1 => if rural then 2000 else 4000
    | .class2 => if rural then 2500 else 5000
    | _ => 0

/-- Apply art. 44 ter para. 2 late-filing surcharge (+50% when filed >30 days after deadline). -/
def dueTax (tMillimes : Int) (rural : Bool) (gapReading : GapReading) (lateFiling30d : Bool) : Int :=
  let amt := baseTax tMillimes rural gapReading
  if lateFiling30d && amt > 0 then amt + amt / 2 else amt

structure Entry where
  idx : Nat
  turnoverMillimes : Int
  rural : Bool
  excluded : Bool
  gapReading : GapReading
  lateFiling30d : Bool
  deriving Repr

/-- Extract active optional flat-tax entries for a 2026 household line.
Yields to `TnGlobal.Y2026.Forfait` if `tnForfaitOptionnel: true` is set on the household. -/
def entries (g : CanonGlobal) : List Entry :=
  if g.entity == .company || TnGlobal.Y2026.Forfait.elected g then []
  else
    let hh := g.household.raw
    let hhOptOut := (TaxKernel.K.«tnForfait44Ter».hasEntry hh && !TaxKernel.K.«tnForfait44Ter».bool hh) ||
                    (TaxKernel.K.«tnForfaitOptionnel».hasEntry hh && !TaxKernel.K.«tnForfaitOptionnel».bool hh)
    let adults := TaxKernel.K.«adults».arr hh
    let adultEntries : List Entry :=
      (List.range adults.size).filterMap fun i =>
        let a := adults[i]!
        let aOptOut := hhOptOut ||
                       (TaxKernel.K.«tnForfait44Ter».hasEntry a && !TaxKernel.K.«tnForfait44Ter».bool a) ||
                       (TaxKernel.K.«tnForfaitOptionnel».hasEntry a && !TaxKernel.K.«tnForfaitOptionnel».bool a)
        let explicitOptIn := TaxKernel.K.«tnForfait44Ter».bool a
        let hasSnake := TaxKernel.K.«self_employment».hasEntry a
        if aOptOut || (!explicitOptIn && !hasSnake) then none
        else
          let t := if explicitOptIn && TaxKernel.K.«tnForfait44TerTurnover».hasEntry a
                   then millimes a "tnForfait44TerTurnover"
                   else millimes a "self_employment"
          some { idx := i + 1, turnoverMillimes := t, rural := isRural a hh,
                 excluded := isExcluded a hh, gapReading := gapReadingOf a hh,
                 lateFiling30d := isLateFiling30d a hh }
    if !adultEntries.isEmpty then adultEntries
    else if TaxKernel.K.«tnForfait44Ter».bool hh then
      let t := millimes hh "tnForfait44TerTurnover"
      [{ idx := 1, turnoverMillimes := t, rural := isRural hh hh,
         excluded := isExcluded hh hh, gapReading := gapReadingOf hh hh,
         lateFiling30d := isLateFiling30d hh hh }]
    else []

def chargeOf (multi : Bool) (e : Entry) : Option Charge :=
  if e.excluded then none
  else
    let amt := dueTax e.turnoverMillimes e.rural e.gapReading e.lateFiling30d
    if amt ≤ 0 then none
    else
      let ev := if multi then s!"adult {e.idx}" else "year"
      let stat :=
        match classify e.turnoverMillimes with
        | .gap50000To50001 =>
          s!"Code IRPP/IS art. 44 ter as amended by LF 2026 (Loi n° 2025-17, JORT n° 148) art. 91 (gap reading: {e.gapReading}); turnover in (50,000, 50,001) TND boundary"
        | _ =>
          "Code IRPP/IS art. 44 ter as amended by LF 2026 (Loi n° 2025-17, JORT n° 148) art. 91: optional annual flat tax of 4,000 TND (turnover <= 50,000 TND) or 5,000 TND (50,001-100,000 TND), 50% in rural areas/villages; liberatory up to declared turnover (deemed net profit <= 25%)"
      some (flatCharge .pit "Impôt forfaitaire optionnel (art. 44 ter, LF 2026 art. 91)" amt
        (event := ev) (bearer := .entity) (statute := stat) (base := e.turnoverMillimes / 1000))

def family : Family :=
  { name := "1100 impôt forfaitaire optionnel par contribuable (art. 44 ter, LF 2026 art. 91)",
    covers := [.pit],
    run := fun _ g _ =>
      let es := entries g
      let multi := es.length > 1
      es.filterMap (chargeOf multi) }

def noteOf (e : Entry) : Option String :=
  if e.excluded then
    some "1100 art. 44 ter optional flat tax (LF 2026 art. 91) not applied: excluded activity or status (imports, wholesale, BNC, intermediation, or real regime following tax audit)"
  else
    match classify e.turnoverMillimes with
    | .nonPositive => none
    | .overCap =>
      some "1100 art. 44 ter optional flat tax (LF 2026 art. 91) not applied: declared annual turnover exceeds the 100,000 TND statutory ceiling"
    | .gap50000To50001 =>
      match e.gapReading with
      | .ordinary =>
        some "1100 art. 44 ter optional flat tax (LF 2026 art. 91): turnover strictly between 50,000 and 50,001 TND falls outside both statutory categories; evaluated under ordinary art. 44 ter 3% tariff (tnForfaitGapReading=ordinary)"
      | .class1 =>
        some "1100 art. 44 ter optional flat tax (LF 2026 art. 91): turnover strictly between 50,000 and 50,001 TND evaluated at Class 1 rate (tnForfaitGapReading=class1)"
      | .class2 =>
        some "1100 art. 44 ter optional flat tax (LF 2026 art. 91): turnover strictly between 50,000 and 50,001 TND evaluated at Class 2 rate (tnForfaitGapReading=class2)"
      | _ =>
        some "1100 art. 44 ter optional flat tax (LF 2026 art. 91): turnover strictly between 50,000 and 50,001 TND falls in neither Class 1 (up to 50,000 TND) nor Class 2 (50,001 to 100,000 TND) as drafted; 0 TND under literal reading (set tnForfaitGapReading to ordinary/class1/class2 for alternative readings)"
    | .class1 | .class2 =>
      some "1100 art. 44 ter optional flat tax (LF 2026 art. 91): liberatory up to declared turnover (deemed net profit <= 25%); payable in two equal instalments by 25 April and 25 October"

def unsupported (g : CanonGlobal) : List String :=
  (entries g).filterMap noteOf

-- Unit guards covering all statutory boundaries, rural reduction, gap readings, and late-filing surcharge
-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard baseTax 0 false GapReading.literal == 0
#guard baseTax (-1000) false GapReading.literal == 0
#guard baseTax 1 false GapReading.literal == 4000
#guard baseTax 50000000 false GapReading.literal == 4000
#guard baseTax 50000000 true GapReading.literal == 2000
#guard baseTax 50000001 false GapReading.literal == 0
#guard baseTax 50000500 false GapReading.literal == 0
#guard baseTax 50000999 false GapReading.literal == 0
#guard baseTax 50000500 false GapReading.ordinary == 1500
#guard baseTax 50000500 true GapReading.ordinary == 1500
#guard baseTax 50000500 false GapReading.class1 == 4000
#guard baseTax 50000500 true GapReading.class1 == 2000
#guard baseTax 50000500 false GapReading.class2 == 5000
#guard baseTax 50000500 true GapReading.class2 == 2500
#guard baseTax 50001000 false GapReading.literal == 5000
#guard baseTax 50001000 true GapReading.literal == 2500
#guard baseTax 100000000 false GapReading.literal == 5000
#guard baseTax 100000000 true GapReading.literal == 2500
#guard baseTax 100000001 false GapReading.literal == 0
#guard baseTax 100001000 false GapReading.literal == 0
#guard dueTax 50000000 false GapReading.literal true == 6000
#guard dueTax 50000000 true GapReading.literal true == 3000
#guard dueTax 50001000 false GapReading.literal true == 7500
#guard dueTax 50001000 true GapReading.literal true == 3750
#guard dueTax 50000500 false GapReading.literal true == 0
#guard millimes (Lean.Json.mkObj [("t", Lean.Json.num (Lean.JsonNumber.fromInt 50000))]) "t" == 50000000
#guard millimes (Lean.Json.mkObj [("t", Lean.Json.num ⟨500005, 1⟩)]) "t" == 50000500
#guard millimes (Lean.Json.mkObj [("t", Lean.Json.num ⟨50000001, 3⟩)]) "t" == 50000001
#guard millimes (Lean.Json.mkObj [("t", Lean.Json.num ⟨50000999, 3⟩)]) "t" == 50000999
#guard millimes (Lean.Json.mkObj [("t", Lean.Json.num (Lean.JsonNumber.fromInt (-50)))]) "t" == 0

end TnGlobal.Y2026.Req79Forfait44Ter
