import TaxKernel.Global
import TaxKernel.Global2.TransferX
import R5Common
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# Libya 2025: stamp duty on transfers of real property (4400)

Stamp Duty Law No 12 of 2004 (قانون ضريبة الدمغة), annexed table, part ثانياً (dispositions, transactions and facts),
as amended by Law No 8 of 2010 (table items 21, 22, 24, 28, 33 replaced; the encyclopaedia of 2016, `m2016.pdf`
pp. 139-146, figures checked on the page image of p. 146):
* item 21: dispositions for consideration whose object is a real right in rem over real estate: **3 %**, borne by the
  person who receives the right (the buyer); exempt: dispositions between banks and lenders and persons on limited
  income or basic pensions, and between ascendants and descendants and between spouses.
* item 22: gratuitous dispositions inter vivos of such rights: 2 % on the recipient (exempt in the direct line and
  between spouses); not computed (gifts are not purchases).
* item 24 in the same official 2016 table (PDF p. 146): "التصرفات بعوض أو بدونه في المنقول التي تتم في الجماهيرية
  العظمى" includes "السيارات وما في حكمها" with 2 % printed in the historical table and liability "على من تلقى
  الحق". The exemption is "التصرفات في السيارات وما في حكمها بعوض أو بدونه التي تتم بين الأصول والفروع وبين الأزواج";
  "لا تسري هذه الضريبة على التصرفات التي تتم في الخارج عند استعمالها في الجماهيرية العظمى". The optional
  per-vehicle-transfer input lyDomesticTransfer states the domestic-place fact. Neither 2025 nor 2026 rate or the
  complete valuation rule has been read, so no vehicle-transfer amount is computed.
* Item 24 also names "المنقولات الأخرى إذا جاوزت قيمة المنقول 100 دينار" in the 2016 table.
  The optional per-record lyItem24OtherMovable=true flag asserts that a stated
  non-real-estate, non-vehicle purchase/gift belongs to this category. The 2025/2026 threshold, rate and
  complete valuation are unread; this flag adds a coverage note only, not an amount.
The duty is on the value of the disposition (the price). Income Tax Law 7/2010 art. 104 repeals the older
Law 2/1986 real-estate tax (Tax Authority 2016 compilation, PDF p. 35); a complete recurrent-property-tax
classification for 2025 or 2026 is unread, and both dated keys leave OECD 4100 unmodelled (see Other.lean).
**Grade A** for the historical text read; currency 2025: grade B, below.
**2025 (pass 3r re-cite, grade B).** The Tax Authority's page of tax laws as served in January 2025 (tax.gov.ly/Law1.aspx,
an archived copy 17/01/2025; `law/ly_tax_laws_list_2025.html`) lists "قانون رقم 7 لسنة 2010 لضريبة الدخل", "قانون رقم (8) لسنة
2010", "قانون ضريبة الجهاد رقم (44) لسنة 1970" with no amending law, while it does list amending acts of other laws
(e.g. "قانون رقم (28) لسنة 1423 بتعديل احكام القانون رقم (2) لسنة 1986"); its regulations page (Law2.aspx, an archived copy
16/01/2025) lists the executive regulation of Law 7/2010; the 2016 encyclopaedia is still served (assets/m2016.pdf,
an archived copy 02/04/2025). Taken as the text in force in 2025; grade B (an official list, not a 2025 consolidation).
-/

namespace LyGlobal
open TaxKernel TaxKernel.Global R5Common Lean

def stamp : TransferDuty :=
  { name := "ضريبة الدمغة على التصرفات العقارية", sched := Schedule.flat 300,
    round := Rule.unitUp }

-- provenance: property (well-formedness of the parameter record)
theorem stamp_valid : TaxKernel.Global.TransferDuty.wf stamp = true := by decide

/-! Law 8/2010 table item 21, Tax Authority official 2016 compilation,
https://tax.gov.ly/assets/m2016.pdf, PDF p. 146: "التصرفات التي تتم بين الأصول والفروع وبين الأزواج"
are exempt. The finance exception is "التصرفات التي تتم بين المصارف وجهات الإقراض وذوي الدخل
المحدود والأشخاص الذين يتقاضون المعاشات الأساسية". The optional purchase flag
lyQualifiedHousingFinanceTransfer=true states that both the lender and counterparty conditions hold.
An absent relation claims no family exception; an unrecognised explicit relation is unclassified. -/
def item21PurchaseJson (g : CanonGlobal) (i : Nat) : Json :=
  ((TaxKernel.K.«purchases».arr g.raw).toList).getD i Json.null

def item21RelationKnown (j : Json) : Bool :=
  let r := TaxKernel.K.«relation».str j
  r == "" || (["spouse", "child", "grandchild", "parent", "grandparent", "sibling",
               "nieceNephew", "otherRelative", "unrelated", "charity"] : List String).contains r

def item21RelatedExempt (j : Json) : Bool :=
  (["spouse", "child", "grandchild", "parent", "grandparent"] : List String).contains (TaxKernel.K.«relation».str j)

def item21Excluded (g : CanonGlobal) (p : Purchase) (i : Nat) : Bool :=
  let j := item21PurchaseJson g i
  p.kind.isRealEstate &&
    (item21RelatedExempt j || TaxKernel.K.«lyQualifiedHousingFinanceTransfer».bool j || !item21RelationKnown j)

/-! Stamp Duty Law 12/2004 art. 10, Tax Authority official 2016 compilation,
https://tax.gov.ly/assets/m2016.pdf, PDF p. 125, SHA-256
2bbd8962f6d55ac6a2f7306b36e8e99dc80b4a7e25a210c50c7cd0f35d4338e0:
"جبر ما دون خمسمائة درهم بالزيادة إلى خمسمائة درهم ؛ وجبر مايزيد عن خمسمائة درهم
ودون الالف إلي ألف درهم". The 2016 item-21 rate is 3 %. In half-LYD units,
the rounded due is ceil((3 * price / 100) * 2), or ceil(3 * price / 50).
An odd number of half-LYD units cannot be expressed by the global output's
whole-LYD Int; for an even number, whole-LYD rounding up gives the exact due.
The 2025/2026 operative wording and rate have not been separately read. -/
def item21HalfDinarDuty (p : Purchase) : Bool :=
  p.kind.isRealEstate && p.price > 0 && (divR .up (3 * p.price) 50) % 2 != 0

/- O6C pin (13 Dec 2026): 3 % of 1,000 = 30 LYD = 60 half-dinar units (even: whole LYD); 3 % of 1,010 = 30.30 LYD,
   rounded up to 30.5 = 61 half-dinar units (odd). -/
-- provenance: statute (Law 12/2004 art. 10 rounding; Law 8/2010 table item 21, 3 %)
#guard item21HalfDinarDuty { kind := .realEstate, price := 1000 } = false ∧ item21HalfDinarDuty { kind := .realEstate, price := 1010 } = true

/-! A paid real-property disposition needs a stated value. Law 8/2010 table
item 21 says "التصرفات بعوض التي محلها حق من الحقوق العينية الأصلية على
العقار"; Law 12/2004 art. 13 says "وعلى الأخص قيمة المعاملات التي تتضمنها،
فإذا لم تكن مستوفية لهذه العناصر وجب تقديم إقرار إضافي بها". Tax Authority
2016 compilation, https://tax.gov.ly/assets/m2016.pdf, PDF pp. 125, 146,
SHA-256 2bbd8962f6d55ac6a2f7306b36e8e99dc80b4a7e25a210c50c7cd0f35d4338e0.
The historical 3% item-21 figure remains unread for 2025 and 2026. -/

def transfers : Family :=
  { name := "4400 ضريبة الدمغة (التصرفات العقارية)", covers := [.transactions],
    run := fun _ g _ =>
      let excluded := (g.purchases.zipIdx.filter fun (p, i) =>
        item21Excluded g p i || (p.kind.isRealEstate && p.price <= 0) || item21HalfDinarDuty p).map
        fun (_, i) => s!"purchase {i + 1}"
      (stamp.charges g.purchases
        "Stamp Duty Law 12/2004, table part 2 item 21 as replaced by Law 8/2010 (3 % on recipient; direct-line, spouse and qualifying finance exceptions in the 2016 table)").filter
        fun ch => !(excluded.contains ch.event) }

def item22GiftJson (g : CanonGlobal) (i : Nat) : Json :=
  ((TaxKernel.K.«transfers».arr g.raw).toList).getD i Json.null

/-! Law 8/2010 table item 22 (Tax Authority 2016 compilation, PDF p. 146):
"التصرفات بدون عوض بين الأحياء التي محلها حق من الحقوق العينية الأصلية على العقار";
"التصرفات التي تتم بين الأصول والفروع وبين الأزواج" are exempt. The 2016 table prints 2 %,
but neither dated figure nor the complete gift valuation rule has been read for 2025 or 2026.
Law 12/2004 art. 13 (same official 2016 compilation, PDF p. 125) requires
"وعلى الأخص قيمة المعاملات التي تتضمنها، فإذا لم تكن مستوفية لهذه العناصر وجب تقديم إقرار إضافي بها".
Source: https://tax.gov.ly/assets/m2016.pdf, held R5/ly/law/m2016.pdf, SHA-256
2bbd8962f6d55ac6a2f7306b36e8e99dc80b4a7e25a210c50c7cd0f35d4338e0. -/
def item22Unsupported (g : CanonGlobal) : List String :=
  (transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if t.kind != .gift then none else
    let j := item22GiftJson g i
    if item21RelatedExempt j then none else
    match realPropertyPart t x with
    | none => some s!"stamp duty gift {i + 1}: real-property part not stated; no charge computed"
    | some v =>
      if v <= 0 then
        if (x.assetKind.map (·.isRealEstate)).getD false then
          some s!"stamp duty gift {i + 1}: real-property value/part not stated as positive; 2016 Law 12/2004 art. 13 requires a transaction value or additional declaration; current-year valuation unread; no charge computed"
        else none
      else if TaxKernel.K.«relation».str j == "" || !item21RelationKnown j then
        some s!"stamp duty gift {i + 1}: recipient relationship not classified; no charge computed"
      else some s!"stamp duty gift {i + 1}: real-property gift under 2016 table item 22 not computed (2016 table 2 %; current-year figure and valuation unread)"

/-! Item 24 is limited to domestic movable dispositions; a held or registered vehicle alone is not one.
An explicit false lyDomesticTransfer states a disposition abroad. An absent place or recipient relationship is
reported rather than inferred. Direct-line and spouse transfers are exempt in the held 2016 table. -/
def item24Domestic (j : Json) : Option Bool :=
  match j.getObjVal? TaxKernel.K.«lyDomesticTransfer».name with
  | .ok (.bool b) => some b
  | _ => none

def item24VehicleNote (j : Json) (label : String) : Option String :=
  if item21RelatedExempt j then none else
  match item24Domestic j with
  | some false => none
  | none => some s!"stamp duty {label}: place of vehicle transfer not stated; 2016 table item 24 domestic condition not classified; no charge computed"
  | some true =>
    if TaxKernel.K.«relation».str j == "" || !item21RelationKnown j then
      some s!"stamp duty {label}: recipient relationship not classified; no charge computed"
    else
      some s!"stamp duty {label}: domestic vehicle transfer under 2016 table item 24 not computed (2025/2026 rate and valuation unread)"

def item24VehicleUnsupported (g : CanonGlobal) : List String :=
  (g.purchases.zipIdx.filterMap fun (p, i) =>
    if p.kind == .vehicle then item24VehicleNote (item21PurchaseJson g i) s!"vehicle purchase {i + 1}" else none)
  ++ ((transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if t.kind == .gift && x.assetKind == some AssetKind.vehicle then
      item24VehicleNote (item22GiftJson g i) s!"vehicle gift {i + 1}"
    else none)

/-! The flag states classification as item 24's other movable. A canonical asset kind alone does not
resolve that statutory category. The vehicle-specific family exemption is not applied to this category. -/
def item24OtherMovableNote (j : Json) (label : String) : Option String :=
  if !TaxKernel.K.«lyItem24OtherMovable».bool j then none else
  match item24Domestic j with
  | some false => none
  | none => some s!"stamp duty {label}: place of other-movable transfer not stated; 2016 table item 24 domestic condition not classified; no charge computed"
  | some true =>
    some s!"stamp duty {label}: domestic other-movable transfer: current-year item 24 threshold, rate and valuation unread; no charge computed"

def item24OtherMovableUnsupported (g : CanonGlobal) : List String :=
  (g.purchases.zipIdx.filterMap fun (p, i) =>
    if !p.kind.isRealEstate && p.kind != .vehicle then
      item24OtherMovableNote (item21PurchaseJson g i) s!"movable purchase {i + 1}"
    else none)
  ++ ((transfersX g).zipIdx.filterMap fun ((t, x), i) =>
    if t.kind != .gift then none else
    match x.assetKind with
    | some k =>
      if !k.isRealEstate && k != .vehicle then
        item24OtherMovableNote (item22GiftJson g i) s!"movable gift {i + 1}"
      else none
    | none => none)

def transfersUnsupported (g : CanonGlobal) : List String :=
  (g.purchases.zipIdx.filterMap fun (p, i) =>
    if p.kind.isRealEstate && p.price <= 0 then
      some s!"stamp duty purchase {i + 1}: consideration/value not stated as a positive amount; Law 8/2010 table item 21 covers dispositions for consideration and Law 12/2004 art. 13 requires a transaction value or additional declaration; no charge computed"
    else if p.kind.isRealEstate && !item21RelationKnown (item21PurchaseJson g i) then
      some s!"stamp duty purchase {i + 1}: relationship not classified; no charge computed"
    else if item21HalfDinarDuty p && !item21Excluded g p i then
      some s!"stamp duty purchase {i + 1}: 2016 Law 12/2004 art. 10 rounds this proportional duty to a half-LYD amount; whole-LYD output cannot represent it; current-year rule unread; no charge computed"
    else none)
  ++ item22Unsupported g ++ item24VehicleUnsupported g ++ item24OtherMovableUnsupported g

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard stamp.amount { kind := .home, price := 500000 } == 15000
#guard stamp.amount { kind := .listedShares, price := 500000 } == 0



end LyGlobal
