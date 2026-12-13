import UaGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.Global2.InputVocab

/-!
# UA private cash gifts, 2025 and 2026
Tax Code 174.1(ґ),174.2.1-2,174.6,167.2 and XX/10/16-1.
Official URL: https://zakon.rada.gov.ua/laws/show/2755-17
Held editions and hashes are recorded in ownua/LAW_CASH_GIFTS.md.
Other transfer classes are explicitly outside this family.
-/

namespace UaGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- L057 (reviewer D15 2026-12-12): the asset of a gift record as this model reads it (`assetKind`, `uaTransferAsset`; an
absent field reads as cash): a typed value, so the scope test compares a constructor, not text. Only cash is
declared: no rule of the model computes a noncash gift (`unsupported` lists it as not computed), and a value the model
does not declare is reported under `"assumedInputs"` (`assetNotes`). -/
inductive GiftAsset where
  | cash
  | other (text : String)
  deriving Repr, BEq, DecidableEq

def GiftAsset.ofText : String → GiftAsset
  | "cash" => .cash
  | t => .other t

def GiftAsset.declared (t : String) : Bool := GiftAsset.ofText t == .cash

/-- Tax Code arts. 174.1(ґ), 174.6: ordinary private cash gifts use the inheritance
rules. Held official editions 15 June 2025 and 17 September 2026:
../law/ptk_wb20250620.txt and ../law/ptk_wb20261012.html; hashes/quotes in
ownua/LAW_CASH_GIFTS.md. Plain transfer records denote domestic private cash;
uaTransferAsset and exception flags qualify this input scope. -/
def cashGiftScope (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  let recipient := (TaxKernel.K.«adults».arr g.household.raw).toList.getD t.person Lean.Json.null
  g.entity == .household && t.kind == .gift && t.person < g.household.adults.length
    -- Arts.174.1,174.2.3,165.1.39: explicit noncash or nonresident facts are outside this family.
    && t.homeValue == 0 && t.businessValue == 0 && TaxKernel.K.«realPropertyValue».int j == 0
    && GiftAsset.ofText (TaxKernel.K.«assetKind».str j TaxKernel.K.«cash».name) == .cash
    && TaxKernel.K.«resident».bool recipient true && TaxKernel.K.«taxResident».bool recipient true
    && TaxKernel.K.«resident».bool g.household.raw true && TaxKernel.K.«taxResident».bool g.household.raw true
    && TaxKernel.K.«resident».bool g.raw true && TaxKernel.K.«taxResident».bool g.raw true
    && GiftAsset.ofText (TaxKernel.K.«uaTransferAsset».str j TaxKernel.K.«cash».name) == .cash
    && !(TaxKernel.K.«uaDonorNonResident».bool j || TaxKernel.K.«uaRecipientNonResident».bool j
      || TaxKernel.K.«uaDonorBusiness».bool j || TaxKernel.K.«uaHistoricSavings».bool j)
    && t.relation != .charity

/-- Arts. 174.2.1(a,b), 14.1.263: first/second degree relatives, group-I disability,
orphan or deprived-of-parental-care recipient. The latter statuses are declared
on the transfer. A disabled child's cash is not the art.174.2.1(b) noncash exception. -/
def exemptCashGift (t : Transfer) (j : Lean.Json) : Bool :=
  [.spouse, .child, .grandchild, .parent, .sibling].contains t.relation
    || TaxKernel.K.«relation».str j == "grandparent"
    || TaxKernel.K.«uaGroupIDisability».bool j || TaxKernel.K.«uaOrphan».bool j
    || TaxKernel.K.«uaDeprivedParentalCare».bool j

def cashGiftCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.flatMap fun (t, i) =>
    let j := (TaxKernel.K.«transfers».arr g.raw).toList.getD i Lean.Json.null
    if !cashGiftScope g t j then [] else
    let base := if exemptCashGift t j then 0 else pos t.value
    let event := s!"cash gift {i + 1}, recipient {t.person + 1}"
    [charge .pit "cashGiftIncomeTax" t.value (fun _ => base)
      (fun x => (Schedule.flat 500).tax Rule.unitHalfUp x) (event := event)
      (statute := "ПКУ 174.1(ґ),174.6,174.2.1-2,167.2: Ставка податку становить 5 відсотків; 165.1.39: за винятком грошових виплат у будь-якій сумі; 2025 and 2026"),
     charge .pit "cashGiftMilitaryLevy" t.value (fun _ => base)
      (fun x => (Schedule.flat 500).tax Rule.unitHalfUp x) (event := event)
      (statute := "ПКУ XX/10/16-1(1.2(1),1.3(1)): 5 відсотків від об’єкта оподаткування; 1.7 exempts zero-rated income; ordinary private cash gifts, 2025 and 2026")]

/-- L057 (reviewer D15): every gift record's `assetKind` / `uaTransferAsset` the model does not declare (`GiftAsset`), for
`"assumedInputs"`. -/
def assetNotes (g : CanonGlobal) : List String :=
  (TaxKernel.K.«transfers».arr g.raw).toList.zipIdx.flatMap fun (j, i) =>
    [("assetKind", TaxKernel.K.«assetKind».str j TaxKernel.K.«cash».name),
     ("uaTransferAsset", TaxKernel.K.«uaTransferAsset».str j TaxKernel.K.«cash».name)].filterMap fun (k, t) =>
      vocabNote s!"transfers[{i}].{k}" "the UA gift assets (cash)" t (GiftAsset.declared t)

-- provenance: property (L057 reviewer D15: the reader declares cash only and reports any other given value)
#guard GiftAsset.ofText "cash" == .cash && GiftAsset.ofText "home" == .other "home" && GiftAsset.declared "cash" && !GiftAsset.declared "shares"
#guard assetNotes { (default : CanonGlobal) with raw := Lean.Json.mkObj [("transfers", Lean.Json.arr #[Lean.Json.mkObj [("assetKind", "home")], Lean.Json.mkObj []])] } ==
  ["transfers[0].assetKind \"home\" is not in the UA gift assets (cash): no rule of the model by that value meets it"]

def families : List Family :=
  [{ name := "1100 Private cash gifts", covers := [.pit],
     run := fun _ g _ => cashGiftCharges g }]


def absent : List Absent :=
  [{ oecd := .wealth, why := "net wealth tax: none" },
   { oecd := .estate, why := "inheritance / gift tax: none as such; PIT on inheritances and gifts 0 % (family), 5 % (other residents), 18 % (non-residents) (1100)" }]

def notes : List String :=
  ["Private cash gifts: Tax Code174.1(ґ),174.2.1-2,174.6,167.2 and XX/10/16-1; 2025/2026 held official editions"]

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  (if g.transfers.isEmpty then [] else
    ["UA transfer scope: plain gift records denote cash from a resident private individual to a resident household recipient; assetKind, realPropertyValue and uaTransferAsset select the asset; resident/taxResident false on the recipient or household/top level excludes resident treatment; uaDonorBusiness, uaDonorNonResident, uaRecipientNonResident and uaHistoricSavings identify cases outside this family; status flags on the transfer declare group-I disability, orphan or deprived-of-parental-care eligibility; extraordinary targeted assistance exemptions are not modelled"])
  ++ (if g.transfers.zipIdx.any (fun (t, i) =>
       !cashGiftScope g t ((TaxKernel.K.«transfers».arr g.raw).toList.getD i Lean.Json.null))
      then ["Transfer not computed: inheritance, noncash or mixed assets, business donor, nonresident party, historical savings, charity or recipient outside household adults requires separate rules"] else [])


end UaGlobal.Wealth
