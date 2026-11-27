import UaGlobal.Pit

/-!
# UA private cash gifts, 2025 and 2026
Tax Code 174.1(ґ),174.2.1-2,174.6,167.2 and XX/10/16-1.
Official URL: https://zakon.rada.gov.ua/laws/show/2755-17
Held editions and hashes are recorded in ownua/LAW_CASH_GIFTS.md.
Other transfer classes are explicitly outside this family.
-/

namespace UaGlobal.Wealth
open TaxKernel TaxKernel.Global

/-- Tax Code arts. 174.1(ґ), 174.6: ordinary private cash gifts use the inheritance
rules. Held official editions 15 June 2025 and 17 September 2026:
../law/and ../law/; hashes/quotes in
ownua/LAW_CASH_GIFTS.md. Plain transfer records denote domestic private cash;
uaTransferAsset and exception flags qualify this input scope. -/
def cashGiftScope (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  let recipient := (arrField g.household.raw "adults").toList.getD t.person Lean.Json.null
  g.entity == .household && t.kind == .gift && t.person < g.household.adults.length
    -- Arts.174.1,174.2.3,165.1.39: explicit noncash or nonresident facts are outside this family.
    && t.homeValue == 0 && t.businessValue == 0 && intField j "realPropertyValue" == 0
    && strField j "assetKind" "cash" == "cash"
    && boolField recipient "resident" true && boolField recipient "taxResident" true
    && boolField g.household.raw "resident" true && boolField g.household.raw "taxResident" true
    && boolField g.raw "resident" true && boolField g.raw "taxResident" true
    && strField j "uaTransferAsset" "cash" == "cash"
    && !(boolField j "uaDonorNonResident" || boolField j "uaRecipientNonResident"
      || boolField j "uaDonorBusiness" || boolField j "uaHistoricSavings")
    && t.relation != .charity

/-- Arts. 174.2.1(a,b), 14.1.263: first/second degree relatives, group-I disability,
orphan or deprived-of-parental-care recipient. The latter statuses are declared
on the transfer. A disabled child's cash is not the art.174.2.1(b) noncash exception. -/
def exemptCashGift (t : Transfer) (j : Lean.Json) : Bool :=
  [.spouse, .child, .grandchild, .parent, .sibling].contains t.relation
    || strField j "relation" == "grandparent"
    || boolField j "uaGroupIDisability" || boolField j "uaOrphan"
    || boolField j "uaDeprivedParentalCare"

def cashGiftCharges (g : CanonGlobal) : List Charge :=
  g.transfers.zipIdx.flatMap fun (t, i) =>
    let j := (arrField g.raw "transfers").toList.getD i Lean.Json.null
    if !cashGiftScope g t j then [] else
    let base := if exemptCashGift t j then 0 else pos t.value
    let event := s!"cash gift {i + 1}, recipient {t.person + 1}"
    [charge .pit "cashGiftIncomeTax" t.value (fun _ => base)
      (fun x => (Schedule.flat 500).tax Rule.unitHalfUp x) (event := event)
      (statute := "ПКУ 174.1(ґ),174.6,174.2.1-2,167.2: Ставка податку становить 5 відсотків; 165.1.39: за винятком грошових виплат у будь-якій сумі; 2025 and 2026"),
     charge .pit "cashGiftMilitaryLevy" t.value (fun _ => base)
      (fun x => (Schedule.flat 500).tax Rule.unitHalfUp x) (event := event)
      (statute := "ПКУ XX/10/16-1(1.2(1),1.3(1)): 5 відсотків від об’єкта оподаткування; 1.7 exempts zero-rated income; ordinary private cash gifts, 2025 and 2026")]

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
       !cashGiftScope g t ((arrField g.raw "transfers").toList.getD i Lean.Json.null))
      then ["Transfer not computed: inheritance, noncash or mixed assets, business donor, nonresident party, historical savings, charity or recipient outside household adults requires separate rules"] else [])


end UaGlobal.Wealth
