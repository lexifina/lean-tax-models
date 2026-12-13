import DkGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead
import TaxKernel.WellFormed

/-!
# DK 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (Boafgiftsloven (15 % / 25 %)): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (none recorded): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)

* **4200 not levied (cited, pass 6, grade B)**: PwC Worldwide Tax Summaries, Denmark, Individual - Other taxes, accessed 2025-05-27 (an archived copy; `law/pwc_indother_wb2025.txt`): formueskat: abolished from 1997 (PwC WWTS Individual - Other taxes, 2025-05-27 (an archived copy))


## 4300 Boafgift og tillægsboafgift (pass 6)
Source: PwC Worldwide Tax Summaries, Denmark, Individual - Other taxes, accessed 2025-05-27 (an archived copy; `law/pwc_indother_wb2025.txt`).
* boafgift 15 %: children and their descendants, stepchildren, parents, 2-year cohabitant; spouse exempt
* tillægsboafgift 25 % on the remainder for other heirs: 15 % + 25 % x 85 % = 36,25 %
* bundfradrag DKK 346 000 (2025, per estate)
-/

namespace DkGlobal.Wealth
open TaxKernel TaxKernel.Global Lean

/-- boafgiftsloven: boafgift 15 %, tillægsboafgift 25 % of the remainder for other heirs; bundfradrag DKK 346 000 (2025) -/
def p6boClass : Relation → Nat
  | .child => 0
  | .grandchild => 0
  | .parent => 0
  | _ => 1
def p6bo : InheritanceTax :=
  { name := "Boafgift og tillægsboafgift", classOf := p6boClass,   classes := [{ allowance := 346000, sched := Schedule.flat 1500 },   { allowance := 346000, sched := Schedule.flat 3625 }],   exemptRelations := [.spouse], lookbackYears := 0,   exemptValue := fun t => if t.kind == .gift then pos t.statutoryValue else 0 }

-- provenance: property (well-formedness of the parameter record)
theorem p6bo_valid : TaxKernel.Global.InheritanceTax.wf p6bo = true := by decide

/- Boafgiftsloven §§ 22–23, 2025 annual gift allowance and tariff. Official statute:
https://www.retsinformation.dk/eli/lta/1995/426 and Skattestyrelsen dated table:
https://skat.dk/borger/gaver-gevinster-og-legater/gaver-saa-meget-maa-du-give (read 2026-11-26).
Only relationships unambiguously within § 22 are charged here. Other gifts need PIT facts. -/
def p6gift : InheritanceTax :=
  { name := "Gaveafgift", classOf := fun _ => 0, classes := [{ allowance := 76900, sched := Schedule.flat 1500 }],
    exemptRelations := [.spouse] }

-- provenance: property (well-formedness of the parameter record)
theorem p6gift_valid : TaxKernel.Global.InheritanceTax.wf p6gift = true := by decide

def giftCharges25 (g : CanonGlobal) : List Charge :=
  p6gift.charges (g.transfers.filter fun t => t.kind == .gift &&
    ([Relation.spouse, .child, .grandchild, .parent].contains t.relation))
    "Boafgiftsloven §§ 22–23; 2025 annual allowance DKK 76 900; spouse exempt"

/-- SL § 4(1)(c), cf. § 5(1)(b): ordinary gifts from unrelated donors enter personal income unless `taxableCashGift` is explicitly `false`. -/
def declaredCashGift (global : CanonGlobal) (transfer : Transfer) (raw : Json) : Bool :=
  -- 2 Dec 2026: Boafgiftsloven § 22, stk. 1 lists the gift circle (descendants, stepchildren,
  -- parents, cohabitants of two years, ...); a brother, sister, niece or nephew is not in it, so the gift is income
  -- under SL § 4, stk. 1, litra c (Den juridiske vejledning C.A.6.2.1: "Personer uden for gavekredsen skal betale
  -- indkomstskat af værdien af modtagne gaver"). `otherRelative` is left out: it may be a grandparent or stepparent (§ 22, stk. 2).
  transfer.kind == .gift && ["unrelated", "sibling", "nieceNephew"].contains (TaxKernel.K.«relation».str raw) && transfer.value > 0 &&
    raw.getObjValD TaxKernel.K.«taxableCashGift».name != Json.bool false && global.entity != .company &&
    (match (TaxKernel.K.«adults».arr global.household.raw)[transfer.person]? with
     | some adult => adult.getObjValD TaxKernel.K.«taxResident».name != Json.bool false
     | none => false)

def giftFactsMissing (global : CanonGlobal) : Bool :=
  global.transfers.zipIdx.any fun (transfer, idx) =>
    transfer.kind == .gift && !([Relation.spouse, .child, .grandchild, .parent].contains transfer.relation) &&
    !declaredCashGift global transfer ((TaxKernel.K.«transfers».arr global.raw)[idx]?.getD Json.null)

/-- The explicit adult annual amount takes precedence over event amounts for that adult. -/
def routeCashGifts0 (global : CanonGlobal) : HouseholdLine :=
  if global.transfers.isEmpty then global.household else
  let declared := (global.transfers.zip (TaxKernel.K.«transfers».arr global.raw).toList).filterMap
    fun (transfer, raw) => if declaredCashGift global transfer raw then some transfer else none
  if declared.isEmpty then global.household else
  let household := global.household.raw
  let adults := (TaxKernel.K.«adults».arr household).toList.zipIdx.map fun (adult, idx) =>
    let amount := isum ((declared.filter (·.person == idx)).map (·.value))
    if amount == 0 || ((adult.getObjVal? TaxKernel.K.«taxableCashGifts».name).bind Json.getInt?).isOk then adult
    else adult.setObjVal! TaxKernel.K.«taxableCashGifts».name (toJson amount)
  { global.household with raw := household.setObjVal! TaxKernel.K.«adults».name (Json.arr adults.toArray) }

/-- Statsskatteloven § 5, stk. 1, litra a (sales of private assets are outside income unless made in trade or
speculation) as applied in Den juridiske vejledning C.C.2.1.3.3.5.2: crypto-currency is as a main rule a
speculation asset, and «Fortjeneste ved salg af aktiver, som er anskaffet med spekulationshensigt, skal medregnes
som personlig indkomst»; no labour-market contribution falls on it. The gain on `disposals[]` records of kind
"crypto" joins the personal income of the adult the record names (through the same route as an income-taxed gift).
A loss is a ligningsmæssigt fradrag and is not applied here: each gain counts, losses are left out. -/
def routeCashGifts (global : CanonGlobal) : HouseholdLine :=
  let h := routeCashGifts0 global
  if global.entity == .company then h else
  let raws := (TaxKernel.K.«disposals».arr global.raw).toList
  let gains : List (Nat × Int) := global.disposals.zipIdx.filterMap fun (d, i) =>
    let r := raws.getD i Json.null
    if TaxKernel.K.«kind».str r == "crypto" && d.proceeds - d.cost - d.costs > 0 then
      some ((TaxKernel.K.«person».nat r), d.proceeds - d.cost - d.costs) else none
  if gains.isEmpty then h else
  let adults := (TaxKernel.K.«adults».arr h.raw).toList.zipIdx.map fun (adult, idx) =>
    let amount := isum ((gains.filter (·.1 == idx)).map (·.2))
    if amount == 0 then adult else adult.setObjVal! TaxKernel.K.«taxableCashGifts».name (toJson (TaxKernel.K.«taxableCashGifts».int adult + amount))
  { h with raw := h.raw.setObjVal! TaxKernel.K.«adults».name (Json.arr adults.toArray) }

set_option linter.unusedVariables false in
def families : List Family :=
  [{ name := "4300 Boafgift og tillægsboafgift", covers := [.estate],
     run := fun args g prev =>
       p6bo.charges (g.transfers.filter (·.kind == .inheritance)) "boafgiftsloven: boafgift 15 %, tillægsboafgift 25 % of the remainder for other heirs; bundfradrag DKK 346 000 (2025)" ++ giftCharges25 g }]

def absent : List Absent :=
  [{ oecd := .wealth, why := "formueskat: abolished from 1997" }]

def notes : List String := ["DK 4300 Boafgift og tillægsboafgift: PwC WWTS Individual - Other taxes, 2025-05-27 (an archived copy) (grade B)"]

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if g.transfers.any (·.kind == .inheritance) then ["4300 the DKK 346 000 bundfradrag belongs to the estate; it is applied per recipient here; charities and the cohabitant rule not modelled"] else [])
  ++ (if giftFactsMissing g
    then ["4300 gifts outside the priced close-family classes need kinship/cohabitation or ordinary income-tax facts"] else [])
  ++ (if g.transfers.any (fun t => t.kind == .gift && !t.prior.isEmpty)
    then ["4300 same-calendar-year gifts and earlier paid duty must be aggregated by donor and recipient"] else [])

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard p6bo.tax { kind := .inheritance, value := 100000, relation := .spouse } == 0
#guard p6bo.tax { kind := .inheritance, value := 1000000, relation := .spouse } == 0
#guard p6bo.tax { kind := .inheritance, value := 100000, relation := .child } == 0
#guard p6bo.tax { kind := .inheritance, value := 1000000, relation := .child } == 98100
#guard p6bo.tax { kind := .inheritance, value := 100000, relation := .sibling } == 0
#guard p6bo.tax { kind := .inheritance, value := 1000000, relation := .sibling } == 237075
#guard p6bo.tax { kind := .inheritance, value := 100000, relation := .unrelated } == 0
#guard p6bo.tax { kind := .inheritance, value := 1000000, relation := .unrelated } == 237075
#guard p6bo.tax { kind := .gift, value := 1000000, relation := .unrelated } == 0

-- Skattestyrelsen 2025 worked examples: (100 000 - 76 900) × 15% = 3 465;
-- (500 000 - 76 900) × 15% = 63 465. Full exemption for spouses (§ 22(3)).
-- provenance: official-example (cited, unverified)
#guard p6gift.tax { kind := .gift, value := 100000, relation := .child } == 3465
#guard p6gift.tax { kind := .gift, value := 500000, relation := .child } == 63465
#guard p6gift.tax { kind := .gift, value := 1000000, relation := .spouse } == 0
end DkGlobal.Wealth
