import RuGlobal.HouseholdConcepts
import RuTax.Basic
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Ordinary resident property-gift receipts, Tax Code217(18.1),214.10(6),210(6),
224(1.1),225(1.1). Both2025/2026. Source, years, quotes and conditions:
owners/RU/GIFT_PROPERTY_PROFILE.md. Input assessed is the applicable cadastral value
of the transferred share. Other unresolved investment families are not combined here. -/
namespace RuGlobal.GiftProperty
open TaxKernel TaxKernel.Global Lean
open RuGlobal.HouseholdConcepts

def inYear (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

def boolValid (a : Json) (k : String) : Bool :=
  !has a k || (a.getObjValAs? Bool k).toOption.isSome

def ordinary (g : CanonGlobal) (i : Nat) : Bool :=
  let a := ((TaxKernel.K.«adults».arr (hhJ g)).toList)[i]?.getD Json.null
  boolValid a "taxResident" && (a.getObjValAs? Bool "taxResident").toOption.getD true &&
  (g.year != 2026 || (boolValid a "ruForeignAgentDuringYear" && !TaxKernel.K.«ruForeignAgentDuringYear».bool a))

def records (g : CanonGlobal) : List (Transfer × Json) :=
  let raw := (TaxKernel.K.«transfers».arr g.raw).toList
  g.transfers.zipIdx.filterMap fun (t, i) =>
    if t.kind = .gift then some (t, raw[i]?.getD Json.null) else none

def giftValue (r : Json) : Option Int :=
  if TaxKernel.K.«ruDonorKind».str r != "individual" then none else
  let relation := TaxKernel.K.«relation».str r
  if ["spouse", "parent", "child", "grandparent", "grandchild", "sibling"].contains relation then some 0 else
  if !["unrelated", "nieceNephew", "otherRelative"].contains relation ||
     !["home", "realEstate", "land"].contains (TaxKernel.K.«assetKind».str r) then none else
  match (r.getObjValAs? Int "assessed").toOption with
  | some v => if 0 ≤ v then some v else none
  | none => none

def annualGifts (g : CanonGlobal) (person : Nat) : Option Int :=
  ((records g).filter (fun p => p.1.person == person)).foldl (fun total p =>
    match total, giftValue p.2 with
    | some x, some y => some (x + y)
    | _, _ => none) (some 0)

def clearBase (g : CanonGlobal) : Bool :=
  g.disposals.isEmpty && g.household.interest == 0 &&
  g.household.adults.all (fun a => a.pension == 0) &&
  g.incomes.all (fun i => i.kind == .dividend || i.kind == .rent) &&
  (records g).all (fun p => p.1.person < g.household.adults.length)

def otherBase (g : CanonGlobal) (i : Nat) : Int :=
  let x := g.household.capitalGains
  pos (if g.household.adults.length == 1 then x else if i == 0 then half1 x else half2 x)

def charges (g : CanonGlobal) : List Charge :=
  if g.entity == .company || !inYear g || !clearBase g then [] else
  g.household.adults.zipIdx.filterMap fun (_, i) =>
    if !ordinary g i then none else
    match annualGifts g i with
    | none => none
    | some x =>
      let base := otherBase g i
      let due := RuTax.taxOn RuTax.schedInv (base + x) - RuTax.taxOn RuTax.schedInv base
      if due == 0 then none else
      some (flatCharge .pit "НДФЛ: недвижимое имущество, полученное в дар" due
        (event := s!"gift receipts adult {i + 1}") (base := x)
        (statute := "НК РФ ст.217(18.1),214.10(6),210(6),224(1.1),225(1.1),52(6): кадастровая стоимость; отдельная от дивидендов годовая база;2025/2026"))

def notes (g : CanonGlobal) : List String :=
  if g.entity == .company || (records g).isEmpty then [] else
  ["1100 Gift receipts: ordinary resident profile; assessed must be the statutory cadastral amount for the transferred property/share at the registration-year valuation. Annual gifts are grouped by recipient and combined with the existing capitalGains share; dividends remain separate."] ++
  (if !inYear g || !clearBase g then
    ["1100 Gift PIT not computed where the year, recipient index or other investment-family base is unresolved (disposals, interest, pension or other income records); existing taxes retained (grade C)"]
   else g.household.adults.zipIdx.filterMap fun (_, i) =>
    if (records g).any (fun p => p.1.person == i) && (!ordinary g i || (annualGifts g i).isNone) then
      some (s!"1100 Gift PIT for adult {i + 1}: not computed for nonresident/special status, unknown donor/relationship/asset or missing statutory valuation; no ordinary exemption inferred (grade C)")
    else none)

def family : Family :=
  { name := "1100 НДФЛ: недвижимое имущество в дар", covers := [.pit], run := fun _ g _ => charges g }

def model (m : GlobalModel) : GlobalModel :=
  { m with
    families := m.families ++ [family]
    unsupported := fun args g => m.unsupported args g ++ notes g }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }

end RuGlobal.GiftProperty
