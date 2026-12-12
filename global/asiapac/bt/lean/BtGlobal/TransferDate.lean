import TaxKernel.Global2
import TaxKernel.Keys

/-!
Bhutan property-transfer dates and land/building scope, both 2025 and 2026.
POTT Rules 2020 r.3 keys applicability to a valid application; the definition of
property transfer tax keys the event to the registered-title transfer. Impossible
calendar dates cannot locate that event. No rate or exemption is changed here.
Official source, version, hash and conditions: owners/BT/TRANSFER_SCOPE.md.
Explicit property or transfer assetKind outside the land/building class receives no
land/building tariff. POTT Rules 2020 rules 5 and 7 distinguish those classes from
motor vehicles in rules 9-11; conditions and official evidence: owners/BT/TRANSFER_ASSET_SCOPE.md.
The whole-year convention for an absent date is retained. An explicit transfer
date takes precedence over the line date; null follows the existing absent rule.
-/

namespace BtGlobal.TransferDate
open TaxKernel TaxKernel.Global Lean

def calendarDate (s : String) : Bool :=
  match s.splitOn "-" with
  | [year, month, day] =>
    match year.toNat?, month.toNat?, day.toNat? with
    | some y, some m, some d =>
      let leap := y % 400 == 0 || (y % 4 == 0 && y % 100 != 0)
      let feb := if leap then 29 else 28
      year.length == 4 && month.length == 2 && day.length == 2 &&
        decide (0 < y ∧ 1 ≤ m ∧ m ≤ 12) &&
        decide (1 ≤ d ∧ d ≤ ([31,feb,31,30,31,30,31,31,30,31,30,31] : List Nat).getD (m - 1) 0)
    | _, _, _ => false
  | _ => false

def dateOk (g : CanonGlobal) (t : Json) : Bool :=
  match TaxKernel.K.«date».propVal t with
  | some (.str s) => calendarDate s
  | some _ => false
  | none =>
    match TaxKernel.K.«date».propVal g.raw with
    | none => true
    | some (.str s) => calendarDate s
    | _ => false

/-- The existing family computes land/buildings. An explicit different or unreadable
asset class must not acquire that tariff. Absent/null retains the existing property contract. -/
def kindNote (j : Json) (path : String) : Option String :=
  match TaxKernel.K.«assetKind».propVal j with
  | none => none
  | some (.str s) =>
    if ["land", "building", "realestate", "home", "apartment"].contains s.toLower then none
    else some (path ++ ": asset class " ++ s ++ " is outside the computed land/building transfer family; not computed (POTT Rules 5, 7, 9-11)")
  | some _ => some (path ++ ": unreadable asset class; land/building transfer tax not computed")

def assetScopeNote (g : CanonGlobal) (t : Json) : Option String :=
  let recordNote := kindNote t "transfer.assetKind"
  match propObj? g.raw with
  | none => recordNote
  | some p =>
    match kindNote p "property.assetKind" with
    | none => recordNote
    | some why => some why

def charges (l : TransferLevy) (g : CanonGlobal) : List Charge :=
  match readTransfers g.raw with
  | .list ts => ts.zipIdx.filterMap fun (t, k) =>
      if dateOk g t && (assetScopeNote g t).isNone then l.chargeAt g t (k + 1) else none
  | _ => []

def notes (l : TransferLevy) (g : CanonGlobal) : List String :=
  if l.forEntity g then
    match readTransfers g.raw with
    | .list ts => ts.zipIdx.filterMap fun (t, k) =>
        if !dateOk g t then
          some (l.head ++ s!" transfer {k + 1}: invalid calendar date; not computed")
        else match assetScopeNote g t with
          | some why => some (l.head ++ s!" transfer {k + 1}: " ++ why)
          | none => match l.statusAt g t (k + 1) with
            | .note why => some (l.head ++ ": not computed: " ++ why)
            | _ => none
    | _ => l.notes g
  else []

def family (name : String) (ls : List PropertyLevy) (ts : List TransferLevy) : Family :=
  { propertyLevyFamily name ls ts with
    run := fun _ g _ => ls.flatMap (·.charges g) ++ ts.flatMap (fun l => charges l g) }

def familyNotes (ls : List PropertyLevy) (ts : List TransferLevy) (g : CanonGlobal) : List String :=
  (ls.filterMap (·.note? g) ++ ts.flatMap (fun l => notes l g)).eraseDups

end BtGlobal.TransferDate
