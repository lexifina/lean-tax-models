import IdGlobal.Pit
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Indonesia 2025: no inheritance, gift or wealth tax (4300, 4200)

Inheritances are excluded from income (UU PPh Pasal 4 (3) b); gifts between first-degree relatives likewise (Pasal 4 (3) a 2). No net wealth tax. Grade B.
-/

namespace IdGlobal.Transfers
open TaxKernel TaxKernel.Global

-- UU PPh Pasal 4(1): "setiap tambahan kemampuan ekonomis" is income.
-- Pasal 4(3)(a)(2): the gift exception names first-degree lineal family and specified recipients;
-- an explicitly unrelated natural-person recipient is charged unless an exception is stated.
def taxableGiftValue (g : CanonGlobal) : Int :=
  if g.entity != .household || g.household.adults.length != 1 ||
      TaxKernel.K.«giftArt4ExemptRecipient».bool g.raw then 0 else
  -- A top-level household line retains transfer JSON in raw even when the legacy parser leaves g.transfers empty.
  sumInts (((TaxKernel.K.«transfers».arr g.raw).toList).filterMap fun raw =>
    let t := parseTransfer raw
    -- 2 Dec 2026: Pasal 4(3)(a)(2) frees only «keluarga sedarah dalam garis keturunan lurus satu derajat»
    -- (parent and child); a brother, sister, niece, nephew or grandchild is outside it and the gift is income.
    if TaxKernel.K.«kind».str raw == "gift" &&
        ["unrelated", "sibling", "nieceNephew", "grandchild"].contains (TaxKernel.K.«relation».str raw) && t.person == 0 then
      some (pos t.statutoryValue) else none)

def giftFamily : Family :=
  { name := "1100 PPh on non-exempt gift receipts", covers := [.pit],
    run := fun args g _ =>
      let v := taxableGiftValue g
      if v == 0 then [] else
      let c := g.household
      -- selfEmployment enters the existing ordinary PIT scale in full, without a wage expense deduction.
      let a := c.adult1
      let bumped : HouseholdLine := { c with adults := [{ a with selfEmployment := a.selfEmployment + v }] }
      let due := pos (IdGlobal.pitOf args bumped - IdGlobal.pitOf args c)
      [flatCharge .pit "PPh on non-exempt gift receipts" due (base := v)
        (statute := "UU PPh Pasal 4(1), 4(3)(a)(2) as amended by UU 7/2021; ordinary rates Pasal 17(1)(a)")] }

def families : List Family := [giftFamily]

def absent : List Absent :=
  [{ oecd := .estate, why := "No separate inheritance or gift duty; specified receipts are excluded from ordinary income under UU PPh Pasal 4(3)(a-b)" },
   { oecd := .wealth, why := "No net wealth tax; grade B" }]

def notes : List String := []

def unsupported (_ : List String) (g : CanonGlobal) : List String :=
  if ((TaxKernel.K.«transfers».arr g.raw).toList).any (fun raw => TaxKernel.K.«kind».str raw == "gift") then
    ["Gift receipts: only explicitly unrelated single-adult receipts are computed here; other recipient conditions require review under UU PPh Pasal 4(3)(a)(2)"]
  else []

-- provenance: regression (expected values are the model's own output; not evidence of legal correctness)
#guard absent.length == 2

end IdGlobal.Transfers
