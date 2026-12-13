import AuGlobal.CxxConcepts
import TaxKernel.Keys
import TaxKernel.KeyRead
import AuGlobal.FamilyIds
import AuGlobal.ChargeIds

/-!
Australia, national, annual keys2025(2024–25) and2026(2025–26).
ITAA1997 s104-160(5): "disregarded if you acquired the asset before
20 September 1985"; s104-165(2): an individual may "choose to disregard"
gains/losses "from all CGT assets covered by CGT event I1".
s104-165(3): each elected asset remains taxable Australian property until
ownership ceases at a CGT event or Australian residency returns, whichever
is earlier. This current-event correction does not compute that later event.
s115-25(1): a discount gain requires acquisition "at least 12 months before
the CGT event"; s102-5(1) includes the net capital gain in assessable income.
For the verified short-holding branch, include the entire positive gain in
the existing annual ordinary PIT, with no new rate or indexed amount.
Official compilations1July2024/1July2025, full operative words, URL/hash,
annual selection and every condition: cover/SG1/AU_exit_20261127/evidence.json.

Scope: one ordinary natural person, one complete direct shareholding,
verified I1 cessation/basis/acquisition/ordinary PIT, no other capital
adjustments or temporary/transitional regimes. Cessation is restricted to
the selected income year's30June end; that is an implementation boundary,
not a statutory I1 condition. Indirect real property interests, losses,
multiple holdings and part-year threshold changes are outside this branch.
-/
namespace AuGlobal.ExitTreatment
open Lean TaxKernel TaxKernel.Global

def facts : List String :=
  ["auExitI1NaturalPersonVerified", "auExitI1CessationVerified",
   "auExitI1CompleteSingleShareVerified", "auExitI1AssetScopeVerified",
   "auExitI1FiscalBasisVerified", "auExitI1FiscalAcquisitionVerified",
   "auExitI1ResidentYearVerified", "auExitI1NoOtherCapitalAdjustmentsVerified",
   "auExitI1OrdinaryPITScopeVerified"]

/-- Valid ISO date, including leap-year and month-end checks. -/
def isoDate (s : String) : Option Nat := do
  let [ys, ms, ds] := s.splitOn "-" | none
  if ys.length != 4 || ms.length != 2 || ds.length != 2 ||
      !(ys ++ ms ++ ds).toList.all Char.isDigit then none else
  let y ← ys.toNat?
  let m ← ms.toNat?
  let d ← ds.toNat?
  let leap := y % 400 == 0 || (y % 4 == 0 && y % 100 != 0)
  let last := if m == 2 then (if leap then 29 else 28)
    else if [4, 6, 9, 11].contains m then 30 else 31
  if y == 0 || m == 0 || m > 12 || d == 0 || d > last then none
  else some (y * 10000 + m * 100 + d)

/-- The existing I1 gain, with a statutory disregard or full short inclusion. -/
def selected (g : CanonGlobal) : Option (Int × Bool × String) := do
  let c := g.household
  if ![2025, 2026].contains g.year || g.entity != .household ||
      c.adults.length != 1 || !facts.all (fun k => boolField c.raw k false) ||
      c.capitalGains != 0 || !g.incomes.isEmpty || !g.disposals.isEmpty then none else
  let [a] := g.assets | none
  if ![AssetKind.listedShares, .unlistedShares].contains a.kind || a.person != 0 then none else
  let rawAsset := (TaxKernel.K.«assets».arr g.raw).getD 0 Json.null
  let cost := TaxKernel.K.«cost».int rawAsset (-1)
  let gain := TaxKernel.K.«auExitI1FiscalGain».int c.raw (-1)
  if cost < 0 || a.value <= cost || gain <= 0 || gain != a.value - cost then none else
  let rawAdult := (TaxKernel.K.«adults».arr c.raw).getD 0 Json.null
  let departure ← isoDate (TaxKernel.K.«departureDate».str rawAdult)
  let acquisition ← isoDate (TaxKernel.K.«acquisitionDate».str rawAsset)
  if departure != g.year * 10000 + 630 || acquisition > departure then none else
  let choice := TaxKernel.K.«auExitI1AllAssetsChoiceVerified».bool c.raw false
  let noChoice := TaxKernel.K.«auExitI1NoChoiceVerified».bool c.raw false
  if choice && noChoice then none else
  if acquisition < 19850920 then
    some (gain, true, "ITAA1997 s104-160(5): fiscal acquisition before20September1985; I1 gain disregarded;2025/2026")
  else if choice then
    some (gain, true, "ITAA1997 s104-165(2),(3): verified individual all-I1-assets choice; current gain disregarded, asset remains taxable Australian property until earlier qualifying ownership-cessation CGT event or residency return;2025/2026")
  else if noChoice && acquisition >= (g.year - 1) * 10000 + 701 then
    some (gain, false, "ITAA1997 s104-160(1)-(4),s115-25(1),s102-5(1): verified short holding under12months, positive net gain included in full in ordinary annual PIT;2025/2026")
  else none

def adjust (pit : List String → HouseholdLine → Json) (args : List String)
    (g : CanonGlobal) (cs : List Charge) : List Charge :=
  match selected g with
  | none => cs
  | some (gain, disregard, statute) =>
    let date := strField ((TaxKernel.K.«adults».arr g.household.raw).getD 0 Json.null) "departureDate"
    let matching := fun c : Charge => c.oecd == .pit &&
      c.isId AuGlobal.ChargeIds.CgtEventI1 && c.event == s!"departure {date}"
    if (cs.filter matching).length != 1 then cs else
    let tax := if disregard then 0 else
      jsonIncomeTax (pit args (AuGlobal.CxxConcepts.withWages g.household 0 gain)) -
        jsonIncomeTax (pit args g.household)
    if tax < 0 then cs else
    cs.map fun c => if matching c then
      { c with
        base := gain
        relieved := if disregard then 0 else gain
        gross := tax
        credit := 0
        due := tax
        statute := statute }
      else c

def diagnostics (g : CanonGlobal) : List String :=
  if ![2025, 2026].contains g.year ||
      !facts.any (fun k => boolField g.household.raw k false) then [] else
  ["I1 share assessment: only a complete verified single natural-person direct-share holding at30June income-year cessation is covered. Fiscal acquisition before20September1985, an actual all-I1-assets individual choice, or a verified holding under12months with no other capital adjustments determines this branch. Other holdings, losses, indirect real property, temporary/transitional cases and incomplete facts require separate treatment. A valid choice carries taxable Australian property status until the earlier qualifying ownership-cessation CGT event or Australian residency return; that later event is not assessed here."]

def wrap (m : GlobalModel) : GlobalModel :=
  { m with
    families := (m.families.map fun f =>
      if f.id == some AuGlobal.FamilyIds.crossBorderAndTimeConceptsCxx then
        { f with run := fun args g previous => adjust m.pit args g (f.run args g previous) }
      else f),
    unsupported := fun args g => m.unsupported args g ++ diagnostics g }
def dated (d : DatedModel) : DatedModel :=
  { d with base := wrap d.base, years := d.years.map wrap }
end AuGlobal.ExitTreatment
