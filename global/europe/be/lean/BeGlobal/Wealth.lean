import BeGlobal.Pit
import TaxKernel.Global2
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# BE 2025: Wealth family not reached (grade C)

* 4300 Inheritance and gift tax (Code des droits de succession (Région de Bruxelles-Capitale)): tried not read in the P6 pass; would unlock: the act's 2025 classes, allowances and tariff (or a provision showing the tax is not levied)
* 4200 Net wealth tax (taxe annuelle sur les comptes-titres (CDTD art. 151 ff.)): tried not read in the P6 pass; would unlock: the act's 2025 rates and allowances (or a provision showing no wealth tax is levied)
-/

namespace BeGlobal.Wealth
open TaxKernel TaxKernel.Global

/- VCF arts.2.8.1.0.1,2.8.3.0.1,2.8.4.1.1(2), official versions31Dec2025/31Dec2026,
read 2026-11-26; the current official VCF version valid31Dec2026 retains art2.8.4.1.1(2): 3% rechte lijn/partners and7% alle andere personen. Registered ordinary financial-property gifts in Flanders:
3% direct line and partners,7% other recipients. The supplied value is the
statutory exchange quotation at the first day of the event month.
https://codex.vlaanderen.be/PrintDocument.ashx?id=1023499&datum=2025-12-31&geannoteerd=false&print=false -/
def registeredGift25 (g : CanonGlobal) (t : Transfer) (j : Lean.Json) : Bool :=
  (g.year == 2025 || g.year == 2026) && g.transfers.length == 1 && t.kind == .gift &&
  -- VCF art. 2.8.4.1.1 § 2, 2°: «7% voor een verkrijging door alle andere personen».
  t.prior.isEmpty && t.relation != .charity && TaxKernel.K.«region».str g.raw == "Flanders" &&
  TaxKernel.K.«registered».bool j && (TransferX.ofJson j).assetKind == some .listedShares

def giftCharges25 (g : CanonGlobal) : List Charge :=
  let js := (TaxKernel.K.«transfers».arr g.raw).toList
  g.transfers.zipIdx.filterMap fun (t, i) =>
    if registeredGift25 g t (js.getD i Lean.Json.null) then
      let rate := if [Relation.spouse, .child, .grandchild, .parent].contains t.relation then 300 else 700
      some (charge .estate "Schenkbelasting (Vlaanderen)" t.statutoryValue (fun v => pos v)
        (fun v => divR .down (pos v * rate) BP) (event := s!"gift {i + 1}") (level := .state)
        (statute := "VCF arts.2.8.1.0.1,2.8.3.0.1,2.8.4.1.1(2), versions31Dec2025/31Dec2026: registered movable gift3/7%; statutory valuation"))
    else none



/-- VCF arts. 2.7.1.0.1, 2.7.3.3.1, 2.7.4.1.1 and 2.7.5.0.1.
Official dated 31 December 2025 text; tariffs effective 1 September 2018.
https://codex.vlaanderen.be/PrintDocument.ashx?id=1023499&datum=2025-12-31&geannoteerd=false&print=false
Complete ordinary adult inheritance shares, statutory net values supplied.
Partner, disability, minority, business, foreign and other reliefs excluded. -/
def ordinaryEstate25 (g : CanonGlobal) : Bool :=
  g.year == 2025 && (TaxKernel.K.«eventDate».str g.raw).startsWith "2025" &&
  (TaxKernel.K.«deathDate».str g.raw).startsWith "2025" &&
  TaxKernel.K.«region».str g.raw == "Flanders" && !g.transfers.isEmpty &&
  g.assets.isEmpty && g.purchases.isEmpty &&
  TaxKernel.K.«beEstateCompleteFacts».bool g.raw &&
  TaxKernel.K.«beOneResidentDecedentWholeNetEstateShares».bool g.raw &&
  TaxKernel.K.«beAllNetMovableAndImmovableValuesConfirmed».bool g.raw &&
  TaxKernel.K.«beFlemishFiveYearLocationConfirmed».bool g.raw &&
  TaxKernel.K.«beLegalRelationshipClassConfirmed».bool g.raw &&
  TaxKernel.K.«beNoPartnerDisabilityMinorityOrOtherRelief».bool g.raw &&
  TaxKernel.K.«beNoHistoryForeignCreditsBusinessOrSpecialAssets».bool g.raw &&
  TaxKernel.K.«beAllHeirsAndPersonsComplete».bool g.raw &&
  TaxKernel.K.«beImmovableValueIsNotExemptFamilyHome».bool g.raw &&
  g.transfers.all (fun t => t.kind == .inheritance && t.prior.isEmpty &&
    t.businessValue == 0 && t.statutoryValue > 0 && t.homeValue >= 0 &&
    t.homeValue <= t.statutoryValue &&
    [Relation.child, .grandchild, .parent, .sibling, .nieceNephew, .unrelated].contains t.relation &&
    g.transfers.all (fun u => u.person != t.person || u.relation == t.relation))

def estateClass25 (r : Relation) : Nat :=
  if [Relation.child, .grandchild, .parent].contains r then 0 else if r == .sibling then 1 else 2
def estateSchedule25 (cl : Nat) : Schedule :=
  if cl == 0 then Schedule.ofList [(0,300),(50000,900),(250000,2700)]
  else if cl == 1 then Schedule.ofList [(0,2500),(35000,3000),(75000,5500)]
  else Schedule.ofList [(0,2500),(35000,4500),(75000,5500)]

/-- Small-acquisition credit in ticks times 30, retaining the exact
statutory fractions until the final whole-EUR charge. -/
def estateSmallCreditTicks30 (cl : Nat) (v : Int) : Int :=
  if cl == 0 then (if v <= 50000 then pos (50000 - v) * 3000 else 0)
  else if v <= 18750 then pos v * 30000
  else if v <= 75000 then pos (75000 - v) * BP else 0

def estateSameHeir25 (a b : Transfer) : Bool := a.person == b.person && a.relation == b.relation
def estatePerHeir25 (ts : List Transfer) : List Transfer :=
  ts.foldl (fun acc t =>
    if acc.any (estateSameHeir25 · t) then
      acc.map fun u => if estateSameHeir25 u t then
        { u with value := u.statutoryValue + t.statutoryValue, assessed := -1, homeValue := u.homeValue + t.homeValue } else u
    else acc ++ [t]) []
def estateHeirDue25 (t : Transfer) : Int :=
  let cl := estateClass25 t.relation
  let v := t.statutoryValue
  let sched := estateSchedule25 cl
  let ticks := if cl == 0 then sched.ticks t.homeValue + sched.ticks (v - t.homeValue)
    else sched.ticks v
  divR .down (pos (ticks * 30 - estateSmallCreditTicks30 cl v)) (BP * 30)
def estateDue25 (ts : List Transfer) : Int :=
  let heirs := estatePerHeir25 ts
  let separate := (heirs.filter (fun t => estateClass25 t.relation < 2)).foldl
    (fun total t => total + estateHeirDue25 t) 0
  let otherBase := (heirs.filter (fun t => estateClass25 t.relation == 2)).foldl
    (fun total t => total + t.statutoryValue) 0
  separate + divR .down (pos ((estateSchedule25 2).ticks otherBase * 30 -
    estateSmallCreditTicks30 2 otherBase)) (BP * 30)
def estateCharges25 (g : CanonGlobal) : List Charge :=
  if ordinaryEstate25 g then
    [charge .estate "Erfbelasting (Vlaanderen)"
      (g.transfers.foldl (fun total t => total + t.statutoryValue) 0) id
      (fun _ => estateDue25 g.transfers) (event := "estate") (level := .state)
      (statute := "VCF 2.7.1.0.1,2.7.3.3.1,2.7.4.1.1,2.7.5.0.1, dated31Dec2025: ordinary adult estate; separate movable/immovable bases for lineal heirs, per-heir sibling tariff, combined other group; small-acquisition credit; complete statutory net values supplied")]
  else []
def gifts25 : Family := { name := "4300 Schenkbelasting (Vlaanderen2025)", covers := [.estate], run := fun _ g _ => giftCharges25 g ++ estateCharges25 g }

def families : List Family := [gifts25]

def absent : List Absent :=
  []

def notes : List String := []

set_option linter.unusedVariables false in
def unsupported (args : List String) (g : CanonGlobal) : List String :=
  (if !g.transfers.isEmpty && (giftCharges25 g).isEmpty && (estateCharges25 g).isEmpty then ["4300 inheritance/gift: region, registration, valuation or relief facts outside Flanders2025/2026 registered financial gifts (grade C)"] else if g.transfers.isEmpty && !g.assets.isEmpty then ["4300 Inheritance and gift tax: not modelled (grade C: not read in the P6 pass)"] else [])
  ++ (if !g.transfers.isEmpty || !g.assets.isEmpty then ["4200 Net wealth tax: not modelled (grade C: not read in the P6 pass)"] else [])


end BeGlobal.Wealth
