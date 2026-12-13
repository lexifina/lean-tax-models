import CzGlobal.Pit
import CzGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-!
# Czechia: optional inputs read by the 2025 model and the 2026 key (absent by default)

| Key (adult) | Provision |
|---|---|
| `selfEmploymentRevenue`, `flatExpenseBp` (8000, 6000, 4000, 3000) | zákon o daních z příjmů § 7 odst. 7 (flat-rate expenses of 80, 60, 40 or 30 % of revenue, on revenue up to CZK 2,000,000) |

A line without these keys is unchanged. The optional receipts feed the year's ordinary household rules;
income tax, contributions and any refundable child bonus remain on their respective lines.
-/

namespace CzGlobal.Cover
open TaxKernel TaxKernel.Global Lean

def arr (j : Json) : List Json := match j with | .arr a => a.toList | _ => []
def has (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with | .ok .null => false | .ok _ => true | .error _ => false
def co (g : CanonGlobal) : Json := g.raw.getObjValD TaxKernel.K.«company».name
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD TaxKernel.K.«adults».name)
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the HouseholdLine, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD TaxKernel.K.«adults».name with
    | .arr xs => j.setObjVal! TaxKernel.K.«adults».name (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? TaxKernel.K.«household».name with
    | .ok h => g.raw.setObjVal! TaxKernel.K.«household».name (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? TaxKernel.K.«company».name with
    | .ok c => g.raw.setObjVal! TaxKernel.K.«company».name (c.setObjVal! TaxKernel.K.«profit».name (toJson p)) | .error _ => g.raw }


private def usesRevenue (adult : Json) : Bool :=
  TaxKernel.K.«selfEmploymentRevenue».has adult && !TaxKernel.K.«czSelfReceipts».has adult && TaxKernel.K.«czRegime».str adult != "sro"

private def recognizedRate (rate : Int) : Bool :=
  [8000, 6000, 4000, 3000].contains rate

/-- ZDP § 7 odst. 3, 7: substitute expenses in the business income base, not in the tax due. -/
private def expenseAdult (adult : Json) : Json :=
  if !usesRevenue adult then adult else
  let receipts := pos (TaxKernel.K.«selfEmploymentRevenue».int adult)
  let rate := TaxKernel.K.«flatExpenseBp».int adult 6000
  let percent := if recognizedRate rate then rate / 100 else 60
  let profit := receipts - CzTax.flatExpenses receipts percent
  ((adult.setObjVal! TaxKernel.K.«selfEmployment».name (toJson profit)).setObjVal! TaxKernel.K.«czSelfReceipts».name (toJson receipts)).setObjVal!
    TaxKernel.K.«czExpenseRate».name (toJson percent)

private def expenseInput (input : CanonGlobal) : CanonGlobal :=
  if input.entity == .company || !(adultsOf input).any usesRevenue then input else
  let raw := input.household.raw.setObjVal! TaxKernel.K.«adults».name (.arr ((TaxKernel.K.«adults».arr input.household.raw).map expenseAdult))
  match parseCanon raw with
  | .error _ => input
  | .ok household => { input with household, raw := if TaxKernel.K.«household».has input.raw then input.raw.setObjVal! TaxKernel.K.«household».name raw else raw }

private def shortShareGain? (input : CanonGlobal) : Option Int := do
  let household := input.household.raw
  let profile ← (household.getObjVal? TaxKernel.K.«czPrivateListedShareSale».name).toOption
  let year := TaxKernel.K.«year».int input.raw (TaxKernel.K.«year».int household)
  guard ((year == 2025 || year == 2026) && input.entity != .company && input.household.adults.length == 1 &&
    input.disposals.isEmpty && TaxKernel.K.«czShortGains».int household == 0)
  let adult := (TaxKernel.K.«adults».arr household)[0]?.getD .null
  guard ([input.raw, household, adult].all fun record => TaxKernel.K.«resident».optBool record != some false &&
    TaxKernel.K.«residence».str record "CZ" == "CZ")
  guard (["soleResidentPrivateSaleWithDocumentedNet", "heldAtMostThreeYears", "noOtherExemption"].all
    fun key => optBoolField profile key == some true)
  let net ← (household.getObjValD TaxKernel.K.«capitalGains».name).getNat?.toOption
  match profile.getObjVal? TaxKernel.K.«annualGrossProceeds».name with
  | .ok value =>
    let gross ← value.getNat?.toOption
    guard (net ≤ gross)
    return if gross > 100000 then Int.ofNat net else 0
  | .error _ =>
    -- ZDP §4(1)(t),(u), §10(4),(5): „příjem snížený o výdaje“ above 100 000 Kč proves gross proceeds exceed the limit.
    guard (net > 100000)
    return Int.ofNat net

private def shareGainInput (input : CanonGlobal) : CanonGlobal :=
  match shortShareGain? input with
  | none => input
  | some net =>
    let raw := (input.household.raw.setObjVal! TaxKernel.K.«capitalGains».name (toJson (0 : Int))).setObjVal! TaxKernel.K.«czShortGains».name (toJson net)
    { input with household := { input.household with capitalGains := 0, raw }, raw := input.raw.setObjVal! TaxKernel.K.«household».name raw }

private def assessmentInput (input : CanonGlobal) : CanonGlobal :=
  let input := shareGainInput (expenseInput input)
  if input.entity == .company || !TaxKernel.K.«household».has input.raw || (TaxKernel.K.«transfers».arr input.raw).isEmpty then input else
  let raw := input.household.raw.setObjVal! TaxKernel.K.«transfers».name (input.raw.getObjValD TaxKernel.K.«transfers».name)
  let raw := if !TaxKernel.K.«resident».bool input.raw true || TaxKernel.K.«residence».str input.raw "CZ" != "CZ" then
    raw.setObjVal! TaxKernel.K.«resident».name (.bool false) else raw
  { input with household := { input.household with raw }, raw := input.raw.setObjVal! TaxKernel.K.«household».name raw }

def wrapModel (_year : Nat) (model : GlobalModel) : GlobalModel :=
  { model with
    route := fun input => model.route (assessmentInput input)
    families := model.families.map fun family =>
      { family with run := fun args input previous => family.run args (assessmentInput input) previous }
    unsupported := fun args input => model.unsupported args (expenseInput input) ++
      (if TaxKernel.K.«czPrivateListedShareSale».has input.household.raw && (shortShareGain? input).isNone then
        ["ZDP §§4,10: aggregate share sale was not reclassified; use nonoverlapping itemized disposals for unconfirmed or mixed facts"] else []) ++
      (if input.entity != .company && (adultsOf input).any (fun adult => usesRevenue adult &&
          !recognizedRate (TaxKernel.K.«flatExpenseBp».int adult)) then
        ["ZDP § 7 odst. 7 písm. b): ordinary trade assumed for selfEmploymentRevenue without a recognized flatExpenseBp; activity class not supplied"] else []) }

end CzGlobal.Cover


-- B1 helper tests: begin (behavioural tests of the shared helpers in this file; expected values fixed outside the model)
-- provenance: property (independent expected value: 10000 bp = 100 %, so 2,000 bp of 250,000 is 50,000)
example : CzGlobal.Cover.bp 250000 2000 = 50000 := by decide
-- provenance: property (independent expected value: 10000 bp = 100 % leaves the amount unchanged)
example : CzGlobal.Cover.bp 12345 10000 = 12345 := by decide
-- provenance: property (independent expected value: 1 bp of 10,000 is 1)
example : CzGlobal.Cover.bp 10000 1 = 1 := by decide
-- B1 helper tests: end
