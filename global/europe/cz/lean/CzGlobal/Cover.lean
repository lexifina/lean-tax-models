import CzGlobal.Pit
import CzGlobal.Corporate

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
def co (g : CanonGlobal) : Json := g.raw.getObjValD "company"
def bp (x r : Int) : Int := divR .down (x * r) BP
def adultsOf (g : CanonGlobal) : List Json := arr (g.household.raw.getObjValD "adults")
def flagged (g : CanonGlobal) (f : String) : Bool := (strList (co g) "flags").contains f

/-- The line with adult `i`'s `wages` / `selfEmployment` / `pension` set by `f` (the Canon, its raw line and the
household object of the global line). -/
def setAdult (g : CanonGlobal) (i : Nat) (k : String) (f : Int → Int) : CanonGlobal :=
  let upd (a : Adult) : Adult :=
    if k == "wages" then { a with wages := f a.wages } else if k == "selfEmployment" then { a with selfEmployment := f a.selfEmployment }
    else { a with pension := f a.pension }
  let rawAdults (j : Json) : Json := match j.getObjValD "adults" with
    | .arr xs => j.setObjVal! "adults" (Json.arr (xs.toList.zipIdx.map (fun (aj, n) =>
        if n == i then aj.setObjVal! k (toJson (f (intField aj k))) else aj)).toArray)
    | _ => j
  let c := g.household
  let c := { c with adults := c.adults.zipIdx.map (fun (a, n) => if n == i then upd a else a), raw := rawAdults c.raw }
  let r := match g.raw.getObjVal? "household" with
    | .ok h => g.raw.setObjVal! "household" (rawAdults h)
    | .error _ => g.raw
  { g with household := c, raw := r }

def withProfit (g : CanonGlobal) (p : Int) : CanonGlobal :=
  { g with company := { g.company with profit := p }, raw := match g.raw.getObjVal? "company" with
    | .ok c => g.raw.setObjVal! "company" (c.setObjVal! "profit" (toJson p)) | .error _ => g.raw }


private def usesRevenue (adult : Json) : Bool :=
  has adult "selfEmploymentRevenue" && !has adult "czSelfReceipts" && strField adult "czRegime" != "sro"

private def recognizedRate (rate : Int) : Bool :=
  [8000, 6000, 4000, 3000].contains rate

/-- ZDP § 7 odst. 3, 7: substitute expenses in the business income base, not in the tax due. -/
private def expenseAdult (adult : Json) : Json :=
  if !usesRevenue adult then adult else
  let receipts := pos (intField adult "selfEmploymentRevenue")
  let rate := intField adult "flatExpenseBp" 6000
  let percent := if recognizedRate rate then rate / 100 else 60
  let profit := receipts - CzTax.flatExpenses receipts percent
  ((adult.setObjVal! "selfEmployment" (toJson profit)).setObjVal! "czSelfReceipts" (toJson receipts)).setObjVal!
    "czExpenseRate" (toJson percent)

private def expenseInput (input : CanonGlobal) : CanonGlobal :=
  if input.entity == .company || !(adultsOf input).any usesRevenue then input else
  let raw := input.household.raw.setObjVal! "adults" (.arr ((arrField input.household.raw "adults").map expenseAdult))
  match parseCanon raw with
  | .error _ => input
  | .ok household => { input with household, raw := if has input.raw "household" then input.raw.setObjVal! "household" raw else raw }

private def shortShareGain? (input : CanonGlobal) : Option Int := do
  let household := input.household.raw
  let profile ← (household.getObjVal? "czPrivateListedShareSale").toOption
  let year := intField input.raw "year" (intField household "year")
  guard ((year == 2025 || year == 2026) && input.entity != .company && input.household.adults.length == 1 &&
    input.disposals.isEmpty && intField household "czShortGains" == 0)
  let adult := (arrField household "adults")[0]?.getD .null
  guard ([input.raw, household, adult].all fun record => optBoolField record "resident" != some false &&
    strField record "residence" "CZ" == "CZ")
  guard (["soleResidentPrivateSaleWithDocumentedNet", "heldAtMostThreeYears", "noOtherExemption"].all
    fun key => optBoolField profile key == some true)
  let net ← (household.getObjValD "capitalGains").getNat?.toOption
  match profile.getObjVal? "annualGrossProceeds" with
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
    let raw := (input.household.raw.setObjVal! "capitalGains" (toJson (0 : Int))).setObjVal! "czShortGains" (toJson net)
    { input with household := { input.household with capitalGains := 0, raw }, raw := input.raw.setObjVal! "household" raw }

private def assessmentInput (input : CanonGlobal) : CanonGlobal :=
  let input := shareGainInput (expenseInput input)
  if input.entity == .company || !has input.raw "household" || (arrField input.raw "transfers").isEmpty then input else
  let raw := input.household.raw.setObjVal! "transfers" (input.raw.getObjValD "transfers")
  let raw := if !boolField input.raw "resident" true || strField input.raw "residence" "CZ" != "CZ" then
    raw.setObjVal! "resident" (.bool false) else raw
  { input with household := { input.household with raw }, raw := input.raw.setObjVal! "household" raw }

def wrapModel (_year : Nat) (model : GlobalModel) : GlobalModel :=
  { model with
    route := fun input => model.route (assessmentInput input)
    families := model.families.map fun family =>
      { family with run := fun args input previous => family.run args (assessmentInput input) previous }
    unsupported := fun args input => model.unsupported args (expenseInput input) ++
      (if has input.household.raw "czPrivateListedShareSale" && (shortShareGain? input).isNone then
        ["ZDP §§4,10: aggregate share sale was not reclassified; use nonoverlapping itemized disposals for unconfirmed or mixed facts"] else []) ++
      (if input.entity != .company && (adultsOf input).any (fun adult => usesRevenue adult &&
          !recognizedRate (intField adult "flatExpenseBp")) then
        ["ZDP § 7 odst. 7 písm. b): ordinary trade assumed for selfEmploymentRevenue without a recognized flatExpenseBp; activity class not supplied"] else []) }

end CzGlobal.Cover
