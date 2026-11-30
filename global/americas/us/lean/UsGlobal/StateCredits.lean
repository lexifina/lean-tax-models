import UsGlobal.Pit
/-!
# Rules between states: Virginia credit for income tax paid to another state (usbaws1, 30 Nov 2026)

Official text read: law.lis.virginia.gov, Code of Virginia § 58.1-332 (page dated 11/30/2026), A: a resident is
allowed a credit for income tax imposed by another state on income derived from sources there, which "shall not
exceed: (i) such proportion of the income tax otherwise payable ... as his income upon which the tax imposed by the
other state was computed bears to his Virginia taxable income"; and not where the other state allows a credit to
Virginia nonresidents under a provision substantially similar to subsection B. In force for tax years 2025 and 2026
(no amendment of the formula for those years).

Conditions: resident of Virginia (`usState` = "VA"; the Virginia charge in UsGlobal/StatePitUsb2c.lean treats the
filer as a resident) - modelled; tax paid to the other state (`otherStateTaxPaid`) - input; income on which that tax
was computed (`otherStateIncome`) - input; other state grants a substantially similar reverse credit
(`otherStateGrantsReverseCredit`, default false) - input flag; the income is derived from sources in the other state
- assumed by the inputs. The Virginia tax and Virginia taxable income are read from the charge "Virginia income tax"
(its `gross` and `relieved`). The credit is a negative line, at most the Virginia tax.
-/
namespace UsGlobal.StateCredits
open TaxKernel TaxKernel.Global AmerCommon UsGlobal Lean

def hr (g : CanonGlobal) : Json := g.household.raw
def has (h : Json) (k : String) : Bool := (h.getObjVal? k).toOption.isSome
def yearOk (g : CanonGlobal) : Bool := g.year == 2025 || g.year == 2026

/-- § 58.1-332 A limit: min(tax paid, tax × other-state income / Virginia taxable income), at most the tax. -/
def vaCredit (paid otherInc vaTax vaTi : Int) : Int :=
  if paid ≤ 0 || otherInc ≤ 0 || vaTax ≤ 0 || vaTi ≤ 0 then 0 else
  min vaTax (min paid (divR .down (vaTax * min otherInc vaTi) vaTi))

def vaCharges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  let h := hr g
  if !yearOk g || strField h "usState" != "VA" then [] else
  if boolField h "otherStateGrantsReverseCredit" then [] else
  match prev.find? (fun c => c.tax == "Virginia income tax") with
  | none => []
  | some c =>
    -- § 58.1-332 C 2: pass-through entity tax paid under a law of another state substantially similar to
    -- § 58.1-390.3 is deemed paid by the owners in proportion to ownership (input: the owner's share).
    let ptet := if boolField h "otherStatePtetNotSimilar" then 0 else pos (intField h "otherStatePtetPaid")
    let paid := pos (intField h "otherStateTaxPaid") + ptet
    let inc := pos (intField h "otherStateIncome") + (if has h "otherStateIncome" then 0 else pos (intField h "otherStateSourceIncome"))
    let cr := vaCredit paid inc (pos c.due) c.relieved
    -- § 58.1-390.3 E: owner's pro rata share of the Virginia entity tax, credited and refundable (§ 58.1-499)
    let own := pos (intField h "vaPtetCreditShare")
    (if cr == 0 then [] else
    [flatCharge .pit "Virginia credit for income tax paid to another state" (0 - cr) (level := .state) (base := inc)
      (statute := s!"Va. Code § 58.1-332 A, C 2 (min of tax paid {paid}, of which pass-through entity tax {ptet}, and Virginia tax {c.due} × {inc} / Virginia taxable income {c.relieved}); {g.year}")]) ++
    (if own == 0 then [] else
    [flatCharge .pit "Virginia pass-through entity tax owner credit" (0 - own) (level := .state) (base := own)
      (statute := s!"Va. Code § 58.1-390.3 E (owner's pro rata share {own} of the 5.75 % entity tax; excess over the § 58.1-320 tax refundable under § 58.1-499); {g.year}")])

def family : Family :=
  { name := "1310 US rules between states (Virginia § 58.1-332 credit)",
    covers := [.pit],
    run := fun _ g prev => vaCharges g prev }

def families : List Family := [family]

-- hand figure (2051e266): min(3100, 4936 × 70000 / 90320 = 3825) = 3100
#guard vaCredit 3100 70000 4936 90320 == 3100
#guard vaCredit 5000 70000 4936 90320 == 3825
end UsGlobal.StateCredits
