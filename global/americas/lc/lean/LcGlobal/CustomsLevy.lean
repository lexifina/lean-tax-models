import TaxKernel.Global2

/-!
Saint Lucia national Health and Citizen Security Levy, ordinary HS 2203 imports only (2025 and 2026).
Act 16/2023 s. 3 levies the tax on Schedule 1 imported goods; Chapter 22 lists “Beverages, spirits and vinegar”.
Act 21/2023 s. 4 substitutes “two point five per cent ad valorem on the customs value as determined under the
Customs (Control and Management) Act, Cap. 15.05”. S.I. 95/2023 reg. 2 exempts heading 22.02, not 22.03.
Act 16/2023 s. 15 and Schedule 3 also exclude VAT-exempt/zero-rated goods. The ordinary goods in this heading are
standard-rated. Other headings, project relief and the services levy are outside the calculation.
-/

namespace LcGlobal.CustomsLevy
open TaxKernel TaxKernel.Global

def name : String := "Health and Citizen Security Levy (import)"
def statute : String := "Health and Citizen Security Levy Act, Cap. 15.44 ss. 3–5, 15 and Scheds. 1/3; Act 21/2023 s. 4; S.I. 95/2023 reg. 2: HS 2203, 2.5 % of declared customs value"

def domestic (facts : CustomsX) : Bool := facts.origin == "LC" || facts.origin == "domestic"

def imported (extras : SpendX) (facts : CustomsX) : Bool :=
  extras.imported || (facts.origin.length == 2 && !domestic facts)

def heading (facts : CustomsX) : Bool := (hsNormalize facts.hsRaw).any (hsCovers "2203")

def charges (g : CanonGlobal) : List Charge :=
  (consumptionC g).zipIdx.filterMap fun ((spend, extras, facts), index) =>
    if imported extras facts && !domestic facts && heading facts && facts.customsValue > 0 then
      some (charge .goodsOther name facts.customsValue pos (fun value => divR .down (250 * value) BP)
        (event := s!"line {index + 1} ({spend.good.name})") (bearer := .consumer) (statute := statute))
    else none

def unsupported (g : CanonGlobal) : List String :=
  (consumptionC g).zipIdx.filterMap fun ((spend, extras, facts), index) =>
    let label := s!"{name}: line {index + 1}"
    if !imported extras facts || (spend.amount == 0 && facts.customsValue ≤ 0) then none
    else if domestic facts then some (label ++ ": conflicting import and origin fields")
    else if facts.hsRaw.isEmpty then some (label ++ ": HS heading not given")
    else if !heading facts then some (label ++ ": HS heading outside the modelled scope (HS 2203)")
    else if facts.customsValue < 0 then some (label ++ ": declared customs value not given")
    else none

def family : Family := { name := name, covers := [.goodsOther], run := fun _ g _ => charges g }

def attach (model : GlobalModel) : GlobalModel :=
  { model.withFamily family with unsupported := fun args g => model.unsupported args g ++ unsupported g }

def dated (model : DatedModel) : DatedModel :=
  { base := attach model.base, years := model.years.map attach }

end LcGlobal.CustomsLevy
