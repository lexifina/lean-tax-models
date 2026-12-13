import RuGlobal.HouseholdConcepts
import RuGlobal.Corporate
import TaxKernel.Keys
import TaxKernel.KeyRead

/-! Ordinary company loss carryforward limit, both2025/2026. Code283(2.1):
«не ... более чем на50процентов». Code284(1):8%federal/17%regional;
Code52(6):tax rounded to whole RUB, halves up. Source/year/conditions:
owners/RU/LOSS_LIMIT_SOURCE.md and CIT_ROUNDING_SOURCE.md. The existing lossesForward means eligible unused
tax losses. This family adjusts the existing ordinary CIT line after its base
adjustments; its separate amount is not a second tax on the whole base. -/
namespace RuGlobal.LossLimit
open TaxKernel TaxKernel.Global Lean
open RuGlobal.HouseholdConcepts

def optionalZero (j : Json) (k : String) : Bool :=
  !has j k || (j.getObjValAs? Int k).toOption == some 0

def optionalFalse (j : Json) (k : String) : Bool :=
  !has j k || (j.getObjValAs? Bool k).toOption == some false

def optionalEmpty (j : Json) (k : String) : Bool :=
  !has j k || (j.getObjValAs? (Array Json) k).toOption == some #[]

def loss (g : CanonGlobal) : Option Int :=
  let co := g.raw.getObjValD TaxKernel.K.«company».name
  if g.entity != .company || !(g.year == 2025 || g.year == 2026) ||
      !g.incomes.isEmpty || !g.disposals.isEmpty ||
      !optionalEmpty g.raw "incomes" || !optionalEmpty g.raw "disposals" then none else
  if !(optionalFalse co "itAccreditation" && optionalFalse co "turnoverRegime") ||
      (TaxKernel.K.«flags».has co && (co.getObjValAs? (Array Json) "flags").toOption != some #[]) ||
      (TaxKernel.K.«kind».has co && (co.getObjValAs? String "kind").toOption != some "") ||
      (TaxKernel.K.«vatRegime».has co && ![some "", some "standard"].contains
        (co.getObjValAs? String "vatRegime").toOption) ||
      !["dividendsReceived", "foreignDividendsReceived", "shareGain", "liquidationGain",
        "foreignSourceProfit", "groupLossClaimed", "ringFencedLoss"].all (optionalZero co) then none else
  if !TaxKernel.K.«lossesForward».has co then some 0 else
  (co.getObjValAs? Int "lossesForward").toOption.bind fun x => if x >= 0 then some x else none

def ordinary (ch : Charge) : Bool :=
  ch.oecd == .cit && ch.bearer == .entity && ch.isId RuGlobal.Corporate.citId && ch.credit == 0  -- L057 (reviewer D11): by id (was: event "year" and the tax text)

/-- Binding50%cap: retain the half-ruble base exactly until each budget tax
is rounded. The denominator200 combines the50%base and percentage rate. -/
def cappedTax (base : Int) : Int :=
  divR .halfUp (pos base * 8) 200 + divR .halfUp (pos base * 17) 200

/-- Code284(1),52(6): separately rounded ordinary budget components. -/
def budgetTax (base : Int) : Int :=
  divR .halfUp (pos base * 8) 100 + divR .halfUp (pos base * 17) 100

def charges (g : CanonGlobal) (prev : List Charge) : List Charge :=
  match loss g, prev.filter ordinary with
  | some x, [ch] =>
    if ch.base <= 0 then [] else
    let limited := 2 * x > ch.base
    let delta := (if limited then cappedTax ch.base else budgetTax ch.relieved) - ch.due
    if delta == 0 then [] else if !limited then
    [flatCharge .cit "Налог на прибыль: расчет по бюджетам" delta
      (event := "ordinary CIT budget rounding") (base := ch.relieved)
      (statute := "НК РФ ст.284(1),52(6):8%федеральный и17%региональный компоненты;округление каждого исчисленного налога до полных рублей;2025/2026; корректировка ранее исчисленного налога")]
    else [flatCharge .cit "Налог на прибыль: ограничение переноса убытков" delta
      (event := "loss carryforward limit") (base := ch.base)
      (statute := "НК РФ ст.283(2.1),284(1),52(6): перенос убытков не более50%основной базы;8%федеральный и17%региональный компоненты;2025/2026; корректировка ранее исчисленного налога")]
  | _, _ => []

def model (m : GlobalModel) : GlobalModel :=
  { m with families := m.families ++
      [{ name := "1200 Ограничение переноса убытков", covers := [.cit], run := fun _ g prev => charges g prev }] }

def dated (d : DatedModel) : DatedModel :=
  { d with base := model d.base, years := d.years.map model }
end RuGlobal.LossLimit
