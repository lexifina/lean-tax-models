import MrGlobal.Capital
import TaxKernel.Global2
import MrGlobal.FamilyIds

namespace MrGlobal.DividendScope
open TaxKernel.Global

def unsupportedItems (g : CanonGlobal) : List IncomeItem :=
  if g.entity != .household then [] else
    (incomeItems g .dividend).filter fun item =>
      !item.foreign && (match (PayerCond.payerResident false).eval item with
        | .holds => true
        | _ => false)

/-- L057 (reviewer D19): the source of each `incomeItems g .dividend` item, typed and in the same order: `none` for the
household aggregate (listed first when present), `some i` for the `incomes` record `i`. -/
def dividendSources (g : CanonGlobal) : List (Option Nat) :=
  let agg := if g.entity != .company && 0 < g.household.dividends then [none] else []
  agg ++ (g.incomes.zipIdx.filter fun (x, _) => x.kind == .dividend && decide (0 < x.amount)).map fun (_, i) => some i

/-- The sources (as `dividendSources`) of the items `unsupportedItems` keeps. -/
def unsupportedSources (g : CanonGlobal) : List (Option Nat) :=
  if g.entity != .household then [] else
  ((incomeItems g .dividend).zip (dividendSources g)).filterMap fun (item, src) =>
    if !item.foreign && (match (PayerCond.payerResident false).eval item with | .holds => true | _ => false)
    then some src else none

def withDividendScope (m : GlobalModel) : GlobalModel :=
  let families := m.families.map fun family =>
    if family.isFamily MrGlobal.ircmDiv || family.id == some MrGlobal.FamilyIds.statutoryCorrectionsHouseholdHeads then
      { family with run := fun args g prior =>
        -- L057 (reviewer D19): a record's charge by `Charge.record` (set by the record rule); the aggregate's charge is the
        -- one with no record (`MF.viaRecord` clears it), not by the event text
        let srcs := unsupportedSources g
        (family.run args g prior).filter fun ch =>
          !(ch.isId MrGlobal.ChargeIds.IrcmDividends10 && srcs.contains ch.record) }
    else family
  { m with families, unsupported := fun args g =>
      m.unsupported args g ++ (unsupportedItems g).map fun item =>
        s!"1100 CGI arts. 119–120, 126: {item.path} payerResident=false; ordinary domestic dividend charge not computed without establishment and applicable treaty facts." }

def withDatedDividendScope (m : DatedModel) : DatedModel :=
  { m with base := withDividendScope m.base, years := m.years.map withDividendScope }

end MrGlobal.DividendScope
