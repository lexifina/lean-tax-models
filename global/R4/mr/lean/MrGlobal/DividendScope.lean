import MrGlobal.Capital
import TaxKernel.Global2

namespace MrGlobal.DividendScope
open TaxKernel.Global

def unsupportedItems (g : CanonGlobal) : List IncomeItem :=
  if g.entity != .household then [] else
    (incomeItems g .dividend).filter fun item =>
      !item.foreign && (match (PayerCond.payerResident false).eval item with
        | .holds => true
        | _ => false)

def ordinaryDividendEvent (item : IncomeItem) : String :=
  if item.event == "dividends" then "household dividends" else item.event ++ " (dividend)"

def withDividendScope (m : GlobalModel) : GlobalModel :=
  let families := m.families.map fun family =>
    if family.name == MrGlobal.ircmDiv.name || family.name == "statutory corrections (household heads)" then
      { family with run := fun args g prior =>
        let events := (unsupportedItems g).map ordinaryDividendEvent
        (family.run args g prior).filter fun ch =>
          !(ch.tax == "Impôt sur le revenu des capitaux mobiliers, dividends (10 %)" && events.contains ch.event) }
    else family
  { m with families, unsupported := fun args g =>
      m.unsupported args g ++ (unsupportedItems g).map fun item =>
        s!"1100 CGI arts. 119–120, 126: {item.path} payerResident=false; ordinary domestic dividend charge not computed without establishment and applicable treaty facts." }

def withDatedDividendScope (m : DatedModel) : DatedModel :=
  { m with base := withDividendScope m.base, years := m.years.map withDividendScope }

end MrGlobal.DividendScope
